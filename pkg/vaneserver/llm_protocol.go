package vaneserver

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
)

// LLM wire protocol constants matching Vane/Spec/LlmServer.lean,
// Vane/Spec/VaneServer.lean, and Vane/Elf/LlmServerEmit.lean byte-for-byte.
//
// There is deliberately no shutdown opcode: the persistent server exits 0
// on a clean stdin EOF at byte 0 of a header (see LlmServerEmit.lean
// `shutdown_eof`), and exits 1 on a truncated header. An unrecognized tag
// yields an in-band TAG_ERR(ERR_BAD_TAG) response without killing the
// server. Clean shutdown therefore means closing stdin, not sending a
// packet.
const (
	// OpRunSlot is TagRunSlot (request tag 1).
	OpRunSlot = TagRunSlot
	// OpPrefillChunk is TagPrefillChunk (request tag 2).
	OpPrefillChunk = TagPrefillChunk
	// OpDecodeBatch is TagDecodeBatch (request tag 3).
	OpDecodeBatch = TagDecodeBatch
	// OpFreeSlot is TagFreeSlot (request tag 4).
	OpFreeSlot = TagFreeSlot

	// LlmShmHeaderBytes is the fixed per-slot Top-K header size in bytes:
	// status u32, topKCount u32, faultStage u32, faultOffset u32.
	LlmShmHeaderBytes = 16
	// LlmTopKEntryBytes is the fixed per-entry Top-K record size in bytes:
	// tokenId u32, logitFp16 u16, pad u16 (= 0).
	LlmTopKEntryBytes = 8
	// LlmShmReservedInBytes is the reserved unused input window at the
	// start of every SHM_SLOT slot.
	LlmShmReservedInBytes = 64
	// LlmDecodeBatchItemBytes is the fixed size of one DecodeBatchItem.
	LlmDecodeBatchItemBytes = 16
	// LlmPrefillFixedBytes is the fixed prefill request size before the
	// variable-length token array: 16-byte header + kvSlot + pos + count.
	LlmPrefillFixedBytes = 28
	// LlmDecodeBatchFixedBytes is the fixed decode-batch request size
	// before the item array: 16-byte header + count + reserved(0) + seed.
	LlmDecodeBatchFixedBytes = 32
	// LlmDecodeTokensFixedBytes is the fixed decode-tokens response size
	// before the token array: 16-byte header + count.
	LlmDecodeTokensFixedBytes = 20

	// TokenInvalid is the sentinel token returned when a slot faults on
	// FP16 NaN and auto-resets (TOKEN_INVALID in LlmServer.lean).
	TokenInvalid uint32 = 0xFFFFFFFF
	// PosPoisoned is the sentinel newPos returned by TAG_PREFILL_OK when
	// a prefill faults on FP16 NaN (POS_POISONED in LlmServer.lean).
	PosPoisoned uint32 = 0xFFFFFFFF
	// LlmFaultStageLMHead is the faultStage recorded when a NaN occurs in
	// lmHeadChunks (LLM_FAULT_STAGE_LM_HEAD in LlmServer.lean).
	LlmFaultStageLMHead uint32 = 0xFFFFFFFF

	// LlmStatusOK is the SHM Top-K header status for a clean decode step.
	LlmStatusOK uint32 = 0
	// LlmStatusNaNReset is the SHM Top-K header status after a NaN-triggered
	// per-slot auto-reset.
	LlmStatusNaNReset uint32 = 1

	// DecodeFlagNoLogits suppresses finalNorm + lmHead and the SHM_SLOT
	// writeback for one decode item (DECODE_FLAG_NO_LOGITS in LlmServer.lean).
	DecodeFlagNoLogits uint32 = 1
)

// TopKEntry is one 8-byte little-endian Top-K record written into SHM_SLOT
// (tokenId u32, logitFp16 u16, pad u16 = 0), matching TopKEntry in
// Vane/Spec/LlmServer.lean.
type TopKEntry struct {
	TokenID   uint32
	LogitFP16 uint16
	Pad       uint16
}

// DecodeItem is one 16-byte little-endian entry of a TAG_DECODE_BATCH
// request (kvSlot u32, pos u32, token u32, flags u32), matching
// DecodeBatchItem in Vane/Spec/VaneServer.lean.
type DecodeItem struct {
	SlotID  uint32
	Pos     uint32
	TokenID uint32
	Flags   uint32
}

// TopKResult is the decoded result for one slot after a prefill or decode
// request. For decode results, Status/TopKCount/FaultStage/FaultOffset and
// Entries come from the 16-byte SHM_SLOT header and K * 8-byte entry array.
// For prefill results (which never mutate SHM_SLOT), NewPos is the
// TAG_PREFILL_OK newPos, Entries is nil, and Poisoned reports
// NewPos == PosPoisoned.
type TopKResult struct {
	SlotID      int
	Pos         uint32
	NextPos     uint32
	Status      uint32
	TopKCount   uint32
	FaultStage  uint32
	FaultOffset uint32
	Entries     []TopKEntry
	// Token is the first Top-K token for a successful decode, the
	// TAG_DECODE_TOKENS token for a no-logits decode, or TokenInvalid on
	// a NaN fault.
	Token uint32
	// NewPos is the TAG_PREFILL_OK newPos (prefill results only).
	NewPos uint32
	// NaNDetected reports a NaN-triggered per-slot auto-reset
	// (status == LlmStatusNaNReset, or NewPos == PosPoisoned on prefill).
	NaNDetected bool
	// Poisoned reports a prefill whose newPos was PosPoisoned.
	Poisoned bool
	// NoLogits reports a successful DECODE_FLAG_NO_LOGITS decode, for which
	// the server left SHM_SLOT untouched and Entries is therefore stale
	// (nil here).
	NoLogits bool
}

// ErrSlotNaN is returned (wrapped in *SlotNaNError) when a slot faults on
// FP16 NaN and auto-resets. The server stays alive and other slots are
// unaffected; this is a per-slot fault, not a transport failure.
var ErrSlotNaN = errors.New("vaneserver: llm slot faulted on FP16 NaN and auto-reset")

// SlotNaNError is a typed per-slot NaN fault. For decode faults it
// carries the SHM header's faultStage/faultOffset. For prefill poison
// (TAG_PREFILL_OK with newPos == PosPoisoned) Poisoned is true and
// both fault fields are 0: prefill never runs lmHead and never writes
// SHM fault fields.
type SlotNaNError struct {
	SlotID      int
	FaultStage  uint32
	FaultOffset uint32
	Poisoned    bool
}

func (e *SlotNaNError) Error() string {
	if e == nil {
		return "<nil>"
	}
	if e.Poisoned {
		return fmt.Sprintf("vaneserver: llm slot %d prefill faulted on FP16 NaN and auto-reset (newPos=POS_POISONED)", e.SlotID)
	}
	return fmt.Sprintf("vaneserver: llm slot %d faulted on FP16 NaN and auto-reset (faultStage=%d, faultOffset=%d)", e.SlotID, e.FaultStage, e.FaultOffset)
}

// Unwrap exposes ErrSlotNaN for errors.Is checks.
func (e *SlotNaNError) Unwrap() error { return ErrSlotNaN }

// ErrPrefillUnsupported is returned when PrefillChunk is called against a
// decode-only server (max_prefill_tokens == 0). No bytes are sent: the
// real ELF would exit on a prefill count above maxPrefillTokens.
var ErrPrefillUnsupported = errors.New("vaneserver: llm server is decode-only (max_prefill_tokens == 0)")

// ErrNoValidEntries is returned by the sampler when every entry is NaN or
// the TOKEN_INVALID sentinel (or the entry list is empty).
var ErrNoValidEntries = errors.New("vaneserver: no valid (non-NaN) top-k entries")

// IsFP16NaN reports whether u is an IEEE 754 binary16 NaN bit pattern
// (exponent 0x1f with a non-zero fraction), matching isF16NaN in
// Vane/Spec/CoreFp16Sem.lean.
func IsFP16NaN(u uint16) bool {
	return (u&0x7c00) == 0x7c00 && (u&0x03ff) != 0
}

// CanonicalizeNegZeroFP16 maps -0.0 (0x8000) to +0.0 (0x0000), matching
// canonicalizeNegZeroU16 in Vane/Spec/LlmServer.lean.
func CanonicalizeNegZeroFP16(u uint16) uint16 {
	if u == 0x8000 {
		return 0
	}
	return u
}

// FP16ToFloat32 converts an IEEE 754 binary16 value to float32, handling
// ±0, subnormals, ±inf, and NaN exactly (NaN payloads map to a quiet
// float32 NaN).
func FP16ToFloat32(u uint16) float32 {
	sign := uint32(u&0x8000) << 16
	exp := (u >> 10) & 0x1f
	frac := uint32(u & 0x03ff)
	var bits uint32
	switch {
	case exp == 0x1f:
		// ±inf or NaN.
		bits = sign | (0xff << 23)
		if frac != 0 {
			bits |= (frac << 13) | (1 << 22)
		}
	case exp == 0:
		if frac == 0 {
			// ±0.
			bits = sign
		} else {
			// Subnormal: normalize, e.g. 0x0001 -> 2^-24.
			e := -14
			f := frac
			for f&0x0400 == 0 {
				f <<= 1
				e--
			}
			f &= 0x03ff
			bits = sign | (uint32(e+127) << 23) | (f << 13)
		}
	default:
		bits = sign | ((uint32(exp) + 112) << 23) | (frac << 13)
	}
	return math.Float32frombits(bits)
}

// FP16ToFloat64 converts an IEEE 754 binary16 value to float64, handling
// ±0, subnormals, ±inf, and NaN exactly.
func FP16ToFloat64(u uint16) float64 {
	return float64(FP16ToFloat32(u))
}

// EncodePrefillChunk encodes a TAG_PREFILL_CHUNK request: 16-byte header,
// kvSlot u32, pos u32, count u32, then count token u32 values.
func EncodePrefillChunk(reqID uint64, slot, pos uint32, tokens []uint32) []byte {
	buf := make([]byte, LlmPrefillFixedBytes+4*len(tokens))
	binary.LittleEndian.PutUint32(buf[0:4], TagPrefillChunk)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], slot)
	binary.LittleEndian.PutUint32(buf[20:24], pos)
	binary.LittleEndian.PutUint32(buf[24:28], uint32(len(tokens)))
	for i, tok := range tokens {
		binary.LittleEndian.PutUint32(buf[28+4*i:32+4*i], tok)
	}
	return buf
}

// EncodeDecodeBatch encodes a TAG_DECODE_BATCH request: 16-byte header,
// count u32, reserved u32 (= 0), seed u64, then 16-byte items.
func EncodeDecodeBatch(reqID uint64, seed uint64, items []DecodeItem) []byte {
	buf := make([]byte, LlmDecodeBatchFixedBytes+LlmDecodeBatchItemBytes*len(items))
	binary.LittleEndian.PutUint32(buf[0:4], TagDecodeBatch)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], uint32(len(items)))
	binary.LittleEndian.PutUint32(buf[20:24], 0)
	binary.LittleEndian.PutUint64(buf[24:32], seed)
	for i, it := range items {
		off := LlmDecodeBatchFixedBytes + LlmDecodeBatchItemBytes*i
		binary.LittleEndian.PutUint32(buf[off:off+4], it.SlotID)
		binary.LittleEndian.PutUint32(buf[off+4:off+8], it.Pos)
		binary.LittleEndian.PutUint32(buf[off+8:off+12], it.TokenID)
		binary.LittleEndian.PutUint32(buf[off+12:off+16], it.Flags)
	}
	return buf
}

// EncodeFreeSlot encodes a 20-byte TAG_FREE_SLOT request.
func EncodeFreeSlot(reqID uint64, slot uint32) [RespPacketSize]byte {
	var buf [RespPacketSize]byte
	binary.LittleEndian.PutUint32(buf[0:4], TagFreeSlot)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], slot)
	return buf
}

// EncodeBadTag encodes a header-only packet with an unrecognized tag,
// which the server answers with TAG_ERR(ERR_BAD_TAG).
func EncodeBadTag(hdr PacketHeader) []byte {
	buf := make([]byte, HeaderSize)
	binary.LittleEndian.PutUint32(buf[0:4], hdr.Tag)
	binary.LittleEndian.PutUint32(buf[4:8], hdr.Flags)
	binary.LittleEndian.PutUint64(buf[8:16], hdr.ReqID)
	return buf
}

// EncodePrefillOK encodes a TAG_PREFILL_OK response (header + kvSlot + newPos).
func EncodePrefillOK(reqID uint64, slot, newPos uint32) []byte {
	buf := make([]byte, 24)
	binary.LittleEndian.PutUint32(buf[0:4], TagPrefillOK)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], slot)
	binary.LittleEndian.PutUint32(buf[20:24], newPos)
	return buf
}

// EncodeDecodeTokens encodes a TAG_DECODE_TOKENS response (header + count + tokens).
func EncodeDecodeTokens(reqID uint64, tokens []uint32) []byte {
	buf := make([]byte, LlmDecodeTokensFixedBytes+4*len(tokens))
	binary.LittleEndian.PutUint32(buf[0:4], TagDecodeTokens)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], uint32(len(tokens)))
	for i, tok := range tokens {
		binary.LittleEndian.PutUint32(buf[20+4*i:24+4*i], tok)
	}
	return buf
}

// EncodeFreeOK encodes a TAG_FREE_OK response (header + kvSlot).
func EncodeFreeOK(reqID uint64, slot uint32) [RespPacketSize]byte {
	var buf [RespPacketSize]byte
	binary.LittleEndian.PutUint32(buf[0:4], TagFreeOK)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], slot)
	return buf
}

// EncodeTopKEntry encodes one 8-byte Top-K entry (tokenId u32, logitFp16 u16, pad u16).
func EncodeTopKEntry(e TopKEntry) [LlmTopKEntryBytes]byte {
	var buf [LlmTopKEntryBytes]byte
	binary.LittleEndian.PutUint32(buf[0:4], e.TokenID)
	binary.LittleEndian.PutUint16(buf[4:6], e.LogitFP16)
	binary.LittleEndian.PutUint16(buf[6:8], e.Pad)
	return buf
}

// EncodeSlotTopKBytes encodes a per-slot Top-K output window exactly as
// encodeSlotTopKBytes in Vane/Spec/LlmServer.lean: for a clean decode a
// 16-byte header (status=0, topKCount=topK, fault fields 0) followed by
// the entries; for a NaN reset a header (status=1, topKCount=0,
// faultStage/faultOffset) followed by zeroed entries. The result is
// alignUp64(16 + 8*topK) bytes.
func EncodeSlotTopKBytes(topK int, entries []TopKEntry, nanReset bool, faultStage, faultOffset uint32) []byte {
	rawBytes := LlmShmHeaderBytes + LlmTopKEntryBytes*topK
	outBytes := AlignUp(rawBytes, 64)
	buf := make([]byte, outBytes)
	if nanReset {
		binary.LittleEndian.PutUint32(buf[0:4], LlmStatusNaNReset)
		binary.LittleEndian.PutUint32(buf[8:12], faultStage)
		binary.LittleEndian.PutUint32(buf[12:16], faultOffset)
		return buf
	}
	binary.LittleEndian.PutUint32(buf[0:4], LlmStatusOK)
	binary.LittleEndian.PutUint32(buf[4:8], uint32(topK))
	for i, e := range entries {
		if i >= topK {
			break
		}
		enc := EncodeTopKEntry(e)
		copy(buf[LlmShmHeaderBytes+LlmTopKEntryBytes*i:], enc[:])
	}
	return buf
}

// DecodeSlotTopK parses the SHM_SLOT window for slot from the shared
// memory image shm, using the canonical LLM layout. It returns the
// header fields and exactly TopKCount entries. The caller must hold the
// client's lock and must only call this after the server's response
// (the server writes SHM before replying).
func DecodeSlotTopK(shm []byte, lay LlmShmSlotLayout, slot int) (TopKResult, error) {
	if slot < 0 || slot >= lay.NumSlots {
		return TopKResult{}, fmt.Errorf("%w: %d (num_slots=%d)", ErrInvalidSlot, slot, lay.NumSlots)
	}
	start := slot*lay.SlotStride + lay.OutOffset
	end := start + lay.OutBytes
	if start < 0 || end > len(shm) || end-start < LlmShmHeaderBytes {
		return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] output window [%d, %d) out of range (shm len %d)", slot, start, end, len(shm))
	}
	win := shm[start:end]
	status := binary.LittleEndian.Uint32(win[0:4])
	count := binary.LittleEndian.Uint32(win[4:8])
	faultStage := binary.LittleEndian.Uint32(win[8:12])
	faultOffset := binary.LittleEndian.Uint32(win[12:16])
	res := TopKResult{
		SlotID:      slot,
		Status:      status,
		TopKCount:   count,
		FaultStage:  faultStage,
		FaultOffset: faultOffset,
	}
	switch status {
	case LlmStatusOK:
		if faultStage != 0 || faultOffset != 0 {
			return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] OK header has non-zero fault metadata (stage=%d, offset=%d)", slot, faultStage, faultOffset)
		}
		if uint64(count) > uint64(lay.TopKCapacity()) {
			return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] topKCount %d exceeds top_k %d", slot, count, lay.TopKCapacity())
		}
		if uint64(count) != uint64(lay.TopKCapacity()) {
			return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] topKCount %d != top_k %d", slot, count, lay.TopKCapacity())
		}
		if LlmShmHeaderBytes+LlmTopKEntryBytes*int(count) > len(win) {
			return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] window too small for %d entries", slot, count)
		}
		for i := uint32(0); i < count; i++ {
			off := LlmShmHeaderBytes + LlmTopKEntryBytes*int(i)
			e := TopKEntry{
				TokenID:   binary.LittleEndian.Uint32(win[off : off+4]),
				LogitFP16: binary.LittleEndian.Uint16(win[off+4 : off+6]),
				Pad:       binary.LittleEndian.Uint16(win[off+6 : off+8]),
			}
			if e.Pad != 0 {
				return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] entry %d has non-zero pad 0x%x", slot, i, e.Pad)
			}
			res.Entries = append(res.Entries, e)
		}
		if len(res.Entries) > 0 {
			res.Token = res.Entries[0].TokenID
		}
	case LlmStatusNaNReset:
		if count != 0 {
			return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] NaN-reset header has non-zero topKCount %d", slot, count)
		}
		res.NaNDetected = true
		res.Token = TokenInvalid
	default:
		return TopKResult{}, fmt.Errorf("vaneserver: SHM_SLOT[%d] unknown Top-K status %d", slot, status)
	}
	return res, nil
}

// encodeErrResponse encodes a 20-byte TAG_ERR response as a slice.
func encodeErrResponse(reqID uint64, code uint32) []byte {
	pkt := EncodeResponse(TagErr, reqID, code)
	return pkt[:]
}
