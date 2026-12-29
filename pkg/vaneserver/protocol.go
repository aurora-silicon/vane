// Package vaneserver provides a pure-Go (CGO_ENABLED=0, stdlib-only) client for
// Vane's formally verified persistent static aarch64-linux ELF64 servers
// (Vane.Spec.VaneServer).
//
// It manages the shared ping-pong SHM_SLOT region (inherited by the server on
// fd 3 via memfd_create + mmap), speaks the framed little-endian binary wire
// protocol over stdin/stdout pipes, exposes zero-copy slot input/output slices,
// and ships an in-memory MockClient for portable offline testing.
package vaneserver

import (
	"encoding/binary"
	"fmt"
	"math"
)

// Wire protocol and alignment constants matching Vane/Spec/VaneServer.lean and
// Vane/Spec/Machine.lean byte-for-byte.
const (
	// HeaderSize is the fixed wire header size in bytes (tag u32, flags u32, reqId u64).
	HeaderSize = 16
	// RunSlotPacketSize is the fixed byte size of a TAG_RUN_SLOT request packet.
	RunSlotPacketSize = 20
	// RespPacketSize is the fixed byte size of a TAG_SLOT_DONE or TAG_ERR response packet.
	RespPacketSize = 20

	// Request packet tags (host -> server on stdin).
	TagRunSlot      uint32 = 1
	TagPrefillChunk uint32 = 2
	TagDecodeBatch  uint32 = 3
	TagFreeSlot     uint32 = 4

	// Response packet tags (server -> host on stdout).
	TagSlotDone     uint32 = 0x81
	TagPrefillOK    uint32 = 0x82
	TagDecodeTokens uint32 = 0x83
	TagFreeOK       uint32 = 0x84
	TagErr          uint32 = 0xff

	// Structured per-request error codes returned in TAG_ERR packets without killing the server.
	ErrFP16NaN    uint32 = 1
	ErrFP16NeNorm uint32 = 2
	ErrBadSlot    uint32 = 3
	ErrBadPos     uint32 = 4
	ErrBadTag     uint32 = 5

	// PageSize16K is Apple Silicon's 16 KiB host page size required for SHM_SLOT totalSize.
	PageSize16K = 16384
	// RowAlignBytes is the 64-byte DMA line alignment for ANE FP16 surface rows.
	RowAlignBytes = 64
)

// PacketHeader represents the 16-byte framed binary header shared by all
// VaneServer request and response packets.
type PacketHeader struct {
	Tag   uint32
	Flags uint32
	ReqID uint64
}

// ResponsePacket represents a fixed 20-byte VaneServer response packet
// (TAG_SLOT_DONE with Payload=shmSlotIdx, or TAG_ERR with Payload=errCode).
type ResponsePacket struct {
	Tag     uint32
	Flags   uint32
	ReqID   uint64
	Payload uint32
}

// ServerError represents an in-band TAG_ERR response returned by a VaneServer.
// Receiving a ServerError does not terminate the server process; subsequent
// valid requests continue normally.
type ServerError struct {
	ReqID uint64
	Code  uint32
}

// Error formats the structured VaneServer error code and correlation ID.
func (e *ServerError) Error() string {
	if e == nil {
		return "<nil>"
	}
	return fmt.Sprintf("vaneserver: req %d rejected with %s (code %d)", e.ReqID, ErrCodeName(e.Code), e.Code)
}

// ErrCodeName returns the canonical Vane.Spec.VaneServer name for a TAG_ERR code.
func ErrCodeName(code uint32) string {
	switch code {
	case ErrFP16NaN:
		return "ERR_FP16_NAN"
	case ErrFP16NeNorm:
		return "ERR_FP16_NENORM"
	case ErrBadSlot:
		return "ERR_BAD_SLOT"
	case ErrBadPos:
		return "ERR_BAD_POS"
	case ErrBadTag:
		return "ERR_BAD_TAG"
	default:
		return fmt.Sprintf("ERR_UNKNOWN(%d)", code)
	}
}

// EncodeRunSlot encodes a 20-byte little-endian TAG_RUN_SLOT request packet.
func EncodeRunSlot(reqID uint64, slot uint32) [RunSlotPacketSize]byte {
	var buf [RunSlotPacketSize]byte
	binary.LittleEndian.PutUint32(buf[0:4], TagRunSlot)
	binary.LittleEndian.PutUint32(buf[4:8], 0)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], slot)
	return buf
}

// EncodeResponse encodes a 20-byte little-endian VaneServer response packet
// (TAG_SLOT_DONE or TAG_ERR).
func EncodeResponse(tag uint32, reqID uint64, payload uint32) [RespPacketSize]byte {
	var buf [RespPacketSize]byte
	binary.LittleEndian.PutUint32(buf[0:4], tag)
	binary.LittleEndian.PutUint32(buf[4:8], 0)
	binary.LittleEndian.PutUint64(buf[8:16], reqID)
	binary.LittleEndian.PutUint32(buf[16:20], payload)
	return buf
}

// DecodeHeader decodes a 16-byte little-endian VanePacketHeader.
func DecodeHeader(buf [HeaderSize]byte) PacketHeader {
	return PacketHeader{
		Tag:   binary.LittleEndian.Uint32(buf[0:4]),
		Flags: binary.LittleEndian.Uint32(buf[4:8]),
		ReqID: binary.LittleEndian.Uint64(buf[8:16]),
	}
}

// DecodeResponse decodes a 20-byte little-endian VaneServer response packet.
func DecodeResponse(buf [RespPacketSize]byte) ResponsePacket {
	return ResponsePacket{
		Tag:     binary.LittleEndian.Uint32(buf[0:4]),
		Flags:   binary.LittleEndian.Uint32(buf[4:8]),
		ReqID:   binary.LittleEndian.Uint64(buf[8:16]),
		Payload: binary.LittleEndian.Uint32(buf[16:20]),
	}
}

// AlignUp rounds positive n up to a multiple of align (returning n when align <= 0 or n <= 0).
// Returns 0 if rounding n up would overflow int.
func AlignUp(n, align int) int {
	if align <= 0 || n <= 0 {
		return n
	}
	rem := n % align
	if rem == 0 {
		return n
	}
	add := align - rem
	if n > math.MaxInt-add {
		return 0
	}
	return n + add
}

// SurfaceRowStride returns the 64-byte-aligned row stride in bytes for w FP16 elements.
// Returns 0 when w <= 0 or the result would overflow int.
func SurfaceRowStride(w int) int {
	if w <= 0 || w > (math.MaxInt-(RowAlignBytes-1))/2 {
		return 0
	}
	return AlignUp(2*w, RowAlignBytes)
}

// SurfacePlaneStride returns the byte stride of one [h, w] FP16 spatial plane.
// Returns 0 when h <= 0, w <= 0, or the result would overflow int.
func SurfacePlaneStride(h, w int) int {
	if h <= 0 {
		return 0
	}
	rs := SurfaceRowStride(w)
	if rs == 0 || h > math.MaxInt/rs {
		return 0
	}
	return h * rs
}

// SurfaceSpan returns the total byte size of a [1, c, h, w] FP16 ANE CHW surface.
// Returns 0 when c <= 0, h <= 0, w <= 0, or the result would overflow int.
func SurfaceSpan(c, h, w int) int {
	if c <= 0 {
		return 0
	}
	ps := SurfacePlaneStride(h, w)
	if ps == 0 || c > math.MaxInt/ps {
		return 0
	}
	return c * ps
}
