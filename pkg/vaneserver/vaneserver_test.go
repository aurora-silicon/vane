package vaneserver

import (
	"bytes"
	"encoding/binary"
	"errors"
	"math"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func sampleMultiIOMeta() Meta {
	return Meta{
		Target:     "h17",
		Stages:     2,
		Bytes:      65536,
		Out:        "/tmp/model.elf",
		NumSlots:   2,
		InOffset:   0,
		InBytes:    192,
		OutOffset:  192,
		OutBytes:   128,
		SlotStride: 320,
		TotalSize:  PageSize16K,
		ReqNonNaN:  true,
		ReqNeNorm:  true,
		Inputs: []TensorMeta{
			{Name: "x", Bytes: 128},
			{Name: "state_in", Bytes: 64},
		},
		Outputs: []TensorMeta{
			{Name: "y", Bytes: 64},
			{Name: "state_out", Bytes: 64},
		},
	}
}

func TestParseAndValidateMeta(t *testing.T) {
	rawJSON := `{"target":"h17","stages":1,"bytes":131072,"out":"/tmp/relu.elf","num_slots":2,"in_offset":0,"in_bytes":128,"out_offset":128,"out_bytes":128,"slot_stride":256,"total_size":16384,"req_non_nan":true,"req_ne_norm":false,"inputs":[{"name":"x","bytes":128}],"outputs":[{"name":"y","bytes":128}]}`

	meta, err := ParseMeta([]byte(rawJSON))
	if err != nil {
		t.Fatalf("ParseMeta valid json: %v", err)
	}
	if meta.Target != "h17" || meta.Stages != 1 || meta.NumSlots != 2 || meta.TotalSize != PageSize16K {
		t.Fatalf("unexpected parsed meta: %+v", meta)
	}
	if !meta.ReqNonNaN || meta.ReqNeNorm {
		t.Fatalf("unexpected guard flags: req_non_nan=%v req_ne_norm=%v", meta.ReqNonNaN, meta.ReqNeNorm)
	}
	if len(meta.Inputs) != 1 || meta.Inputs[0].Name != "x" || meta.Inputs[0].Bytes != 128 {
		t.Fatalf("unexpected inputs: %+v", meta.Inputs)
	}
	if len(meta.Outputs) != 1 || meta.Outputs[0].Name != "y" || meta.Outputs[0].Bytes != 128 {
		t.Fatalf("unexpected outputs: %+v", meta.Outputs)
	}

	// LoadMeta from disk.
	metaPath := filepath.Join(t.TempDir(), "meta.json")
	if err := os.WriteFile(metaPath, []byte(rawJSON), 0o600); err != nil {
		t.Fatalf("write meta file: %v", err)
	}
	loaded, err := LoadMeta(metaPath)
	if err != nil {
		t.Fatalf("LoadMeta: %v", err)
	}
	if loaded.InBytes != 128 || loaded.OutBytes != 128 || len(loaded.Inputs) != 1 {
		t.Fatalf("unexpected loaded meta: %+v", loaded)
	}

	// Minimal meta without explicit Inputs/Outputs arrays is valid.
	minimal := Meta{
		Target:     "h17",
		Stages:     1,
		NumSlots:   2,
		InOffset:   0,
		InBytes:    64,
		OutOffset:  64,
		OutBytes:   64,
		SlotStride: 128,
		TotalSize:  PageSize16K,
	}
	if err := minimal.Validate(); err != nil {
		t.Fatalf("minimal meta should validate: %v", err)
	}

	// Negative cases.
	badCases := []struct {
		name   string
		mutate func(m *Meta)
	}{
		{"num_slots=1", func(m *Meta) { m.NumSlots = 1 }},
		{"num_slots=0", func(m *Meta) { m.NumSlots = 0 }},
		{"total_size=0", func(m *Meta) { m.TotalSize = 0 }},
		{"total_size unaligned", func(m *Meta) { m.TotalSize = PageSize16K + 64 }},
		{"in_bytes=0", func(m *Meta) { m.InBytes = 0; m.Inputs = nil }},
		{"out_bytes=0", func(m *Meta) { m.OutBytes = 0; m.Outputs = nil }},
		{"slot_stride=0", func(m *Meta) { m.SlotStride = 0 }},
		{"negative in_offset", func(m *Meta) { m.InOffset = -64 }},
		{"negative out_offset", func(m *Meta) { m.OutOffset = -64 }},
		{"overlapping in/out", func(m *Meta) { m.OutOffset = 64 }},
		{"overlapping reverse", func(m *Meta) { m.InOffset = 64; m.OutOffset = 0 }},
		{"out exceeds slot_stride", func(m *Meta) { m.SlotStride = 256 }},
		{"slots exceed total_size", func(m *Meta) { m.SlotStride = PageSize16K }},
		{"inputs sum mismatch", func(m *Meta) { m.Inputs[0].Bytes = 64 }},
		{"outputs sum mismatch", func(m *Meta) { m.Outputs[1].Bytes = 128 }},
		{"input non-positive bytes", func(m *Meta) { m.Inputs = []TensorMeta{{Name: "a", Bytes: 0}, {Name: "b", Bytes: 192}} }},
		{"output non-positive bytes", func(m *Meta) { m.Outputs = []TensorMeta{{Name: "a", Bytes: -64}, {Name: "b", Bytes: 192}} }},
		{"negative stages", func(m *Meta) { m.Stages = -1 }},
		{"huge in_offset+in_bytes no signed overflow", func(m *Meta) { m.InOffset = math.MaxInt - 16; m.InBytes = 64; m.Inputs = nil }},
		{"huge out_offset+out_bytes no signed overflow", func(m *Meta) { m.OutOffset = math.MaxInt - 16; m.OutBytes = 64; m.Outputs = nil }},
	}
	if uint64(math.MaxInt) > math.MaxUint32 {
		badCases = append(badCases, struct {
			name   string
			mutate func(m *Meta)
		}{
			name: "num_slots exceeds uint32 max",
			mutate: func(m *Meta) {
				m.NumSlots = int(uint64(math.MaxUint32) + 1)
			},
		})
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			m := sampleMultiIOMeta()
			tc.mutate(&m)
			if err := m.Validate(); err == nil {
				t.Fatalf("expected validation error for %s, got nil (meta=%+v)", tc.name, m)
			}
		})
	}

	if _, err := ParseMeta([]byte(`{not-json`)); err == nil {
		t.Fatalf("expected JSON decode error")
	}
}

func TestWireCodecAndServerError(t *testing.T) {
	reqID := uint64(0x0102030405060708)
	pkt := EncodeRunSlot(reqID, 1)
	if len(pkt) != RunSlotPacketSize {
		t.Fatalf("RunSlot packet size = %d, want %d", len(pkt), RunSlotPacketSize)
	}
	var hdrBytes [HeaderSize]byte
	copy(hdrBytes[:], pkt[:HeaderSize])
	hdr := DecodeHeader(hdrBytes)
	if hdr.Tag != TagRunSlot || hdr.Flags != 0 || hdr.ReqID != reqID {
		t.Fatalf("unexpected decoded header: %+v", hdr)
	}
	if slot := binary.LittleEndian.Uint32(pkt[16:20]); slot != 1 {
		t.Fatalf("decoded slot = %d, want 1", slot)
	}

	donePkt := EncodeResponse(TagSlotDone, reqID, 1)
	doneResp := DecodeResponse(donePkt)
	if doneResp.Tag != TagSlotDone || doneResp.Flags != 0 || doneResp.ReqID != reqID || doneResp.Payload != 1 {
		t.Fatalf("unexpected decoded TAG_SLOT_DONE: %+v", doneResp)
	}

	errPkt := EncodeResponse(TagErr, reqID, ErrFP16NeNorm)
	errResp := DecodeResponse(errPkt)
	if errResp.Tag != TagErr || errResp.Flags != 0 || errResp.ReqID != reqID || errResp.Payload != ErrFP16NeNorm {
		t.Fatalf("unexpected decoded TAG_ERR: %+v", errResp)
	}

	codes := map[uint32]string{
		ErrFP16NaN:    "ERR_FP16_NAN",
		ErrFP16NeNorm: "ERR_FP16_NENORM",
		ErrBadSlot:    "ERR_BAD_SLOT",
		ErrBadPos:     "ERR_BAD_POS",
		ErrBadTag:     "ERR_BAD_TAG",
		99:            "ERR_UNKNOWN(99)",
	}
	for code, want := range codes {
		if got := ErrCodeName(code); got != want {
			t.Errorf("ErrCodeName(%d) = %q, want %q", code, got, want)
		}
		se := &ServerError{ReqID: 7, Code: code}
		if !strings.Contains(se.Error(), want) {
			t.Errorf("ServerError.Error() = %q, expected %q", se.Error(), want)
		}
	}
	var nilErr *ServerError
	if nilErr.Error() != "<nil>" {
		t.Errorf("nil ServerError.Error() = %q", nilErr.Error())
	}
}

func TestSurfaceGeometryHelpers(t *testing.T) {
	if got := SurfaceRowStride(1); got != 64 {
		t.Fatalf("SurfaceRowStride(1) = %d, want 64", got)
	}
	if got := SurfaceRowStride(32); got != 64 {
		t.Fatalf("SurfaceRowStride(32) = %d, want 64", got)
	}
	if got := SurfaceRowStride(33); got != 128 {
		t.Fatalf("SurfaceRowStride(33) = %d, want 128", got)
	}
	if got := SurfacePlaneStride(8, 33); got != 8*128 {
		t.Fatalf("SurfacePlaneStride(8, 33) = %d, want %d", got, 8*128)
	}
	if got := SurfaceSpan(16, 8, 33); got != 16*8*128 {
		t.Fatalf("SurfaceSpan(16, 8, 33) = %d, want %d", got, 16*8*128)
	}
	if SurfaceRowStride(0) != 0 || SurfaceRowStride(-1) != 0 || SurfaceRowStride(math.MaxInt) != 0 {
		t.Fatalf("SurfaceRowStride failed non-positive/overflow checks")
	}
	if SurfacePlaneStride(0, 8) != 0 || SurfacePlaneStride(math.MaxInt, 1) != 0 {
		t.Fatalf("SurfacePlaneStride failed non-positive/overflow checks")
	}
	if SurfaceSpan(0, 8, 8) != 0 || SurfaceSpan(math.MaxInt, 1, 1) != 0 {
		t.Fatalf("SurfaceSpan failed non-positive/overflow checks")
	}
	if got := AlignUp(math.MaxInt, 64); got != 0 {
		t.Fatalf("AlignUp(math.MaxInt, 64) = %d, want 0 (overflow guard)", got)
	}
	if got := AlignUp(64, 64); got != 64 {
		t.Fatalf("AlignUp(64, 64) = %d, want 64", got)
	}
}

func TestMockClientPingPongZeroCopyAndErrorSurvival(t *testing.T) {
	meta := sampleMultiIOMeta()
	var failNext bool
	mock, err := NewMockClient(meta, func(slot int, inputs, outputs [][]byte) error {
		if failNext {
			failNext = false
			return &ServerError{Code: ErrFP16NaN}
		}
		for i := range outputs[0] {
			outputs[0][i] = inputs[0][i] ^ byte(slot+1)
		}
		for i := range outputs[1] {
			outputs[1][i] = inputs[1][i] + byte(slot+10)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("NewMockClient: %v", err)
	}
	defer func() { _ = mock.Close() }()

	if mock.InputCount() != 2 || mock.OutputCount() != 2 {
		t.Fatalf("unexpected io counts: in=%d out=%d", mock.InputCount(), mock.OutputCount())
	}
	if nm, ok := mock.InputName(1); !ok || nm != "state_in" {
		t.Fatalf("InputName(1) = (%q, %v)", nm, ok)
	}
	if sz, ok := mock.OutputSize(1); !ok || sz != 64 {
		t.Fatalf("OutputSize(1) = (%d, %v)", sz, ok)
	}
	if _, ok := mock.InputName(2); ok {
		t.Fatalf("expected InputName(2) false")
	}
	if _, ok := mock.OutputSize(-1); ok {
		t.Fatalf("expected OutputSize(-1) false")
	}

	// Ping-pong slot isolation.
	in0a, ok := mock.SlotInput(0, 0)
	if !ok || len(in0a) != 128 || cap(in0a) != 128 {
		t.Fatalf("SlotInput(0, 0) invalid: ok=%v len=%d cap=%d", ok, len(in0a), cap(in0a))
	}
	in0b, _ := mock.SlotInput(0, 1)
	in1a, _ := mock.SlotInput(1, 0)
	in1b, _ := mock.SlotInput(1, 1)
	for i := range in0a {
		in0a[i] = 0x11
	}
	for i := range in0b {
		in0b[i] = 0x20
	}
	for i := range in1a {
		in1a[i] = 0xaa
	}
	for i := range in1b {
		in1b[i] = 0x30
	}

	if err := mock.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0): %v", err)
	}
	out0a, _ := mock.SlotOutput(0, 0)
	out0b, _ := mock.SlotOutput(0, 1)
	out1a, _ := mock.SlotOutput(1, 0)
	if out0a[0] != (0x11^1) || out0b[0] != (0x20+10) {
		t.Fatalf("unexpected slot 0 output: %x %x", out0a[0], out0b[0])
	}
	if out1a[0] != 0 {
		t.Fatalf("slot 1 output was mutated by RunSlot(0): got %x", out1a[0])
	}

	if err := mock.RunSlot(1); err != nil {
		t.Fatalf("RunSlot(1): %v", err)
	}
	out1b, _ := mock.SlotOutput(1, 1)
	if out1a[0] != (0xaa^2) || out1b[0] != (0x30+11) {
		t.Fatalf("unexpected slot 1 output: %x %x", out1a[0], out1b[0])
	}
	if out0a[0] != (0x11 ^ 1) {
		t.Fatalf("slot 0 output was mutated by RunSlot(1): got %x", out0a[0])
	}

	// Simulated TAG_ERR survival.
	failNext = true
	err = mock.RunSlot(0)
	var se *ServerError
	if !errors.As(err, &se) || se.Code != ErrFP16NaN || se.ReqID != 3 {
		t.Fatalf("expected *ServerError{ReqID:3, Code:ErrFP16NaN}, got %v", err)
	}
	if err := mock.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0) after ServerError should succeed: %v", err)
	}

	// StepInto zero-copy aliasing path.
	zIn0, _ := mock.SlotInput(0, 0)
	zIn1, _ := mock.SlotInput(0, 1)
	zOut0, _ := mock.SlotOutput(0, 0)
	zOut1, _ := mock.SlotOutput(0, 1)
	for i := range zIn0 {
		zIn0[i] = 0x55
	}
	for i := range zIn1 {
		zIn1[i] = 0x05
	}
	if err := mock.StepInto([][]byte{zIn0, zIn1}, [][]byte{zOut0, zOut1}); err != nil {
		t.Fatalf("StepInto zero-copy: %v", err)
	}
	if zOut0[0] != (0x55^1) || zOut1[0] != (0x05+10) {
		t.Fatalf("unexpected zero-copy output: %x %x", zOut0[0], zOut1[0])
	}

	// StepInto copy path.
	cIn0 := bytes.Repeat([]byte{0x77}, 128)
	cIn1 := bytes.Repeat([]byte{0x09}, 64)
	cOut0 := make([]byte, 64)
	cOut1 := make([]byte, 64)
	if err := mock.StepInto([][]byte{cIn0, cIn1}, [][]byte{cOut0, cOut1}); err != nil {
		t.Fatalf("StepInto copy: %v", err)
	}
	if cOut0[0] != (0x77^1) || cOut1[0] != (0x09+10) {
		t.Fatalf("unexpected copy output: %x %x", cOut0[0], cOut1[0])
	}

	// StepInto input length mismatch on input[1] must NOT partially mutate SlotInput(0, 0).
	beforeIn0 := append([]byte(nil), zIn0...)
	newIn0 := bytes.Repeat([]byte{0xee}, 128)
	if err := mock.StepInto([][]byte{newIn0, make([]byte, 32)}, [][]byte{cOut0, cOut1}); err == nil {
		t.Fatalf("expected StepInto error for input[1] length mismatch")
	}
	if !bytes.Equal(zIn0, beforeIn0) {
		t.Fatalf("StepInto partially mutated SlotInput(0, 0) on input[1] length error")
	}

	// StepInto rejects swapped / cross-aliased / partially overlapping slot-0 buffers.
	if err := mock.StepInto([][]byte{zIn0, zIn0[:64]}, [][]byte{cOut0, cOut1}); !errors.Is(err, ErrAliasedBuffer) {
		t.Fatalf("expected ErrAliasedBuffer for cross-aliased input, got %v", err)
	}
	if err := mock.StepInto([][]byte{cIn0, cIn1}, [][]byte{zOut1, zOut0}); !errors.Is(err, ErrAliasedBuffer) {
		t.Fatalf("expected ErrAliasedBuffer for swapped outputs, got %v", err)
	}
	if err := mock.StepInto([][]byte{zIn0, zIn1}, [][]byte{zOut0, zOut0}); !errors.Is(err, ErrAliasedBuffer) {
		t.Fatalf("expected ErrAliasedBuffer for duplicate output alias, got %v", err)
	}
	if !bytes.Equal(zIn0, beforeIn0) {
		t.Fatalf("StepInto mutated SlotInput(0, 0) on aliasing rejection")
	}

	// Concurrent StepInto safety under -race.
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(v byte) {
			defer wg.Done()
			inA := bytes.Repeat([]byte{v}, 128)
			inB := bytes.Repeat([]byte{v}, 64)
			outA := make([]byte, 64)
			outB := make([]byte, 64)
			for iter := 0; iter < 10; iter++ {
				if err := mock.StepInto([][]byte{inA, inB}, [][]byte{outA, outB}); err != nil {
					t.Errorf("concurrent StepInto: %v", err)
					return
				}
				if outA[0] != (v^1) || outB[0] != (v+10) {
					t.Errorf("concurrent StepInto mismatch: got %x/%x", outA[0], outB[0])
					return
				}
			}
		}(byte(g + 1))
	}
	wg.Wait()

	// Invalid slot & Close idempotency.
	if err := mock.RunSlot(2); !errors.Is(err, ErrInvalidSlot) {
		t.Fatalf("expected ErrInvalidSlot, got %v", err)
	}
	if err := mock.Close(); err != nil {
		t.Fatalf("first Close: %v", err)
	}
	if err := mock.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if err := mock.RunSlot(0); !errors.Is(err, ErrClosed) {
		t.Fatalf("RunSlot after Close = %v, want ErrClosed", err)
	}
	if _, ok := mock.SlotInput(0, 0); ok {
		t.Fatalf("SlotInput after Close should return false")
	}
}
