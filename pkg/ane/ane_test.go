package ane_test

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"testing"

	"github.com/aurora-silicon/vane/pkg/ane"
	"github.com/aurora-silicon/vane/pkg/fp16"
)

// Compile-time checks verifying public transport interfaces and implementations.
var (
	_ ane.Transport                = ane.LinuxTransport{}
	_ ane.ExternalSurfaceTransport = ane.LinuxTransport{}
	_ ane.Transport                = (*ane.MockTransport)(nil)
	_ ane.Transport                = (*ane.ExternalMockTransport)(nil)
	_ ane.ExternalSurfaceTransport = (*ane.ExternalMockTransport)(nil)
)

type synthSurface struct {
	dir  uint32 // 1 = input, 2 = output
	size uint64
}

// buildSyntheticHWX constructs a valid minimal ABI v3 HWX binary in memory
// accepted by BuildSectionsFromHWX and MockTransport.H16Load.
func buildSyntheticHWX(chip uint32, surfaces []synthSurface, tag string) []byte {
	var subtype uint32
	switch chip {
	case ane.ChipH16:
		subtype = 7
	case ane.ChipH17:
		subtype = 9
	default:
		panic(fmt.Sprintf("unsupported chip %d", chip))
	}

	taskWords := 9 + 2*len(surfaces)
	textBytes := make([]byte, ane.PrologueFrameBytes+4*taskWords)
	binary.LittleEndian.PutUint32(textBytes[ane.PrologueFrameBytes:], uint32(taskWords)<<16)
	recOff := ane.PrologueFrameBytes + 4*9
	for k := range surfaces {
		hdr := (uint32(1) << 29) | (uint32(k) << 23)
		binary.LittleEndian.PutUint32(textBytes[recOff:], hdr)
		binary.LittleEndian.PutUint32(textBytes[recOff+4:], 0)
		recOff += 8
	}

	var cmds bytes.Buffer
	ncmds := uint32(0)

	const (
		textSegSize    = 72 + 80
		fvmlibSegSize  = 72 + 80
		bufRefSize     = 32
		tensorDescSize = 0x90
	)
	progDescSize := 0x10 * (len(surfaces) + 2)
	sizeofcmds := textSegSize + len(surfaces)*(fvmlibSegSize+bufRefSize+tensorDescSize) + progDescSize
	textFileOff := uint32(32 + sizeofcmds)

	{
		seg := make([]byte, textSegSize)
		binary.LittleEndian.PutUint32(seg[0:], 0x19)
		binary.LittleEndian.PutUint32(seg[4:], textSegSize)
		copy(seg[8:24], "__TEXT")
		binary.LittleEndian.PutUint32(seg[0x40:], 1)
		sec := seg[72:]
		copy(sec[0:16], "__text")
		binary.LittleEndian.PutUint64(sec[0x20:], 0x10000)
		binary.LittleEndian.PutUint64(sec[0x28:], uint64(len(textBytes)))
		binary.LittleEndian.PutUint32(sec[0x30:], textFileOff)
		cmds.Write(seg)
		ncmds++
	}

	for k, sf := range surfaces {
		vmBase := uint64(0x200000) + uint64(k)*0x100000
		shortName := fmt.Sprintf("%s_%d", tag, k)
		if len(shortName) > 7 {
			shortName = fmt.Sprintf("b%d", k)
		}

		seg := make([]byte, fvmlibSegSize)
		binary.LittleEndian.PutUint32(seg[0:], 0x19)
		binary.LittleEndian.PutUint32(seg[4:], fvmlibSegSize)
		copy(seg[8:24], "__FVMLIB")
		binary.LittleEndian.PutUint64(seg[0x20:], sf.size)
		binary.LittleEndian.PutUint32(seg[0x3c:], sf.dir)
		binary.LittleEndian.PutUint32(seg[0x40:], 1)
		sec := seg[72:]
		copy(sec[0:16], shortName)
		binary.LittleEndian.PutUint64(sec[0x20:], vmBase)
		binary.LittleEndian.PutUint64(sec[0x28:], sf.size)
		cmds.Write(seg)
		ncmds++

		refCmd := make([]byte, bufRefSize)
		binary.LittleEndian.PutUint32(refCmd[0:], 0x40)
		binary.LittleEndian.PutUint32(refCmd[4:], bufRefSize)
		copy(refCmd[24:32], shortName)
		cmds.Write(refCmd)
		ncmds++

		td := make([]byte, tensorDescSize)
		binary.LittleEndian.PutUint32(td[0:], 4)
		binary.LittleEndian.PutUint32(td[4:], tensorDescSize)
		binary.LittleEndian.PutUint32(td[8:], 3)
		binary.LittleEndian.PutUint32(td[0x14:], sf.dir)
		binary.LittleEndian.PutUint32(td[0x28:], 1)
		binary.LittleEndian.PutUint64(td[0x50:], sf.size)
		binary.LittleEndian.PutUint32(td[0x7c:], 0x80)
		copy(td[0x80:0x90], shortName)
		cmds.Write(td)
		ncmds++
	}

	{
		pd := make([]byte, progDescSize)
		binary.LittleEndian.PutUint32(pd[0:], 4)
		binary.LittleEndian.PutUint32(pd[4:], uint32(progDescSize))
		binary.LittleEndian.PutUint32(pd[8:], 4)
		for k := range surfaces {
			vmBase := uint64(0x200000) + uint64(k)*0x100000
			binary.LittleEndian.PutUint64(pd[0x10*(k+1):], vmBase)
		}
		cmds.Write(pd)
		ncmds++
	}

	hdr := make([]byte, 32)
	binary.LittleEndian.PutUint32(hdr[0x00:], 0xbeefface)
	binary.LittleEndian.PutUint32(hdr[0x04:], 0x80)
	binary.LittleEndian.PutUint32(hdr[0x08:], subtype)
	binary.LittleEndian.PutUint32(hdr[0x0c:], 2)
	binary.LittleEndian.PutUint32(hdr[0x10:], ncmds)
	binary.LittleEndian.PutUint32(hdr[0x14:], uint32(cmds.Len()))
	binary.LittleEndian.PutUint32(hdr[0x18:], 0x200000)
	binary.LittleEndian.PutUint32(hdr[0x1c:], 0)

	var out bytes.Buffer
	out.Write(hdr)
	out.Write(cmds.Bytes())
	out.Write(textBytes)
	return out.Bytes()
}

func writeSingleStageChainFixture(t *testing.T, chip uint32, inBytes, outBytes int, reqNeNorm bool) string {
	t.Helper()
	dir := t.TempDir()
	hwx := buildSyntheticHWX(chip, []synthSurface{
		{dir: 1, size: uint64(inBytes)},
		{dir: 2, size: uint64(outBytes)},
	}, "s0")
	if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o644); err != nil {
		t.Fatalf("write hwx: %v", err)
	}
	stageManifest := map[string]any{
		"verification":            ane.ChainVerificationSemantic,
		"requires_non_nan_inputs": true,
		"requires_ne_norm_inputs": reqNeNorm,
		"outputs": []map[string]any{
			{
				"name":   "y",
				"offset": 0,
				"bytes":  outBytes,
			},
		},
	}
	smBytes, err := json.Marshal(stageManifest)
	if err != nil {
		t.Fatalf("marshal stage manifest: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "stage0.manifest.json"), smBytes, 0o644); err != nil {
		t.Fatalf("write stage manifest: %v", err)
	}
	chainDoc := map[string]any{
		"version":                 ane.ChainManifestVersionV2,
		"kind":                    ane.ChainKindDAG,
		"verification":            ane.ChainVerificationSemantic,
		"requires_non_nan_inputs": true,
		"requires_ne_norm_inputs": reqNeNorm,
		"inputs": []map[string]any{
			{"name": "x", "bytes": inBytes},
		},
		"stages": []map[string]any{
			{
				"name":     "stage_0",
				"hwx":      "stage0.hwx",
				"manifest": "stage0.manifest.json",
				"inputs": []map[string]any{
					{"from": "input", "index": 0},
				},
			},
		},
		"outputs": []map[string]any{
			{"name": "y", "stage": "stage_0", "output": 0},
		},
	}
	cmBytes, err := json.Marshal(chainDoc)
	if err != nil {
		t.Fatalf("marshal chain manifest: %v", err)
	}
	chainPath := filepath.Join(dir, "chain.json")
	if err := os.WriteFile(chainPath, cmBytes, 0o644); err != nil {
		t.Fatalf("write chain manifest: %v", err)
	}
	return chainPath
}

func defaultH17Devices() map[string]ane.MockDeviceSpec {
	return map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion:  ane.ABIV3,
			ChipFamily:  ane.ChipH17,
			SectionSize: 16 << 20,
			BindSize:    64 << 20,
			ExecIOSize:  64 << 20,
		},
	}
}

func doubleFP16Compute(inputs [][]byte, _ int) []byte {
	in := inputs[0]
	out := make([]byte, len(in))
	for i := 0; i+1 < len(in); i += 2 {
		v := fp16.ToFloat32(binary.LittleEndian.Uint16(in[i:]))
		u := fp16.FromFloat32Canonical(2.0 * v)
		binary.LittleEndian.PutUint16(out[i:], u)
	}
	return out
}

func TestDeviceProbeDiscoverAndErrNoMatchingDevice(t *testing.T) {
	if ane.ExitSkip != 4 {
		t.Fatalf("ExitSkip = %d, want 4", ane.ExitSkip)
	}

	mt := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV2, ChipFamily: ane.ChipH14},
		"/dev/accel/accel1": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, nil)

	all, err := ane.ProbeDevices(mt, "")
	if err != nil {
		t.Fatalf("ProbeDevices: %v", err)
	}
	if len(all) != 2 {
		t.Fatalf("ProbeDevices returned %d devices, want 2", len(all))
	}
	if !ane.IsKnownANE(all[0]) || !ane.IsKnownANE(all[1]) {
		t.Fatalf("expected known ANE devices: %+v", all)
	}

	v3, err := ane.ProbeDevicesFilter(mt, "", ane.ABIV3)
	if err != nil {
		t.Fatalf("ProbeDevicesFilter: %v", err)
	}
	if len(v3) != 1 || v3[0].Path != "/dev/accel/accel1" || v3[0].ChipFamily != ane.ChipH17 {
		t.Fatalf("unexpected v3 devices: %+v", v3)
	}

	fd, caps, err := ane.DiscoverDevice(mt, "", ane.ChipH17)
	if err != nil {
		t.Fatalf("DiscoverDevice: %v", err)
	}
	defer func() { _ = mt.Close(fd) }()
	if caps.Path != "/dev/accel/accel1" || caps.ABIVersion != ane.ABIV3 {
		t.Fatalf("unexpected caps: %+v", caps)
	}

	// Wrong chip -> ErrNoMatchingDevice.
	if _, _, err := ane.DiscoverDevice(mt, "", ane.ChipH16); !errors.Is(err, ane.ErrNoMatchingDevice) {
		t.Fatalf("DiscoverDevice(H16) err = %v, want ErrNoMatchingDevice", err)
	}

	// Empty device set -> ErrNoMatchingDevice.
	empty := ane.NewMockTransport(nil, nil)
	if _, _, err := ane.DiscoverDevice(empty, "", 0); !errors.Is(err, ane.ErrNoMatchingDevice) {
		t.Fatalf("DiscoverDevice(empty) err = %v, want ErrNoMatchingDevice", err)
	}

	// Missing explicit device path -> ErrNoMatchingDevice.
	if _, _, err := ane.DiscoverDevice(mt, "/dev/accel/accel9", 0); !errors.Is(err, ane.ErrNoMatchingDevice) {
		t.Fatalf("DiscoverDevice(missing) err = %v, want ErrNoMatchingDevice", err)
	}
}

func TestSurfaceStrideHelpers(t *testing.T) {
	if got := ane.AlignUp(0, 64); got != 0 {
		t.Fatalf("AlignUp(0, 64) = %d, want 0", got)
	}
	if got := ane.AlignUp(1, 64); got != 64 {
		t.Fatalf("AlignUp(1, 64) = %d, want 64", got)
	}
	if got := ane.AlignUp(64, 64); got != 64 {
		t.Fatalf("AlignUp(64, 64) = %d, want 64", got)
	}
	if got := ane.AlignUp(66, 64); got != 128 {
		t.Fatalf("AlignUp(66, 64) = %d, want 128", got)
	}

	if got := ane.SurfaceRowStride(1); got != 64 {
		t.Fatalf("SurfaceRowStride(1) = %d, want 64", got)
	}
	if got := ane.SurfaceRowStride(32); got != 64 {
		t.Fatalf("SurfaceRowStride(32) = %d, want 64", got)
	}
	if got := ane.SurfaceRowStride(33); got != 128 {
		t.Fatalf("SurfaceRowStride(33) = %d, want 128", got)
	}
	if got := ane.SurfacePlaneStride(4, 33); got != 512 {
		t.Fatalf("SurfacePlaneStride(4, 33) = %d, want 512", got)
	}
	if got := ane.SurfaceSpan(3, 4, 33); got != 1536 {
		t.Fatalf("SurfaceSpan(3, 4, 33) = %d, want 1536", got)
	}
	if ane.SurfaceRowStride(0) != 0 || ane.SurfaceRowStride(-5) != 0 || ane.SurfaceRowStride(math.MinInt) != 0 ||
		ane.SurfacePlaneStride(0, 4) != 0 || ane.SurfacePlaneStride(4, -1) != 0 ||
		ane.SurfaceSpan(0, 2, 4) != 0 || ane.SurfaceSpan(2, -1, 4) != 0 || ane.SurfaceSpan(2, 4, 0) != 0 {
		t.Fatal("non-positive surface dimensions must return 0")
	}

	// Exact int overflow boundaries for SurfaceRowStride.
	maxValidW := (math.MaxInt - (ane.RowAlignBytes - 1)) / 2
	wantMaxRow := math.MaxInt - (ane.RowAlignBytes - 1)
	if got := ane.SurfaceRowStride(maxValidW); got != wantMaxRow {
		t.Fatalf("SurfaceRowStride(maxValidW=%d) = %d, want %d", maxValidW, got, wantMaxRow)
	}
	for _, w := range []int{maxValidW + 1, math.MaxInt / 2, math.MaxInt} {
		if got := ane.SurfaceRowStride(w); got != 0 {
			t.Fatalf("SurfaceRowStride(%d) = %d, want 0 (overflow)", w, got)
		}
	}

	// Exact int overflow boundaries for SurfacePlaneStride.
	rs1 := ane.SurfaceRowStride(1)
	maxValidH := math.MaxInt / rs1
	if got := ane.SurfacePlaneStride(maxValidH, 1); got != maxValidH*rs1 {
		t.Fatalf("SurfacePlaneStride(maxValidH, 1) = %d, want %d", got, maxValidH*rs1)
	}
	if got := ane.SurfacePlaneStride(maxValidH+1, 1); got != 0 {
		t.Fatalf("SurfacePlaneStride(maxValidH+1, 1) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfacePlaneStride(1, maxValidW); got != wantMaxRow {
		t.Fatalf("SurfacePlaneStride(1, maxValidW) = %d, want %d", got, wantMaxRow)
	}
	if got := ane.SurfacePlaneStride(2, maxValidW); got != 0 {
		t.Fatalf("SurfacePlaneStride(2, maxValidW) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfacePlaneStride(1, maxValidW+1); got != 0 {
		t.Fatalf("SurfacePlaneStride(1, maxValidW+1) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfacePlaneStride(math.MaxInt, 1); got != 0 {
		t.Fatalf("SurfacePlaneStride(math.MaxInt, 1) = %d, want 0 (overflow)", got)
	}

	// Exact int overflow boundaries for SurfaceSpan.
	ps := ane.SurfacePlaneStride(4, 33) // 512
	maxValidC := math.MaxInt / ps
	if got := ane.SurfaceSpan(maxValidC, 4, 33); got != maxValidC*ps {
		t.Fatalf("SurfaceSpan(maxValidC, 4, 33) = %d, want %d", got, maxValidC*ps)
	}
	if got := ane.SurfaceSpan(maxValidC+1, 4, 33); got != 0 {
		t.Fatalf("SurfaceSpan(maxValidC+1, 4, 33) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfaceSpan(1, maxValidH, 1); got != maxValidH*rs1 {
		t.Fatalf("SurfaceSpan(1, maxValidH, 1) = %d, want %d", got, maxValidH*rs1)
	}
	if got := ane.SurfaceSpan(2, maxValidH, 1); got != 0 {
		t.Fatalf("SurfaceSpan(2, maxValidH, 1) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfaceSpan(1, 1, maxValidW+1); got != 0 {
		t.Fatalf("SurfaceSpan(1, 1, maxValidW+1) = %d, want 0 (overflow)", got)
	}
	if got := ane.SurfaceSpan(math.MaxInt, 1, 1); got != 0 {
		t.Fatalf("SurfaceSpan(math.MaxInt, 1, 1) = %d, want 0 (overflow)", got)
	}
}

func TestPreparedChainCopyAndInPlaceLifecycle(t *testing.T) {
	surfBytes := ane.SurfaceSpan(2, 1, 4) // 2 channels * 64B = 128B
	chainPath := writeSingleStageChainFixture(t, ane.ChipH17, surfBytes, surfBytes, true)

	manifest, err := ane.LoadChainManifest(chainPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	for _, inPlace := range []bool{false, true} {
		modeName := "copy"
		if inPlace {
			modeName = "in-place"
		}
		t.Run(modeName, func(t *testing.T) {
			mt := ane.NewMockTransport(defaultH17Devices(), doubleFP16Compute)
			pc, err := ane.PrepareChain(mt, manifest, ane.ChainPrepareOptions{InPlace: inPlace})
			if err != nil {
				t.Fatalf("PrepareChain(%s): %v", modeName, err)
			}

			if pc.InPlace() != inPlace {
				t.Fatalf("InPlace() = %v, want %v", pc.InPlace(), inPlace)
			}
			if pc.InputCount() != 1 || pc.OutputCount() != 1 || pc.StageCount() != 1 {
				t.Fatalf("counts = (%d,%d,%d), want (1,1,1)", pc.InputCount(), pc.OutputCount(), pc.StageCount())
			}
			if sz, ok := pc.InputSize(0); !ok || sz != surfBytes {
				t.Fatalf("InputSize(0) = (%d, %v), want (%d, true)", sz, ok, surfBytes)
			}
			if sz, ok := pc.OutputSize(0); !ok || sz != surfBytes {
				t.Fatalf("OutputSize(0) = (%d, %v), want (%d, true)", sz, ok, surfBytes)
			}
			if !pc.RequiresNeNormInputs() {
				t.Fatal("expected RequiresNeNormInputs() == true")
			}
			if pc.Device().ChipFamily != ane.ChipH17 {
				t.Fatalf("Device().ChipFamily = %d, want H17", pc.Device().ChipFamily)
			}

			// Prepare input surface with known FP16 values.
			inBuf := make([]byte, surfBytes)
			binary.LittleEndian.PutUint16(inBuf[0:], fp16.FromFloat32(1.5))
			binary.LittleEndian.PutUint16(inBuf[ane.RowAlignBytes:], fp16.FromFloat32(-3.25))

			// Reject -0.0 input under requires_ne_norm_inputs=true.
			badNegZero := make([]byte, surfBytes)
			binary.LittleEndian.PutUint16(badNegZero[0:], fp16.NegZero)
			if _, _, err := pc.Step([][]byte{badNegZero}); err == nil {
				t.Fatal("expected Step to reject FP16 -0.0 when requires_ne_norm_inputs=true")
			}
			// Canonicalizing -0.0 -> +0.0 makes it pass.
			fp16.CanonicalizeZeroBytes(badNegZero)
			if _, _, err := pc.Step([][]byte{badNegZero}); err != nil {
				t.Fatalf("Step after CanonicalizeZeroBytes failed: %v", err)
			}

			if !inPlace {
				if _, ok := pc.InputSlice(0); ok {
					t.Fatal("copy mode must not expose InputSlice")
				}
				if _, ok := pc.OutputSlice(0); ok {
					t.Fatal("copy mode must not expose OutputSlice")
				}
				outs, timings, err := pc.Step([][]byte{inBuf})
				if err != nil {
					t.Fatalf("Step(copy): %v", err)
				}
				if len(outs) != 1 || len(timings) != 1 {
					t.Fatalf("unexpected Step return lengths: outs=%d timings=%d", len(outs), len(timings))
				}
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outs[0][0:])); got != 3.0 {
					t.Fatalf("out[0] = %v, want 3.0", got)
				}
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outs[0][ane.RowAlignBytes:])); got != -6.5 {
					t.Fatalf("out[1] = %v, want -6.5", got)
				}
				if len(mt.ObservedOutputPoisonOK) == 0 || !mt.ObservedOutputPoisonOK[len(mt.ObservedOutputPoisonOK)-1] {
					t.Fatalf("expected copy mode output poison check to pass: %v", mt.ObservedOutputPoisonOK)
				}
			} else {
				inSlice, ok := pc.InputSlice(0)
				if !ok || len(inSlice) != surfBytes || cap(inSlice) != surfBytes {
					t.Fatalf("InputSlice(0) = (len=%d cap=%d ok=%v), want (%d,%d,true)", len(inSlice), cap(inSlice), ok, surfBytes, surfBytes)
				}
				outSlice, ok := pc.OutputSlice(0)
				if !ok || len(outSlice) != surfBytes || cap(outSlice) != surfBytes {
					t.Fatalf("OutputSlice(0) = (len=%d cap=%d ok=%v), want (%d,%d,true)", len(outSlice), cap(outSlice), ok, surfBytes, surfBytes)
				}

				// Zero-copy write directly into InputSlice + StepInto.
				copy(inSlice, inBuf)
				dstOut := make([]byte, surfBytes)
				if _, err := pc.StepInto([][]byte{inSlice}, [][]byte{dstOut}); err != nil {
					t.Fatalf("StepInto(in-place): %v", err)
				}
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(dstOut[0:])); got != 3.0 {
					t.Fatalf("StepInto out[0] = %v, want 3.0", got)
				}
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outSlice[ane.RowAlignBytes:])); got != -6.5 {
					t.Fatalf("OutputSlice[1] = %v, want -6.5", got)
				}

				// Direct in-place execution via ExecDirect.
				binary.LittleEndian.PutUint16(inSlice[0:], fp16.FromFloat32(4.0))
				if err := pc.ExecDirect(); err != nil {
					t.Fatalf("ExecDirect: %v", err)
				}
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outSlice[0:])); got != 8.0 {
					t.Fatalf("ExecDirect OutputSlice[0] = %v, want 8.0", got)
				}
			}

			// Close is idempotent and invalidates subsequent operations.
			if err := pc.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			if err := pc.Close(); err != nil {
				t.Fatalf("second Close: %v", err)
			}
			if _, ok := pc.InputSlice(0); ok {
				t.Fatal("InputSlice should return false after Close")
			}
			if _, ok := pc.OutputSlice(0); ok {
				t.Fatal("OutputSlice should return false after Close")
			}
			if _, _, err := pc.Step([][]byte{inBuf}); err == nil {
				t.Fatal("Step after Close must return error")
			}
		})
	}
}

func TestPrepareChainErrNoMatchingDevice(t *testing.T) {
	surfBytes := ane.SurfaceSpan(1, 1, 4)
	chainPath := writeSingleStageChainFixture(t, ane.ChipH17, surfBytes, surfBytes, false)
	manifest, err := ane.LoadChainManifest(chainPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	// Only H16 present, chain targets H17 -> ErrNoMatchingDevice.
	mt := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH16},
	}, nil)
	if _, err := ane.PrepareChain(mt, manifest, ane.ChainPrepareOptions{}); !errors.Is(err, ane.ErrNoMatchingDevice) {
		t.Fatalf("PrepareChain err = %v, want ErrNoMatchingDevice", err)
	}
}

func TestExecuteChainEndToEnd(t *testing.T) {
	surfBytes := ane.SurfaceSpan(1, 1, 8)
	chainPath := writeSingleStageChainFixture(t, ane.ChipH17, surfBytes, surfBytes, false)
	manifest, err := ane.LoadChainManifest(chainPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	inA := make([]byte, surfBytes)
	inB := make([]byte, surfBytes)
	binary.LittleEndian.PutUint16(inA[0:], fp16.FromFloat32(2.5))
	binary.LittleEndian.PutUint16(inB[0:], fp16.FromFloat32(-1.5))

	mt := ane.NewMockTransport(defaultH17Devices(), doubleFP16Compute)
	outs, rep, err := ane.ExecuteChain(mt, manifest, [][]byte{inA}, ane.ChainExecOptions{
		Runs:      4,
		Warmup:    1,
		InPlace:   true,
		AltInputs: [][]byte{inB},
	})
	if err != nil {
		t.Fatalf("ExecuteChain: %v", err)
	}
	if !rep.Repeatable || rep.Runs != 4 || rep.Warmup != 1 || rep.StageCount != 1 {
		t.Fatalf("unexpected ChainReport: %+v", rep)
	}
	if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outs[0][0:])); got != 5.0 {
		t.Fatalf("ExecuteChain out = %v, want 5.0", got)
	}
}

func TestExternalSurfacesAndFencedExecSync(t *testing.T) {
	surfBytes := ane.SurfaceSpan(2, 1, 4)
	chainA := writeSingleStageChainFixture(t, ane.ChipH17, surfBytes, surfBytes, false)
	chainB := writeSingleStageChainFixture(t, ane.ChipH17, surfBytes, surfBytes, false)

	cmA, err := ane.LoadChainManifest(chainA)
	if err != nil {
		t.Fatalf("LoadChainManifest A: %v", err)
	}
	cmB, err := ane.LoadChainManifest(chainB)
	if err != nil {
		t.Fatalf("LoadChainManifest B: %v", err)
	}

	base := ane.NewMockTransport(defaultH17Devices(), doubleFP16Compute)
	extTr := ane.NewExternalMockTransport(base, ane.CapH16ExternalSurfaces)

	// Non-external transport reports unsupported cleanly.
	if sup, _, err := ane.ProbeExternalSurfaces(base, "", ane.ChipH17); err != nil || sup {
		t.Fatalf("ProbeExternalSurfaces(plain MockTransport) = (%v, %v), want (false, nil)", sup, err)
	}
	noCapTr := ane.NewExternalMockTransport(ane.NewMockTransport(defaultH17Devices(), nil), 0)
	if sup, _, err := ane.ProbeExternalSurfaces(noCapTr, "", ane.ChipH17); err != nil || sup {
		t.Fatalf("ProbeExternalSurfaces(capFlags=0) = (%v, %v), want (false, nil)", sup, err)
	}

	supported, devPath, err := ane.ProbeExternalSurfaces(extTr, "", ane.ChipH17)
	if err != nil || !supported || devPath != "/dev/accel/accel0" {
		t.Fatalf("ProbeExternalSurfaces = (%v, %q, %v), want (true, /dev/accel/accel0, nil)", supported, devPath, err)
	}

	// Shared external ping-pong surface between chainA output and chainB input.
	midSurf, err := ane.AllocateExternalSurface(extTr, devPath, ane.ChipH17, surfBytes, true, false)
	if err != nil {
		t.Fatalf("AllocateExternalSurface(mid): %v", err)
	}

	outSurf, err := ane.AllocateExternalSurface(extTr, devPath, ane.ChipH17, surfBytes, true, true)
	if err != nil {
		_ = midSurf.Close()
		t.Fatalf("AllocateExternalSurface(out): %v", err)
	}

	midFD := midSurf.FD
	outFD := outSurf.FD
	pcA, err := ane.PrepareChainExternal(extTr, cmA, ane.ChainPrepareOptions{Device: devPath, InPlace: true}, &ane.ExternalSurfaceBindings{
		Stage0Output: &midFD,
	})
	if err != nil {
		_ = outSurf.Close()
		_ = midSurf.Close()
		t.Fatalf("PrepareChainExternal A: %v", err)
	}

	pcB, err := ane.PrepareChainExternal(extTr, cmB, ane.ChainPrepareOptions{Device: devPath, InPlace: true}, &ane.ExternalSurfaceBindings{
		Stage0Inputs: map[int]int32{0: midFD},
		Stage0Output: &outFD,
	})
	if err != nil {
		_ = pcA.Close()
		_ = outSurf.Close()
		_ = midSurf.Close()
		t.Fatalf("PrepareChainExternal B: %v", err)
	}

	inA, ok := pcA.InputSlice(0)
	if !ok {
		t.Fatal("pcA.InputSlice(0) unavailable")
	}
	clear(inA)
	binary.LittleEndian.PutUint16(inA[0:], fp16.FromFloat32(3.0))

	fenceFD, err := pcA.ExecSync(-1, true)
	if err != nil || fenceFD < 0 {
		t.Fatalf("pcA.ExecSync = (%d, %v)", fenceFD, err)
	}
	doneFD, err := pcB.ExecSync(fenceFD, false)
	_ = extTr.Close(int(fenceFD))
	if err != nil || doneFD != -1 {
		t.Fatalf("pcB.ExecSync = (%d, %v), want (-1, nil)", doneFD, err)
	}

	// 3.0 -> chainA (*2) -> 6.0 -> chainB (*2) -> 12.0.
	if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outSurf.Bytes()[0:])); got != 12.0 {
		t.Fatalf("chained external ExecSync output = %v, want 12.0", got)
	}

	// Strict LIFO teardown: chains before external dma-buf surfaces.
	if err := pcB.Close(); err != nil {
		t.Fatalf("pcB.Close: %v", err)
	}
	if err := pcA.Close(); err != nil {
		t.Fatalf("pcA.Close: %v", err)
	}
	if err := outSurf.Close(); err != nil {
		t.Fatalf("outSurf.Close: %v", err)
	}
	if err := midSurf.Close(); err != nil {
		t.Fatalf("midSurf.Close: %v", err)
	}
	if extTr.ExecSyncCalls != 2 || extTr.OpenFencesCount() != 0 || extTr.OpenExtSurfacesCount() != 0 {
		t.Fatalf("ExecSyncCalls=%d OpenFences=%d OpenExtSurfaces=%d, want (2, 0, 0)",
			extTr.ExecSyncCalls, extTr.OpenFencesCount(), extTr.OpenExtSurfacesCount())
	}
}

func TestSpatialTileEndToEnd(t *testing.T) {
	dir := t.TempDir()
	tileBytes := ane.SurfaceSpan(1, 2, 4)
	hwx := buildSyntheticHWX(ane.ChipH17, []synthSurface{
		{dir: 1, size: uint64(tileBytes)},
		{dir: 2, size: uint64(tileBytes)},
	}, "tile")
	if err := os.WriteFile(filepath.Join(dir, "tile.hwx"), hwx, 0o644); err != nil {
		t.Fatalf("write tile hwx: %v", err)
	}

	rawManifest := `{
		"version": 2,
		"kind": "spatial_tile",
		"verification": "semantic",
		"input": {"name": "x", "c": 1, "h": 4, "w": 4},
		"output": {"name": "y", "c": 1, "h": 4, "w": 4},
		"border_mode": "zero",
		"programs": [
			{"name": "p0", "hwx": "tile.hwx", "in_h": 2, "in_w": 4, "out_h": 2, "out_w": 4}
		],
		"tiles": [
			{"name": "top", "program": "p0", "in_y0": 0, "in_x0": 0, "crop_y": 0, "crop_x": 0, "out_y0": 0, "out_x0": 0, "out_h": 2, "out_w": 4},
			{"name": "bot", "program": "p0", "in_y0": 2, "in_x0": 0, "crop_y": 0, "crop_x": 0, "out_y0": 2, "out_x0": 0, "out_h": 2, "out_w": 4}
		]
	}`
	tm, err := ane.ParseTileManifest([]byte(rawManifest), dir)
	if err != nil {
		t.Fatalf("ParseTileManifest: %v", err)
	}

	fullBytes := ane.SurfaceSpan(1, 4, 4)
	fullIn := make([]byte, fullBytes)
	rs := ane.SurfaceRowStride(4)
	for y := 0; y < 4; y++ {
		for x := 0; x < 4; x++ {
			binary.LittleEndian.PutUint16(fullIn[y*rs+2*x:], fp16.FromFloat32(float32(y*4+x+1)))
		}
	}

	mt := ane.NewMockTransport(defaultH17Devices(), doubleFP16Compute)
	out, rep, err := ane.ExecuteTiled(mt, tm, fullIn, ane.TiledExecOptions{
		Runs:     2,
		InPlace:  true,
		Pipeline: true,
	})
	if err != nil {
		t.Fatalf("ExecuteTiled: %v", err)
	}
	if !rep.Repeatable || !rep.Pipeline || rep.TileCount != 2 {
		t.Fatalf("unexpected TiledReport: %+v", rep)
	}
	for y := 0; y < 4; y++ {
		for x := 0; x < 4; x++ {
			got := fp16.ToFloat32(binary.LittleEndian.Uint16(out[y*rs+2*x:]))
			want := float32(2 * (y*4 + x + 1))
			if got != want {
				t.Fatalf("out[%d,%d] = %v, want %v", y, x, got, want)
			}
		}
	}
}

func TestPublicMultiStageZeroCopyAndExtendedProbeCaps(t *testing.T) {
	// 1. ProbeDevices exposes extended 48-byte caps when ExternalSurfaceTransport is supported.
	extTr := ane.NewExternalMockTransport(
		ane.NewMockTransport(defaultH17Devices(), doubleFP16Compute),
		ane.CapH16NoReplaySnapshot|ane.CapH16ExternalSurfaces,
	)
	devs, err := ane.ProbeDevices(extTr, "")
	if err != nil || len(devs) != 1 {
		t.Fatalf("ProbeDevices: devs=%+v err=%v", devs, err)
	}
	if devs[0].CapFlags != (ane.CapH16NoReplaySnapshot|ane.CapH16ExternalSurfaces) ||
		!devs[0].HasNoReplaySnapshot || !devs[0].HasExternalSurfaces ||
		devs[0].H16MaxSurfaces != ane.MaxSurfacesAll {
		t.Fatalf("unexpected extended DeviceCaps: %+v", devs[0])
	}

	// 2. Multi-stage PreparedChain.ZeroCopyInterStage() & ChainReport.ExternalSurfaces via pkg/ane.
	dir := t.TempDir()
	const surfBytes = 128
	for i := 0; i < 3; i++ {
		hwx := buildSyntheticHWX(ane.ChipH17, []synthSurface{
			{dir: 1, size: surfBytes},
			{dir: 2, size: surfBytes},
		}, fmt.Sprintf("s%d", i))
		if err := os.WriteFile(filepath.Join(dir, fmt.Sprintf("s%d.hwx", i)), hwx, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	manifest := &ane.ChainManifest{
		Version:      ane.ChainManifestVersionV2,
		Kind:         ane.ChainKindDAG,
		Verification: ane.ChainVerificationSemantic,
		Inputs:       []ane.ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages: []ane.ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ane.ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ane.ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ane.ChainStageInputSource{{From: "stage", Stage: "s1", Output: 0}}},
		},
		Outputs: []ane.ChainOutputSpec{{Name: "y", Stage: "s2", Output: 0}},
		BaseDir: dir,
	}

	inBuf := make([]byte, surfBytes)
	for i := 0; i < surfBytes; i += 2 {
		binary.LittleEndian.PutUint16(inBuf[i:], fp16.FromFloat32(1.0))
	}

	pc, err := ane.PrepareChain(extTr, manifest, ane.ChainPrepareOptions{InPlace: true})
	if err != nil {
		t.Fatalf("PrepareChain: %v", err)
	}
	if !pc.ZeroCopyInterStage() {
		_ = pc.Close()
		t.Fatalf("expected pc.ZeroCopyInterStage() == true")
	}
	outs, _, err := pc.Step([][]byte{inBuf})
	if err != nil {
		_ = pc.Close()
		t.Fatalf("pc.Step: %v", err)
	}
	if got := fp16.ToFloat32(binary.LittleEndian.Uint16(outs[0][0:])); got != 8.0 {
		_ = pc.Close()
		t.Fatalf("3-stage doubleFP16 output[0] = %v, want 8.0", got)
	}
	if err := pc.Close(); err != nil {
		t.Fatal(err)
	}

	execOuts, rep, err := ane.ExecuteChain(extTr, manifest, [][]byte{inBuf}, ane.ChainExecOptions{
		Runs:    2,
		InPlace: true,
	})
	if err != nil {
		t.Fatalf("ExecuteChain: %v", err)
	}
	if !rep.ExternalSurfaces || !bytes.Equal(execOuts[0], outs[0]) {
		t.Fatalf("ExecuteChain report ExternalSurfaces=%v mismatch", rep.ExternalSurfaces)
	}
	if extTr.OpenFencesCount() != 0 || extTr.OpenExtSurfacesCount() != 0 {
		t.Fatalf("leaked resources: fences=%d extSurfs=%d", extTr.OpenFencesCount(), extTr.OpenExtSurfacesCount())
	}
}
