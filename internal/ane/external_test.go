package ane

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
	"unsafe"
)

func TestExternalSurfaceUapiLayoutAndIoctls(t *testing.T) {
	if got := unsafe.Sizeof(GetCapsExtArgs{}); got != 48 {
		t.Fatalf("sizeof(GetCapsExtArgs) = %d, want 48", got)
	}
	if got := unsafe.Sizeof(H16LoadExtArgs{}); got != 248 {
		t.Fatalf("sizeof(H16LoadExtArgs) = %d, want 248", got)
	}
	if got := unsafe.Sizeof(H16ExecSyncArgs{}); got != 32 {
		t.Fatalf("sizeof(H16ExecSyncArgs) = %d, want 32", got)
	}
	if got := unsafe.Sizeof(H16SurfaceCreateArgs{}); got != 16 {
		t.Fatalf("sizeof(H16SurfaceCreateArgs) = %d, want 16", got)
	}

	wantGetCapsExt := uintptr((3 << 30) | (48 << 16) | (0x64 << 8) | (0x40 + 0x00))
	wantLoadExt := uintptr((3 << 30) | (248 << 16) | (0x64 << 8) | (0x40 + 0x07))
	wantExecSync := uintptr((3 << 30) | (32 << 16) | (0x64 << 8) | (0x40 + 0x0a))
	wantSurfCreate := uintptr((3 << 30) | (16 << 16) | (0x64 << 8) | (0x40 + 0x0c))

	if IoctlGetCapsExt != wantGetCapsExt {
		t.Fatalf("IoctlGetCapsExt = 0x%x, want 0x%x", IoctlGetCapsExt, wantGetCapsExt)
	}
	if IoctlH16LoadExt != wantLoadExt {
		t.Fatalf("IoctlH16LoadExt = 0x%x, want 0x%x", IoctlH16LoadExt, wantLoadExt)
	}
	if IoctlH16ExecSync != wantExecSync {
		t.Fatalf("IoctlH16ExecSync = 0x%x, want 0x%x", IoctlH16ExecSync, wantExecSync)
	}
	if IoctlH16SurfaceCreate != wantSurfCreate {
		t.Fatalf("IoctlH16SurfaceCreate = 0x%x, want 0x%x", IoctlH16SurfaceCreate, wantSurfCreate)
	}
}

func TestExternalSurfacePingPongAndExecSync(t *testing.T) {
	dir := t.TempDir()
	const surfBytes = 128

	// Stage A increments every byte by 1; Stage B increments every byte by 2.
	callIdx := 0
	baseTr := NewMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion: ABIV3,
			ChipFamily: ChipH17,
		},
	}, func(inputs [][]byte, _ int) []byte {
		callIdx++
		out := make([]byte, surfBytes)
		delta := byte(1)
		if callIdx%2 == 0 {
			delta = 2
		}
		for i := 0; i < surfBytes; i++ {
			out[i] = inputs[0][i] + delta
		}
		return out
	})
	tr := NewExternalMockTransport(baseTr, CapH16ExternalSurfaces)

	ok, devPath, err := ProbeExternalSurfaces(tr, "", ChipH17)
	if err != nil || !ok || devPath != "/dev/accel/accel0" {
		t.Fatalf("ProbeExternalSurfaces = (%v, %q, %v), want (true, /dev/accel/accel0, nil)", ok, devPath, err)
	}

	writeChain := func(sub string) *ChainManifest {
		cdir := filepath.Join(dir, sub)
		if err := os.MkdirAll(cdir, 0o755); err != nil {
			t.Fatal(err)
		}
		hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{
			{dir: 1, size: surfBytes},
			{dir: 2, size: surfBytes},
		})
		if err := os.WriteFile(filepath.Join(cdir, "program.hwx"), hwx, 0o644); err != nil {
			t.Fatal(err)
		}
		cm := ChainManifest{
			Version:      ChainManifestVersionV2,
			Kind:         ChainKindDAG,
			Verification: ChainVerificationSemantic,
			Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
			Stages: []ChainStageSpec{{
				Name:   "stage_0",
				HWX:    "program.hwx",
				Inputs: []ChainStageInputSource{{From: "input", Index: 0}},
			}},
			Outputs: []ChainOutputSpec{{Name: "y", Stage: "stage_0", Output: 0}},
		}
		raw, _ := json.Marshal(cm)
		if err := os.WriteFile(filepath.Join(cdir, "chain.json"), raw, 0o644); err != nil {
			t.Fatal(err)
		}
		loaded, err := LoadChainManifest(filepath.Join(cdir, "chain.json"))
		if err != nil {
			t.Fatal(err)
		}
		return loaded
	}

	cmA := writeChain("stage_a")
	cmB := writeChain("stage_b")

	midSurf, err := AllocateExternalSurface(tr, devPath, ChipH17, surfBytes, true, false)
	if err != nil {
		t.Fatalf("AllocateExternalSurface(mid): %v", err)
	}
	outSurf, err := AllocateExternalSurface(tr, devPath, ChipH17, surfBytes, true, true)
	if err != nil {
		_ = midSurf.Close()
		t.Fatalf("AllocateExternalSurface(out): %v", err)
	}

	midFD := midSurf.FD
	outFD := outSurf.FD
	pcA, err := PrepareChainExternal(tr, cmA, ChainPrepareOptions{
		Device:  devPath,
		InPlace: true,
	}, &ExternalSurfaceBindings{Stage0Output: &midFD})
	if err != nil {
		t.Fatalf("PrepareChainExternal(A): %v", err)
	}
	pcB, err := PrepareChainExternal(tr, cmB, ChainPrepareOptions{
		Device:  devPath,
		InPlace: true,
	}, &ExternalSurfaceBindings{
		Stage0Inputs: map[int]int32{0: midFD},
		Stage0Output: &outFD,
	})
	if err != nil {
		_ = pcA.Close()
		t.Fatalf("PrepareChain(B): %v", err)
	}

	inA, ok := pcA.InputSlice(0)
	if !ok || len(inA) != surfBytes {
		t.Fatalf("pcA.InputSlice(0) unavailable")
	}
	for i := range inA {
		inA[i] = byte(i)
	}

	f0, err := pcA.ExecSync(-1, true)
	if err != nil || f0 < 0 {
		t.Fatalf("pcA.ExecSync: f0=%d err=%v", f0, err)
	}
	f1, err := pcB.ExecSync(f0, false)
	_ = tr.Close(int(f0))
	if err != nil || f1 != -1 {
		t.Fatalf("pcB.ExecSync: f1=%d err=%v", f1, err)
	}

	want := make([]byte, surfBytes)
	for i := range want {
		want[i] = byte(i) + 3
	}
	if !bytes.Equal(outSurf.Bytes(), want) {
		t.Fatalf("outSurf mismatch: got[0..4]=%v want[0..4]=%v", outSurf.Bytes()[:4], want[:4])
	}

	if err := pcB.Close(); err != nil {
		t.Fatal(err)
	}
	if err := pcA.Close(); err != nil {
		t.Fatal(err)
	}
	if err := outSurf.Close(); err != nil {
		t.Fatal(err)
	}
	if err := midSurf.Close(); err != nil {
		t.Fatal(err)
	}
	if tr.OpenFencesCount() != 0 {
		t.Fatalf("leaked fences: %d", tr.OpenFencesCount())
	}
	if tr.OpenExtSurfacesCount() != 0 {
		t.Fatalf("leaked external surfaces: %d", tr.OpenExtSurfacesCount())
	}
	if tr.LoadExternalCalls != 2 || tr.ExecSyncCalls != 2 {
		t.Fatalf("unexpected call counts: loadExt=%d execSync=%d", tr.LoadExternalCalls, tr.ExecSyncCalls)
	}
}
