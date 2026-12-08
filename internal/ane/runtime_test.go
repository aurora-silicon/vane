package ane

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func TestNormalizeRunCounts(t *testing.T) {
	valid := []struct {
		runs, warmup       int
		wantRuns, wantWarm int
		wantTotal          int
	}{
		{0, 0, 1, 0, 1},
		{0, 2, 1, 2, 3},
		{1, 0, 1, 0, 1},
		{5, 3, 5, 3, 8},
		{math.MaxInt, 0, math.MaxInt, 0, math.MaxInt},
		{1, math.MaxInt - 1, 1, math.MaxInt - 1, math.MaxInt},
		{0, math.MaxInt - 1, 1, math.MaxInt - 1, math.MaxInt},
	}
	for _, tc := range valid {
		r, w, tot, err := normalizeRunCounts(tc.runs, tc.warmup)
		if err != nil {
			t.Fatalf("normalizeRunCounts(%d, %d) unexpected error: %v", tc.runs, tc.warmup, err)
		}
		if r != tc.wantRuns || w != tc.wantWarm || tot != tc.wantTotal {
			t.Fatalf("normalizeRunCounts(%d, %d) = (%d, %d, %d), want (%d, %d, %d)",
				tc.runs, tc.warmup, r, w, tot, tc.wantRuns, tc.wantWarm, tc.wantTotal)
		}
	}

	invalid := []struct {
		name         string
		runs, warmup int
		wantSub      string
	}{
		{"runs_negative", -3, 0, "--runs must be >= 1"},
		{"runs_negative_minus_one", -1, 0, "--runs must be >= 1"},
		{"warmup_negative", 1, -1, "--warmup must be >= 0"},
		{"runs_zero_warmup_negative", 0, -1, "--warmup must be >= 0"},
		{"overflow_zero_plus_max", 0, math.MaxInt, "overflows int"},
		{"overflow_max_plus_1", math.MaxInt, 1, "overflows int"},
		{"overflow_1_plus_max", 1, math.MaxInt, "overflows int"},
		{"overflow_half_plus_half", math.MaxInt/2 + 2, math.MaxInt/2 + 2, "overflows int"},
	}
	for _, tc := range invalid {
		t.Run(tc.name, func(t *testing.T) {
			if _, _, _, err := normalizeRunCounts(tc.runs, tc.warmup); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("normalizeRunCounts(%d, %d) err=%v, want substring %q", tc.runs, tc.warmup, err, tc.wantSub)
			}
		})
	}
}

func TestStrictUnmarshalJSON(t *testing.T) {
	type sample struct {
		Name  string `json:"name"`
		Count int    `json:"count"`
	}

	var got sample
	if err := strictUnmarshalJSON([]byte(`{"name":"ok","count":7}   `+"\n\t"), &got, "parse sample"); err != nil {
		t.Fatalf("strictUnmarshalJSON valid failed: %v", err)
	}
	if got.Name != "ok" || got.Count != 7 {
		t.Fatalf("strictUnmarshalJSON decoded %+v, want {Name:ok Count:7}", got)
	}

	badCases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{"unknown_field", `{"name":"ok","extra":1}`, "parse sample"},
		{"trailing_object", `{"name":"ok"} {"name":"second"}`, "trailing data"},
		{"trailing_token", `{"name":"ok"} 123`, "trailing data"},
		{"trailing_garbage", `{"name":"ok"} garbage`, "trailing data"},
		{"malformed_json", `{"name":`, "parse sample"},
		{"empty_input", ``, "parse sample"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			var dst sample
			err := strictUnmarshalJSON([]byte(tc.raw), &dst, "parse sample")
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("strictUnmarshalJSON(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}
}

type recordingTransport struct {
	*MockTransport
	events   []string
	ptrLabel map[uintptr]string
}

func newRecordingTransport(spec MockDeviceSpec) *recordingTransport {
	return &recordingTransport{
		MockTransport: NewMockTransport(map[string]MockDeviceSpec{"/dev/accel/accel0": spec}, nil),
		ptrLabel:      map[uintptr]string{},
	}
}

func (r *recordingTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	mm, err := r.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err != nil {
		return nil, err
	}
	if len(mm) > 0 {
		ptr := uintptr(unsafe.Pointer(&mm[0]))
		r.ptrLabel[ptr] = labelForOffset(offset)
	}
	return mm, nil
}

func labelForOffset(offset int64) string {
	return string(rune('0' + int(offset>>32)))
}

func (r *recordingTransport) Munmap(b []byte) error {
	id := "?"
	if len(b) > 0 {
		if lbl, ok := r.ptrLabel[uintptr(unsafe.Pointer(&b[0]))]; ok {
			id = lbl
		}
	}
	r.events = append(r.events, "munmap:"+id)
	return r.MockTransport.Munmap(b)
}

func (r *recordingTransport) BoFree(fd int, handle uint32) error {
	r.events = append(r.events, "bofree:"+string(rune('0'+int(handle))))
	return r.MockTransport.BoFree(fd, handle)
}

func (r *recordingTransport) Close(fd int) error {
	r.events = append(r.events, "close:"+string(rune('0'+fd-100)))
	return r.MockTransport.Close(fd)
}

func TestBOPoolLIFOTeardownAndPartialFailure(t *testing.T) {
	t.Run("normal_lifo_munmap_before_bofree", func(t *testing.T) {
		tr := newRecordingTransport(MockDeviceSpec{ABIVersion: ABIV1, ChipFamily: ChipH13})
		fd, err := tr.Open("/dev/accel/accel0")
		if err != nil {
			t.Fatal(err)
		}
		defer tr.MockTransport.Close(fd)

		pool := newBOPool(tr, fd)
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo1"); err != nil {
			t.Fatal(err)
		}
		if _, _, idx2, err := pool.AllocAndMap(PageSize16K, "bo2"); err != nil {
			t.Fatal(err)
		} else if err := pool.Unmap(idx2, "bo2"); err != nil {
			t.Fatal(err)
		}
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo3"); err != nil {
			t.Fatal(err)
		}

		// Clear event from explicit Unmap(bo2) and verify pool.Close() order.
		if !reflect.DeepEqual(tr.events, []string{"munmap:2"}) {
			t.Fatalf("unexpected pre-close events: %v", tr.events)
		}
		tr.events = nil
		pool.Close()
		// Double Close must be a safe no-op.
		pool.Close()

		want := []string{"munmap:3", "munmap:1", "bofree:3", "bofree:2", "bofree:1"}
		if !reflect.DeepEqual(tr.events, want) {
			t.Fatalf("boPool.Close events = %v, want %v", tr.events, want)
		}
		if tr.ActiveBOCount() != 0 || tr.ActiveMappedBOCount() != 0 {
			t.Fatalf("leaked BOs=%d or maps=%d", tr.ActiveBOCount(), tr.ActiveMappedBOCount())
		}
	})

	t.Run("partial_boinit_failure", func(t *testing.T) {
		tr := newRecordingTransport(MockDeviceSpec{ABIVersion: ABIV2, ChipFamily: ChipH14})
		tr.BoInitFailAt = 3
		fd, err := tr.Open("/dev/accel/accel0")
		if err != nil {
			t.Fatal(err)
		}
		defer tr.MockTransport.Close(fd)

		pool := newBOPool(tr, fd)
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo1"); err != nil {
			t.Fatal(err)
		}
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo2"); err != nil {
			t.Fatal(err)
		}
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo3"); !errors.Is(err, syscall.ENOMEM) {
			t.Fatalf("expected ENOMEM on 3rd BoInit, got %v", err)
		}
		pool.Close()

		want := []string{"munmap:2", "munmap:1", "bofree:2", "bofree:1"}
		if !reflect.DeepEqual(tr.events, want) {
			t.Fatalf("partial BoInit failure events = %v, want %v", tr.events, want)
		}
		if tr.ActiveBOCount() != 0 || tr.ActiveMappedBOCount() != 0 {
			t.Fatalf("leaked BOs=%d or maps=%d", tr.ActiveBOCount(), tr.ActiveMappedBOCount())
		}
	})

	t.Run("partial_mmap_failure", func(t *testing.T) {
		tr := newRecordingTransport(MockDeviceSpec{ABIVersion: ABIV1, ChipFamily: ChipH13})
		tr.MmapFailAt = 2
		fd, err := tr.Open("/dev/accel/accel0")
		if err != nil {
			t.Fatal(err)
		}
		defer tr.MockTransport.Close(fd)

		pool := newBOPool(tr, fd)
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo1"); err != nil {
			t.Fatal(err)
		}
		if _, _, _, err := pool.AllocAndMap(PageSize16K, "bo2"); !errors.Is(err, syscall.ENOMEM) {
			t.Fatalf("expected ENOMEM on 2nd Mmap, got %v", err)
		}
		pool.Close()

		// bo2 was allocated (handle 2) but never mapped, so only bo1 is unmapped,
		// then both bo2 and bo1 are freed in LIFO order.
		want := []string{"munmap:1", "bofree:2", "bofree:1"}
		if !reflect.DeepEqual(tr.events, want) {
			t.Fatalf("partial Mmap failure events = %v, want %v", tr.events, want)
		}
		if tr.ActiveBOCount() != 0 || tr.ActiveMappedBOCount() != 0 {
			t.Fatalf("leaked BOs=%d or maps=%d", tr.ActiveBOCount(), tr.ActiveMappedBOCount())
		}
	})

	t.Run("overflow_size_rejected", func(t *testing.T) {
		tr := newRecordingTransport(MockDeviceSpec{ABIVersion: ABIV1, ChipFamily: ChipH13})
		fd, err := tr.Open("/dev/accel/accel0")
		if err != nil {
			t.Fatal(err)
		}
		defer tr.MockTransport.Close(fd)

		pool := newBOPool(tr, fd)
		defer pool.Close()
		if _, _, _, err := pool.AllocAndMap(^uint64(0), "huge"); err == nil || !strings.Contains(err.Error(), "overflows int") {
			t.Fatalf("expected overflow error, got %v", err)
		}
		if tr.TotalAllocatedBOs != 0 {
			t.Fatalf("expected 0 BO allocations on overflow, got %d", tr.TotalAllocatedBOs)
		}
	})
}

func TestSurfaceProgramPoolLIFOAndOverflow(t *testing.T) {
	tr := newRecordingTransport(MockDeviceSpec{ABIVersion: ABIV3, ChipFamily: ChipH17})
	fd0, err := tr.Open("/dev/accel/accel0")
	if err != nil {
		t.Fatal(err)
	}
	fd1, err := tr.Open("/dev/accel/accel0")
	if err != nil {
		t.Fatal(err)
	}
	loaded := LoadedProgram{
		SurfaceCount:      2,
		SurfaceSizes:      []uint64{64, 64},
		SurfaceDirections: []uint32{1, 2},
	}
	tr.openFDs[fd0].loaded = &loaded
	tr.openFDs[fd0].surfaces = [][]byte{make([]byte, PageSize16K), make([]byte, PageSize16K)}
	tr.openFDs[fd1].loaded = &loaded
	tr.openFDs[fd1].surfaces = [][]byte{make([]byte, PageSize16K), make([]byte, PageSize16K)}

	pool := newSurfaceProgramPool(tr)
	pool.TrackFD(fd0)
	pool.TrackFD(fd1)
	if _, err := pool.PrepareSurfaces(fd0, loaded, true, `stage "s0"`); err != nil {
		t.Fatal(err)
	}
	if _, err := pool.PrepareSurfaces(fd1, loaded, true, `stage "s1"`); err != nil {
		t.Fatal(err)
	}
	pool.Close()

	// All 4 Munmaps in reverse order before both Closes in reverse order.
	want := []string{"munmap:2", "munmap:1", "munmap:2", "munmap:1", "close:1", "close:0"}
	if !reflect.DeepEqual(tr.events, want) {
		t.Fatalf("surfaceProgramPool.Close events = %v, want %v", tr.events, want)
	}

	// Overflowing surface size in-place must be rejected cleanly.
	huge := LoadedProgram{
		SurfaceCount:      2,
		SurfaceSizes:      []uint64{^uint64(0), 64},
		SurfaceDirections: []uint32{1, 2},
	}
	if _, _, err := classifySurfaces(huge, ""); err == nil || !strings.Contains(err.Error(), "overflows int") {
		t.Fatalf("expected classifySurfaces overflow error, got %v", err)
	}
	if _, err := pool.PrepareSurfaces(fd0, huge, true, ""); err == nil || !strings.Contains(err.Error(), "overflows int") {
		t.Fatalf("expected PrepareSurfaces mmap overflow error, got %v", err)
	}

	// Malformed metadata passed directly to PrepareSurfaces must return a clear error instead of panicking.
	badMeta := []struct {
		name   string
		loaded LoadedProgram
	}{
		{"negative_surface_count", LoadedProgram{SurfaceCount: -1}},
		{"short_surface_sizes", LoadedProgram{SurfaceCount: 2, SurfaceSizes: []uint64{64}, SurfaceDirections: []uint32{1, 2}}},
		{"short_surface_directions", LoadedProgram{SurfaceCount: 2, SurfaceSizes: []uint64{64, 64}, SurfaceDirections: []uint32{1}}},
	}
	for _, tc := range badMeta {
		for _, inPlace := range []bool{false, true} {
			if _, err := pool.PrepareSurfaces(fd0, tc.loaded, inPlace, `stage "bad"`); err == nil || !strings.Contains(err.Error(), "invalid loaded surface metadata") {
				t.Fatalf("PrepareSurfaces(%s, inPlace=%v) err=%v, want invalid loaded surface metadata", tc.name, inPlace, err)
			}
		}
	}
}

func TestRepeatabilityTracker(t *testing.T) {
	t.Run("single_match_alt_and_isolation", func(t *testing.T) {
		rt := newSingleRepeatabilityTracker()
		buf := []byte{0x00, 0x3c, 0x00, 0x40} // fp16 1.0, 2.0
		alt := []byte{0x00, 0x42, 0x00, 0x44} // fp16 3.0, 4.0

		if err := rt.RecordOne(0, false, buf); err != nil {
			t.Fatalf("run 0 primary: %v", err)
		}
		// Mutating caller buffer after recording must NOT affect stored primary snapshot.
		origPrimary := append([]byte(nil), buf...)
		buf[0] = 0xaa
		if !bytes.Equal(rt.Primary(), origPrimary) {
			t.Fatalf("primary snapshot aliased caller buffer")
		}

		if err := rt.RecordOne(1, true, alt); err != nil {
			t.Fatalf("run 1 alt: %v", err)
		}
		if err := rt.RecordOne(2, false, origPrimary); err != nil {
			t.Fatalf("run 2 primary repeat: %v", err)
		}
		if err := rt.RecordOne(3, true, alt); err != nil {
			t.Fatalf("run 3 alt repeat: %v", err)
		}

		gotPrimSHA, gotAltSHA := rt.Digests(0)
		wantPrim := sha256.Sum256(origPrimary)
		wantAlt := sha256.Sum256(alt)
		if gotPrimSHA != hex.EncodeToString(wantPrim[:]) {
			t.Fatalf("primary sha = %s, want %x", gotPrimSHA, wantPrim)
		}
		if gotAltSHA != hex.EncodeToString(wantAlt[:]) {
			t.Fatalf("alt sha = %s, want %x", gotAltSHA, wantAlt)
		}
		if !bytes.Equal(rt.Alt(), alt) {
			t.Fatalf("Alt() mismatch")
		}

		// Reference comparison against identical fp16 bytes passes.
		zeroULP := 0
		comp, err := rt.CompareOne(origPrimary, 0, 0, &zeroULP)
		if err != nil || comp == nil || !comp.Passed {
			t.Fatalf("CompareOne failed: comp=%+v err=%v", comp, err)
		}

		// Mismatch on primary detected.
		badPrim := append([]byte(nil), origPrimary...)
		badPrim[1] ^= 0x01
		if err := rt.RecordOne(4, false, badPrim); err == nil || !strings.Contains(err.Error(), "non-deterministic output on run 5") {
			t.Fatalf("expected primary mismatch error, got %v", err)
		}

		// Mismatch on alt detected.
		badAlt := append([]byte(nil), alt...)
		badAlt[2] ^= 0x02
		if err := rt.RecordOne(5, true, badAlt); err == nil || !strings.Contains(err.Error(), "non-deterministic alt-input output on run 6") {
			t.Fatalf("expected alt mismatch error, got %v", err)
		}
	})

	t.Run("multi_output_match_and_mismatch", func(t *testing.T) {
		rt := newMultiRepeatabilityTracker([]string{"y0", "y1"})
		v0 := make([]byte, 4)
		v1 := make([]byte, 4)
		b0 := fp16.FromFloat64(1.5)
		b1 := fp16.FromFloat64(-2.25)
		v0[0], v0[1], v0[2], v0[3] = byte(b0), byte(b0>>8), byte(b0), byte(b0>>8)
		v1[0], v1[1], v1[2], v1[3] = byte(b1), byte(b1>>8), byte(b1), byte(b1>>8)

		if err := rt.RecordMany(0, false, [][]byte{v0, v1}); err != nil {
			t.Fatalf("RecordMany primary 0: %v", err)
		}
		if err := rt.RecordMany(1, true, [][]byte{v1, v0}); err != nil {
			t.Fatalf("RecordMany alt 1: %v", err)
		}
		if err := rt.RecordMany(2, false, [][]byte{v0, v1}); err != nil {
			t.Fatalf("RecordMany primary 2: %v", err)
		}

		bad1 := append([]byte(nil), v1...)
		bad1[0] ^= 0xff
		if err := rt.RecordMany(4, false, [][]byte{v0, bad1}); err == nil || !strings.Contains(err.Error(), "output[1] (y1) on run 5") {
			t.Fatalf("expected named multi-output primary mismatch, got %v", err)
		}
		if err := rt.RecordMany(5, true, [][]byte{bad1, v0}); err == nil || !strings.Contains(err.Error(), "alt-input output[0] (y0) on run 6") {
			t.Fatalf("expected named multi-output alt mismatch, got %v", err)
		}

		comp, err := rt.CompareAt(1, v1, 1e-3, 1e-3, nil)
		if err != nil || comp == nil || !comp.Passed {
			t.Fatalf("CompareAt(1) failed: comp=%+v err=%v", comp, err)
		}
		// Wrong expected length produces named error.
		if _, err := rt.CompareAt(1, []byte{1, 2}, 1e-3, 1e-3, nil); err == nil || !strings.Contains(err.Error(), "output[1] (y1)") {
			t.Fatalf("expected named CompareAt error, got %v", err)
		}
		// Out-of-bounds indices return a clear range error instead of panicking.
		for _, badIdx := range []int{-1, 2, 10} {
			if _, err := rt.CompareAt(badIdx, v0, 1e-3, 1e-3, nil); err == nil || !strings.Contains(err.Error(), "out of range [0, 2)") {
				t.Fatalf("CompareAt(%d) err=%v, want out of range [0, 2)", badIdx, err)
			}
		}
		emptyRT := newMultiRepeatabilityTracker([]string{"y0"})
		if _, err := emptyRT.CompareAt(0, v0, 1e-3, 1e-3, nil); err == nil || !strings.Contains(err.Error(), "out of range [0, 0)") {
			t.Fatalf("empty CompareAt(0) err=%v, want out of range [0, 0)", err)
		}
	})
}

func TestPoisonBytesAndLoadHWXAssetErrors(t *testing.T) {
	buf := make([]byte, 37)
	poisonBytes(buf)
	for i, b := range buf {
		if b != 0xff {
			t.Fatalf("poisonBytes[%d] = 0x%02x, want 0xff", i, b)
		}
	}

	dir := t.TempDir()
	if _, err := loadHWXAsset(dir, "missing.hwx", ""); err == nil || !strings.Contains(err.Error(), "read HWX") {
		t.Fatalf("expected missing HWX error, got %v", err)
	}
	badHWX := filepath.Join(dir, "bad.hwx")
	if err := os.WriteFile(badHWX, []byte{1, 2, 3}, 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := loadHWXAsset(dir, "bad.hwx", ""); err == nil || !strings.Contains(err.Error(), "truncated") {
		t.Fatalf("expected truncated HWX error, got %v", err)
	}
}
