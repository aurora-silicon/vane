package ane

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/ref"
)

// tiledMockTransport wraps *MockTransport to track per-program fd/mmap lifecycle,
// load counts, execution counts, input padding cleanliness, and fault injection.
type tiledMockTransport struct {
	*MockTransport
	progCompute         func(progIdx int, input []byte, progCall int) []byte
	fdToProg            map[int]int
	progCalls           map[int]int
	nextProgIdx         int
	openCount           int
	closeCount          int
	loadCount           int
	mmapCount           int
	munmapCount         int
	execCount           int
	maxConcurrentFDs    int
	activeMmaps         map[uintptr]int
	closedBeforeUnmap   int
	execProgOrder       []int
	openFailAt          int
	openFailErr         error
	loadFailAt          int
	mmapFailAt          int
	execFailAt          int
	failSecondDiscover  bool
	listDevicesCalls    int
	observedInputSlices [][]byte
}

func newTiledMockTransport(devices map[string]MockDeviceSpec, fn func(progIdx int, input []byte, progCall int) []byte) *tiledMockTransport {
	return &tiledMockTransport{
		MockTransport: NewMockTransport(devices, nil),
		progCompute:   fn,
		fdToProg:      map[int]int{},
		progCalls:     map[int]int{},
		activeMmaps:   map[uintptr]int{},
	}
}

func (tm *tiledMockTransport) Open(path string) (int, error) {
	tm.openCount++
	if tm.openFailAt > 0 && tm.openCount == tm.openFailAt {
		if tm.openFailErr != nil {
			return -1, tm.openFailErr
		}
		return -1, syscall.EMFILE
	}
	if tm.failSecondDiscover && tm.openCount >= 2 {
		return -1, syscall.ENOENT
	}
	fd, err := tm.MockTransport.Open(path)
	if err == nil && len(tm.MockTransport.openFDs) > tm.maxConcurrentFDs {
		tm.maxConcurrentFDs = len(tm.MockTransport.openFDs)
	}
	return fd, err
}

func (tm *tiledMockTransport) Close(fd int) error {
	for _, mappedFD := range tm.activeMmaps {
		if mappedFD == fd {
			tm.closedBeforeUnmap++
		}
	}
	tm.closeCount++
	return tm.MockTransport.Close(fd)
}

func (tm *tiledMockTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (H16LoadArgs, error) {
	tm.loadCount++
	if tm.loadFailAt > 0 && tm.loadCount == tm.loadFailAt {
		return H16LoadArgs{}, syscall.ENOMEM
	}
	args, err := tm.MockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		tm.fdToProg[fd] = tm.nextProgIdx
		tm.nextProgIdx++
	}
	return args, err
}

func (tm *tiledMockTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	tm.mmapCount++
	if tm.mmapFailAt > 0 && tm.mmapCount == tm.mmapFailAt {
		return nil, syscall.ENOMEM
	}
	b, err := tm.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil && len(b) > 0 {
		tm.activeMmaps[uintptr(unsafe.Pointer(&b[0]))] = fd
	}
	return b, err
}

func (tm *tiledMockTransport) Munmap(b []byte) error {
	tm.munmapCount++
	if len(b) > 0 {
		delete(tm.activeMmaps, uintptr(unsafe.Pointer(&b[0])))
	}
	return tm.MockTransport.Munmap(b)
}

func (tm *tiledMockTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	tm.execCount++
	if tm.execFailAt > 0 && tm.execCount == tm.execFailAt {
		return syscall.EIO
	}
	pIdx, ok := tm.fdToProg[fd]
	if !ok {
		return syscall.EINVAL
	}
	tm.progCalls[pIdx]++
	call := tm.progCalls[pIdx]
	tm.execProgOrder = append(tm.execProgOrder, pIdx)
	tm.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
		cp := make([]byte, len(inputs[0]))
		copy(cp, inputs[0])
		tm.observedInputSlices = append(tm.observedInputSlices, cp)
		if tm.progCompute != nil {
			return tm.progCompute(pIdx, inputs[0], call)
		}
		return make([]byte, len(inputs[0]))
	}
	return tm.MockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func packTestTensor(t *testing.T, c, h, w, rowStride int, valFn func(ci, hi, wi int) uint16) []byte {
	t.Helper()
	tens, err := ref.NewTensor(1, c, h, w)
	if err != nil {
		t.Fatal(err)
	}
	for ci := 0; ci < c; ci++ {
		for hi := 0; hi < h; hi++ {
			for wi := 0; wi < w; wi++ {
				tens.Data[tens.Index(0, ci, hi, wi)] = valFn(ci, hi, wi)
			}
		}
	}
	rs := rowStride
	if rs == 0 {
		rs = ref.AlignUp(w*2, TileRowAlign)
	}
	buf, err := ref.PackSurface(tens, 0, 0, rs, 0)
	if err != nil {
		t.Fatal(err)
	}
	return buf
}

func unpackTestTensor(t *testing.T, data []byte, c, h, w, rowStride int) ref.Tensor {
	t.Helper()
	rs := rowStride
	if rs == 0 {
		rs = ref.AlignUp(w*2, TileRowAlign)
	}
	tens, err := ref.UnpackSurface(data, 1, c, h, w, 0, 0, rs)
	if err != nil {
		t.Fatal(err)
	}
	return tens
}

func assertPaddingZeroed(t *testing.T, buf []byte, c, h, w, rowStride int) {
	t.Helper()
	rs := rowStride
	if rs == 0 {
		rs = ref.AlignUp(w*2, TileRowAlign)
	}
	active := w * 2
	plane := h * rs
	for ci := 0; ci < c; ci++ {
		for hi := 0; hi < h; hi++ {
			off := ci*plane + hi*rs
			for b := active; b < rs; b++ {
				if buf[off+b] != 0 {
					t.Fatalf("non-zero padding byte at c=%d h=%d byte=%d: 0x%02x", ci, hi, b, buf[off+b])
				}
			}
		}
	}
}

func TestTileManifestValidation(t *testing.T) {
	validBase := `{
		"version": 1,
		"input": {"name": "x", "c": 3, "h": 16, "w": 16},
		"output": {"name": "y", "c": 3, "h": 16, "w": 16},
		"border_mode": "edge",
		"programs": [{"name": "tile", "hwx": "tile.hwx", "in_h": 10, "in_w": 10, "out_h": 10, "out_w": 10}],
		"tiles": [
			{"name": "tl", "program": "tile", "in_y0": -1, "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 0, "out_h": 8, "out_w": 8},
			{"name": "tr", "program": "tile", "in_y0": -1, "in_x0": 7,  "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 8, "out_h": 8, "out_w": 8},
			{"name": "bl", "program": "tile", "in_y0": 7,  "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 8, "out_x0": 0, "out_h": 8, "out_w": 8},
			{"name": "br", "program": "tile", "in_y0": 7,  "in_x0": 7,  "crop_y": 1, "crop_x": 1, "out_y0": 8, "out_x0": 8, "out_h": 8, "out_w": 8}
		]
	}`
	if _, err := ParseTileManifest([]byte(validBase), "."); err != nil {
		t.Fatalf("expected valid manifest to parse, got %v", err)
	}

	errCases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{
			name:    "bad_version_0",
			raw:     `{"version":0,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "version",
		},
		{
			name:    "bad_version_2",
			raw:     `{"version":2,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "version",
		},
		{
			name:    "unknown_field",
			raw:     `{"version":1,"mystery":42,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "unknown field",
		},
		{
			name:    "trailing_json",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]} {}`,
			wantSub: "trailing",
		},
		{
			name:    "bad_input_dim",
			raw:     `{"version":1,"input":{"c":0,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "dimensions must be >= 1",
		},
		{
			name:    "bad_output_row_stride_unaligned",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4,"row_stride":48},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "64-byte aligned",
		},
		{
			name:    "bad_input_row_stride_too_small",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":40,"row_stride":64},"output":{"c":1,"h":4,"w":40},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":40,"out_h":4,"out_w":40}],"tiles":[{"program":"p","out_h":4,"out_w":40}]}`,
			wantSub: "row_stride 64 < w*2 (80)",
		},
		{
			name:    "bad_border_mode",
			raw:     `{"version":1,"border_mode":"reflect","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid border_mode",
		},
		{
			name:    "empty_programs",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "at least 1 program",
		},
		{
			name:    "empty_tiles",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[]}`,
			wantSub: "at least 1 tile",
		},
		{
			name:    "missing_program_name",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"","out_h":4,"out_w":4}]}`,
			wantSub: "missing program name",
		},
		{
			name:    "duplicate_program_name",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4},{"name":"p","hwx":"b.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "duplicate program name",
		},
		{
			name:    "missing_program_hwx",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "missing hwx path",
		},
		{
			name:    "unknown_program_ref",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"ghost","out_h":4,"out_w":4}]}`,
			wantSub: "unknown program",
		},
		{
			name:    "crop_oob_y",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","crop_y":1,"crop_x":0,"out_y0":0,"out_x0":0,"out_h":4,"out_w":4}]}`,
			wantSub: "exceeds program \"p\" out_h=4",
		},
		{
			name:    "crop_oob_x",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","crop_y":0,"crop_x":2,"out_y0":0,"out_x0":0,"out_h":4,"out_w":4}]}`,
			wantSub: "exceeds program \"p\" out_w=4",
		},
		{
			name:    "negative_crop",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","crop_y":-1,"crop_x":0,"out_y0":0,"out_x0":0,"out_h":4,"out_w":4}]}`,
			wantSub: "must be non-negative",
		},
		{
			name:    "out_oob",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_y0":1,"out_x0":0,"out_h":4,"out_w":4}]}`,
			wantSub: "exceeds output.h=4",
		},
		{
			name:    "output_gap",
			raw:     `{"version":1,"input":{"c":1,"h":8,"w":8},"output":{"c":1,"h":8,"w":8},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":8,"out_h":4,"out_w":8}],"tiles":[{"program":"p","out_y0":0,"out_x0":0,"out_h":4,"out_w":8},{"program":"p","out_y0":5,"out_x0":0,"out_h":3,"out_w":8}]}`,
			wantSub: "gap detected",
		},
		{
			name:    "output_overlap",
			raw:     `{"version":1,"input":{"c":1,"h":8,"w":8},"output":{"c":1,"h":8,"w":8},"programs":[{"name":"p","hwx":"a.hwx","in_h":5,"in_w":8,"out_h":5,"out_w":8}],"tiles":[{"program":"p","out_y0":0,"out_x0":0,"out_h":5,"out_w":8},{"program":"p","out_y0":3,"out_x0":0,"out_h":5,"out_w":8}]}`,
			wantSub: "overlap",
		},
	}

	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseTileManifest([]byte(tc.raw), "."); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ParseTileManifest(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}

	// Overflow checks via direct struct validation.
	overflowCases := []struct {
		name string
		m    *TileManifest
	}{
		{
			name: "w_times_2_overflow",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: 1, H: 1, W: math.MaxInt/2 + 1},
				Output:  TileTensorSpec{C: 1, H: 1, W: 1},
				Programs: []TileProgramSpec{
					{Name: "p", HWX: "a.hwx", InH: 1, InW: 1, OutH: 1, OutW: 1},
				},
				Tiles: []TileSpec{{Program: "p", OutH: 1, OutW: 1}},
			},
		},
		{
			name: "plane_stride_overflow",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: 1, H: math.MaxInt/64 + 1, W: 1},
				Output:  TileTensorSpec{C: 1, H: 1, W: 1},
				Programs: []TileProgramSpec{
					{Name: "p", HWX: "a.hwx", InH: 1, InW: 1, OutH: 1, OutW: 1},
				},
				Tiles: []TileSpec{{Program: "p", OutH: 1, OutW: 1}},
			},
		},
		{
			name: "surface_bytes_overflow",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: math.MaxInt/64 + 1, H: 1, W: 1},
				Output:  TileTensorSpec{C: 1, H: 1, W: 1},
				Programs: []TileProgramSpec{
					{Name: "p", HWX: "a.hwx", InH: 1, InW: 1, OutH: 1, OutW: 1},
				},
				Tiles: []TileSpec{{Program: "p", OutH: 1, OutW: 1}},
			},
		},
		{
			name: "in_y0_plus_in_h_overflow",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: 1, H: 4, W: 4},
				Output:  TileTensorSpec{C: 1, H: 4, W: 4},
				Programs: []TileProgramSpec{
					{Name: "p", HWX: "a.hwx", InH: 4, InW: 4, OutH: 4, OutW: 4},
				},
				Tiles: []TileSpec{{Program: "p", InY0: math.MaxInt - 2, OutH: 4, OutW: 4}},
			},
		},
		{
			name: "in_x0_plus_in_w_overflow",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: 1, H: 4, W: 4},
				Output:  TileTensorSpec{C: 1, H: 4, W: 4},
				Programs: []TileProgramSpec{
					{Name: "p", HWX: "a.hwx", InH: 4, InW: 4, OutH: 4, OutW: 4},
				},
				Tiles: []TileSpec{{Program: "p", InX0: math.MaxInt - 1, OutH: 4, OutW: 4}},
			},
		},
	}
	for _, tc := range overflowCases {
		t.Run("overflow_"+tc.name, func(t *testing.T) {
			if err := ValidateTileManifest(tc.m); err == nil || !strings.Contains(err.Error(), "overflow") {
				t.Fatalf("ValidateTileManifest(%s) err=%v, want overflow error", tc.name, err)
			}
		})
	}
}

func TestExtractTileInput1x2HaloZeroAndEdge(t *testing.T) {
	// Full tensor: C=2, H=4, W=8 (non-64B-aligned: W*2=16, row_stride=64).
	// 1x2 horizontal split with symmetric halo=2:
	// Left tile:  in_x0=-2, prog.in_w=6 -> spans sx = [-2, -1, 0, 1, 2, 3]
	// Right tile: in_x0=2,  prog.in_w=6 -> spans sx = [2, 3, 4, 5, 6, 7] (wait: let's overhang right too!)
	// Use W=8, out_w=4 per tile, halo=2 -> prog.in_w = 4 + 2 + 2 = 8:
	// Left tile:  in_x0=-2, prog.in_w=8 -> sx = [-2, -1, 0, 1, 2, 3, 4, 5]
	// Right tile: in_x0=2,  prog.in_w=8 -> sx = [2, 3, 4, 5, 6, 7, 8, 9]
	inSpec := TileTensorSpec{C: 2, H: 4, W: 8}
	prog := TileProgramSpec{Name: "p", HWX: "p.hwx", InH: 4, InW: 8, OutH: 4, OutW: 8}
	tiles := []TileSpec{
		{Name: "left", Program: "p", InY0: 0, InX0: -2, CropY: 0, CropX: 2, OutY0: 0, OutX0: 0, OutH: 4, OutW: 4},
		{Name: "right", Program: "p", InY0: 0, InX0: 2, CropY: 0, CropX: 2, OutY0: 0, OutX0: 4, OutH: 4, OutW: 4},
	}

	valOf := func(c, y, x int) uint16 {
		return uint16(0x1000 + c*0x100 + y*0x10 + x + 1)
	}
	fullIn := packTestTensor(t, inSpec.C, inSpec.H, inSpec.W, 0, valOf)

	for _, borderMode := range []string{TileBorderZero, TileBorderEdge} {
		t.Run(borderMode, func(t *testing.T) {
			_, _, tileBytes, _ := checkedSurfaceLayout(inSpec.C, prog.InH, prog.InW, 0)
			dst := make([]byte, tileBytes)
			for _, tile := range tiles {
				// Poison dst completely with 0xa5 before extraction to prove padding & halo are overwritten.
				for i := range dst {
					dst[i] = 0xa5
				}
				if err := ExtractTileInput(fullIn, tile, prog, inSpec, borderMode, dst); err != nil {
					t.Fatalf("ExtractTileInput(%s, %s): %v", borderMode, tile.Name, err)
				}
				assertPaddingZeroed(t, dst, inSpec.C, prog.InH, prog.InW, 0)
				got := unpackTestTensor(t, dst, inSpec.C, prog.InH, prog.InW, 0)
				for c := 0; c < inSpec.C; c++ {
					for ty := 0; ty < prog.InH; ty++ {
						for tx := 0; tx < prog.InW; tx++ {
							sx := tile.InX0 + tx
							var want uint16
							if sx < 0 || sx >= inSpec.W {
								if borderMode == TileBorderZero {
									want = 0
								} else {
									cx := sx
									if cx < 0 {
										cx = 0
									} else {
										cx = inSpec.W - 1
									}
									want = valOf(c, ty, cx)
								}
							} else {
								want = valOf(c, ty, sx)
							}
							actual := got.Data[got.Index(0, c, ty, tx)]
							if actual != want {
								t.Fatalf("%s %s (c=%d,ty=%d,tx=%d,sx=%d): got 0x%04x, want 0x%04x",
									borderMode, tile.Name, c, ty, tx, sx, actual, want)
							}
						}
					}
				}
			}
		})
	}
}

func TestExtractAndStitch2x2NonAlignedWithHalo(t *testing.T) {
	// Non-64B-aligned full frame: C=3, H=10, W=10 (row_stride=64, explicit custom row_stride=128 also tested).
	// 2x2 grid with halo=1 on all sides: each tile has prog 7x7, crop=(1,1), valid out 5x5.
	for _, customRS := range []int{0, 128} {
		t.Run(fmt.Sprintf("rs_%d", customRS), func(t *testing.T) {
			inSpec := TileTensorSpec{C: 3, H: 10, W: 10, RowStride: customRS}
			outSpec := TileTensorSpec{C: 3, H: 10, W: 10, RowStride: customRS}
			prog := TileProgramSpec{Name: "p", HWX: "p.hwx", InH: 7, InW: 7, OutH: 7, OutW: 7}
			tiles := []TileSpec{
				{Name: "tl", Program: "p", InY0: -1, InX0: -1, CropY: 1, CropX: 1, OutY0: 0, OutX0: 0, OutH: 5, OutW: 5},
				{Name: "tr", Program: "p", InY0: -1, InX0: 4, CropY: 1, CropX: 1, OutY0: 0, OutX0: 5, OutH: 5, OutW: 5},
				{Name: "bl", Program: "p", InY0: 4, InX0: -1, CropY: 1, CropX: 1, OutY0: 5, OutX0: 0, OutH: 5, OutW: 5},
				{Name: "br", Program: "p", InY0: 4, InX0: 4, CropY: 1, CropX: 1, OutY0: 5, OutX0: 5, OutH: 5, OutW: 5},
			}

			valOf := func(c, y, x int) uint16 {
				return uint16(0x2000 + c*0x200 + y*0x10 + x)
			}
			fullIn := packTestTensor(t, inSpec.C, inSpec.H, inSpec.W, customRS, valOf)

			_, _, tileBytes, _ := checkedSurfaceLayout(inSpec.C, prog.InH, prog.InW, 0)
			_, _, fullOutBytes, _ := checkedSurfaceLayout(outSpec.C, outSpec.H, outSpec.W, customRS)

			for _, borderMode := range []string{TileBorderZero, TileBorderEdge} {
				stitched := make([]byte, fullOutBytes)
				tileBuf := make([]byte, tileBytes)
				for _, tile := range tiles {
					for i := range tileBuf {
						tileBuf[i] = 0xee
					}
					if err := ExtractTileInput(fullIn, tile, prog, inSpec, borderMode, tileBuf); err != nil {
						t.Fatalf("ExtractTileInput(%s, %s): %v", borderMode, tile.Name, err)
					}
					assertPaddingZeroed(t, tileBuf, inSpec.C, prog.InH, prog.InW, 0)
					// Identity program: tileOut == tileBuf. Verify crop+stitch recovers fullIn bit-for-bit!
					if err := StitchTileOutput(tileBuf, tile, prog, outSpec, stitched); err != nil {
						t.Fatalf("StitchTileOutput(%s, %s): %v", borderMode, tile.Name, err)
					}
				}
				if !bytes.Equal(stitched, fullIn) {
					t.Fatalf("border=%s rs=%d: stitched output differs from full input", borderMode, customRS)
				}
				assertPaddingZeroed(t, stitched, outSpec.C, outSpec.H, outSpec.W, customRS)
			}
		})
	}
}

func TestExtractAndStitchScaleChangingModels(t *testing.T) {
	// 1. 2x upsampling: input (C=2, H=8, W=8) -> output (C=4, H=16, W=16)
	// 2x2 grid with input halo=1: tile in 6x6 -> tile out 12x12 -> crop=(2,2) valid 8x8.
	t.Run("upsample_2x", func(t *testing.T) {
		inSpec := TileTensorSpec{C: 2, H: 8, W: 8}
		outSpec := TileTensorSpec{C: 4, H: 16, W: 16}
		prog := TileProgramSpec{Name: "up2x", HWX: "up2x.hwx", InH: 6, InW: 6, OutH: 12, OutW: 12}
		tiles := []TileSpec{
			{Name: "tl", Program: "up2x", InY0: -1, InX0: -1, CropY: 2, CropX: 2, OutY0: 0, OutX0: 0, OutH: 8, OutW: 8},
			{Name: "tr", Program: "up2x", InY0: -1, InX0: 3, CropY: 2, CropX: 2, OutY0: 0, OutX0: 8, OutH: 8, OutW: 8},
			{Name: "bl", Program: "up2x", InY0: 3, InX0: -1, CropY: 2, CropX: 2, OutY0: 8, OutX0: 0, OutH: 8, OutW: 8},
			{Name: "br", Program: "up2x", InY0: 3, InX0: 3, CropY: 2, CropX: 2, OutY0: 8, OutX0: 8, OutH: 8, OutW: 8},
		}

		inVal := func(c, y, x int) uint16 {
			return fp16.FromFloat64(float64(c*100 + y*10 + x + 1))
		}
		fullIn := packTestTensor(t, inSpec.C, inSpec.H, inSpec.W, 0, inVal)

		// Simulated 2x nearest upsample + channel expansion: out[oc, oy, ox] = in[oc%2, oy/2, ox/2] + float64(oc)
		wantOut := packTestTensor(t, outSpec.C, outSpec.H, outSpec.W, 0, func(oc, oy, ox int) uint16 {
			base := fp16.ToFloat64(inVal(oc%2, oy/2, ox/2))
			return fp16.FromFloat64(base + float64(oc))
		})

		_, _, tileInBytes, _ := checkedSurfaceLayout(inSpec.C, prog.InH, prog.InW, 0)
		_, _, fullOutBytes, _ := checkedSurfaceLayout(outSpec.C, outSpec.H, outSpec.W, 0)
		tileIn := make([]byte, tileInBytes)
		fullOut := make([]byte, fullOutBytes)

		for _, tile := range tiles {
			if err := ExtractTileInput(fullIn, tile, prog, inSpec, TileBorderEdge, tileIn); err != nil {
				t.Fatal(err)
			}
			inT := unpackTestTensor(t, tileIn, inSpec.C, prog.InH, prog.InW, 0)
			tileOut := packTestTensor(t, outSpec.C, prog.OutH, prog.OutW, 0, func(oc, oy, ox int) uint16 {
				v := fp16.ToFloat64(inT.Data[inT.Index(0, oc%2, oy/2, ox/2)])
				return fp16.FromFloat64(v + float64(oc))
			})
			if err := StitchTileOutput(tileOut, tile, prog, outSpec, fullOut); err != nil {
				t.Fatal(err)
			}
		}
		if !bytes.Equal(fullOut, wantOut) {
			t.Fatalf("2x upsampling stitched output mismatch")
		}
	})

	// 2. 0.5x downsampling: input (C=4, H=16, W=16) -> output (C=2, H=8, W=8)
	// 2x2 grid with input halo=2: tile in 12x12 -> tile out 6x6 -> crop=(1,1) valid 4x4.
	t.Run("downsample_0.5x", func(t *testing.T) {
		inSpec := TileTensorSpec{C: 4, H: 16, W: 16}
		outSpec := TileTensorSpec{C: 2, H: 8, W: 8}
		prog := TileProgramSpec{Name: "down2x", HWX: "down2x.hwx", InH: 12, InW: 12, OutH: 6, OutW: 6}
		tiles := []TileSpec{
			{Name: "tl", Program: "down2x", InY0: -2, InX0: -2, CropY: 1, CropX: 1, OutY0: 0, OutX0: 0, OutH: 4, OutW: 4},
			{Name: "tr", Program: "down2x", InY0: -2, InX0: 6, CropY: 1, CropX: 1, OutY0: 0, OutX0: 4, OutH: 4, OutW: 4},
			{Name: "bl", Program: "down2x", InY0: 6, InX0: -2, CropY: 1, CropX: 1, OutY0: 4, OutX0: 0, OutH: 4, OutW: 4},
			{Name: "br", Program: "down2x", InY0: 6, InX0: 6, CropY: 1, CropX: 1, OutY0: 4, OutX0: 4, OutH: 4, OutW: 4},
		}

		inVal := func(c, y, x int) uint16 {
			return fp16.FromFloat64(float64((c+1)*2 + y + x))
		}
		fullIn := packTestTensor(t, inSpec.C, inSpec.H, inSpec.W, 0, inVal)

		// Simulated 2x2 strided sample + channel sum: out[oc, oy, ox] = in[2*oc, 2*oy, 2*ox] + in[2*oc+1, 2*oy+1, 2*ox+1]
		wantOut := packTestTensor(t, outSpec.C, outSpec.H, outSpec.W, 0, func(oc, oy, ox int) uint16 {
			a := fp16.ToFloat64(inVal(2*oc, 2*oy, 2*ox))
			b := fp16.ToFloat64(inVal(2*oc+1, 2*oy+1, 2*ox+1))
			return fp16.FromFloat64(a + b)
		})

		_, _, tileInBytes, _ := checkedSurfaceLayout(inSpec.C, prog.InH, prog.InW, 0)
		_, _, fullOutBytes, _ := checkedSurfaceLayout(outSpec.C, outSpec.H, outSpec.W, 0)
		tileIn := make([]byte, tileInBytes)
		fullOut := make([]byte, fullOutBytes)

		for _, tile := range tiles {
			if err := ExtractTileInput(fullIn, tile, prog, inSpec, TileBorderZero, tileIn); err != nil {
				t.Fatal(err)
			}
			inT := unpackTestTensor(t, tileIn, inSpec.C, prog.InH, prog.InW, 0)
			tileOut := packTestTensor(t, outSpec.C, prog.OutH, prog.OutW, 0, func(oc, oy, ox int) uint16 {
				a := fp16.ToFloat64(inT.Data[inT.Index(0, 2*oc, 2*oy, 2*ox)])
				b := fp16.ToFloat64(inT.Data[inT.Index(0, 2*oc+1, 2*oy+1, 2*ox+1)])
				return fp16.FromFloat64(a + b)
			})
			if err := StitchTileOutput(tileOut, tile, prog, outSpec, fullOut); err != nil {
				t.Fatal(err)
			}
		}
		if !bytes.Equal(fullOut, wantOut) {
			t.Fatalf("0.5x downsampling stitched output mismatch")
		}
	})
}

func TestExtractTileInputOverhangBothSidesAndOutsideFrame(t *testing.T) {
	inSpec := TileTensorSpec{C: 1, H: 2, W: 3}
	prog := TileProgramSpec{Name: "wide", HWX: "w.hwx", InH: 4, InW: 5, OutH: 4, OutW: 5}
	fullIn := packTestTensor(t, 1, 2, 3, 0, func(_, y, x int) uint16 {
		return uint16(10*(y+1) + (x + 1))
	})
	_, _, tileBytes, _ := checkedSurfaceLayout(1, 4, 5, 0)
	dst := make([]byte, tileBytes)

	// Tile overhangs top, bottom, left, AND right simultaneously: in_y0=-1, in_x0=-1 for 4x5 on 2x3 frame.
	tile := TileSpec{Program: "wide", InY0: -1, InX0: -1, OutH: 2, OutW: 3}
	if err := ExtractTileInput(fullIn, tile, prog, inSpec, TileBorderEdge, dst); err != nil {
		t.Fatal(err)
	}
	assertPaddingZeroed(t, dst, 1, 4, 5, 0)
	got := unpackTestTensor(t, dst, 1, 4, 5, 0)
	wantRows := [4][5]uint16{
		{11, 11, 12, 13, 13},
		{11, 11, 12, 13, 13},
		{21, 21, 22, 23, 23},
		{21, 21, 22, 23, 23},
	}
	for y := 0; y < 4; y++ {
		for x := 0; x < 5; x++ {
			if got.Data[got.Index(0, 0, y, x)] != wantRows[y][x] {
				t.Fatalf("edge overhang (%d,%d): got %d, want %d", y, x, got.Data[got.Index(0, 0, y, x)], wantRows[y][x])
			}
		}
	}

	// Completely to the right of frame (in_x0 = 10) in edge mode clamps to rightmost column.
	tileRight := TileSpec{Program: "wide", InY0: 0, InX0: 10, OutH: 2, OutW: 3}
	if err := ExtractTileInput(fullIn, tileRight, prog, inSpec, TileBorderEdge, dst); err != nil {
		t.Fatal(err)
	}
	gotR := unpackTestTensor(t, dst, 1, 4, 5, 0)
	if gotR.Data[gotR.Index(0, 0, 0, 0)] != 13 || gotR.Data[gotR.Index(0, 0, 1, 4)] != 23 {
		t.Fatalf("right-outside edge clamp mismatch: (0,0)=%d (1,4)=%d",
			gotR.Data[gotR.Index(0, 0, 0, 0)], gotR.Data[gotR.Index(0, 0, 1, 4)])
	}
}

// evalBox3x3Surface computes a 3x3 average filter (padding=1 using borderMode) on a strided fp16 surface.
func evalBox3x3Surface(data []byte, c, h, w int, borderMode string) []byte {
	rs := ref.AlignUp(w*2, TileRowAlign)
	plane := h * rs
	out := make([]byte, c*plane)
	readPx := func(ci, y, x int) float64 {
		if y < 0 || y >= h || x < 0 || x >= w {
			if borderMode == TileBorderZero {
				return 0
			}
			if y < 0 {
				y = 0
			} else if y >= h {
				y = h - 1
			}
			if x < 0 {
				x = 0
			} else if x >= w {
				x = w - 1
			}
		}
		bits := binary.LittleEndian.Uint16(data[ci*plane+y*rs+x*2:])
		return fp16.ToFloat64(bits)
	}
	for ci := 0; ci < c; ci++ {
		for y := 0; y < h; y++ {
			for x := 0; x < w; x++ {
				sum := 0.0
				for dy := -1; dy <= 1; dy++ {
					for dx := -1; dx <= 1; dx++ {
						sum += readPx(ci, y+dy, x+dx)
					}
				}
				v := fp16.FromFloat64(sum / 9.0)
				binary.LittleEndian.PutUint16(out[ci*plane+y*rs+x*2:], v)
			}
		}
	}
	return out
}

func TestExecuteTiledSharedSingleProgram2x2CopyAndInPlace(t *testing.T) {
	dir := t.TempDir()
	// Full frame: C=2, H=12, W=12 (non-64B-aligned: row_stride=64).
	// Single shared program: 8x8 -> 8x8 (halo=1 around 6x6 valid output).
	const C, fullH, fullW = 2, 12, 12
	const tileH, tileW = 8, 8
	_, _, tileBytes, _ := checkedSurfaceLayout(C, tileH, tileW, 0)

	hwxBytes := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(tileBytes)},
		{dir: 2, size: uint64(tileBytes)},
	})
	writeStageFile(t, dir, "tile.hwx", hwxBytes)
	writeSectionsDir(t, filepath.Join(dir, "tile_secs"), hwxBytes)

	for _, borderMode := range []string{TileBorderZero, TileBorderEdge} {
		t.Run("border_"+borderMode, func(t *testing.T) {
			manifestJSON := fmt.Sprintf(`{
				"version": 1,
				"input":  {"name": "x", "c": %d, "h": %d, "w": %d},
				"output": {"name": "y", "c": %d, "h": %d, "w": %d},
				"border_mode": %q,
				"programs": [
					{"name": "box3x3", "hwx": "tile.hwx", "sections_dir": "tile_secs", "in_h": %d, "in_w": %d, "out_h": %d, "out_w": %d}
				],
				"tiles": [
					{"name": "tl", "program": "box3x3", "in_y0": -1, "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 0, "out_h": 6, "out_w": 6},
					{"name": "tr", "program": "box3x3", "in_y0": -1, "in_x0": 5,  "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 6, "out_h": 6, "out_w": 6},
					{"name": "bl", "program": "box3x3", "in_y0": 5,  "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 6, "out_x0": 0, "out_h": 6, "out_w": 6},
					{"name": "br", "program": "box3x3", "in_y0": 5,  "in_x0": 5,  "crop_y": 1, "crop_x": 1, "out_y0": 6, "out_x0": 6, "out_h": 6, "out_w": 6}
				]
			}`, C, fullH, fullW, C, fullH, fullW, borderMode, tileH, tileW, tileH, tileW)

			manifestPath := writeStageFile(t, dir, fmt.Sprintf("tiled_%s.json", borderMode), []byte(manifestJSON))
			manifest, err := LoadTileManifest(manifestPath)
			if err != nil {
				t.Fatalf("LoadTileManifest: %v", err)
			}

			fullIn := packTestTensor(t, C, fullH, fullW, 0, func(c, y, x int) uint16 {
				return fp16.FromFloat64(float64((c+1)*3+y*2+x) * 0.25)
			})
			wantFullOut := evalBox3x3Surface(fullIn, C, fullH, fullW, borderMode)

			// Note: each tile program runs a plain zero-padded 3x3 box filter on its 8x8 tile input;
			// after cropping the 1px halo border, interior pixels depend ONLY on the 8x8 tile input
			// (which ExtractTileInput populated with the exact borderMode!).
			tileCompute := func(_ int, inBuf []byte, _ int) []byte {
				return evalBox3x3Surface(inBuf, C, tileH, tileW, TileBorderZero)
			}

			zeroULP := 0
			for _, inPlace := range []bool{false, true} {
				modeName := "copy"
				if inPlace {
					modeName = "in-place"
				}
				t.Run(modeName, func(t *testing.T) {
					tr := newTiledMockTransport(map[string]MockDeviceSpec{
						"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
					}, tileCompute)

					warmup, runs := 1, 3
					out, rep, err := ExecuteTiled(tr, manifest, fullIn, TiledExecOptions{
						Warmup:   warmup,
						Runs:     runs,
						InPlace:  inPlace,
						Expected: wantFullOut,
						Atol:     0,
						Rtol:     0,
						MaxULP:   &zeroULP,
					})
					if err != nil {
						t.Fatalf("ExecuteTiled (%s, %s): %v", borderMode, modeName, err)
					}
					if !bytes.Equal(out, wantFullOut) {
						t.Fatalf("stitched output != full-frame reference (%s, %s)", borderMode, modeName)
					}
					// Shared program MUST be loaded ONCE and executed 4 * (warmup + runs) times!
					if tr.loadCount != 1 {
						t.Fatalf("LoadProgram called %d times, want 1", tr.loadCount)
					}
					wantExecs := 4 * (warmup + runs)
					if tr.execCount != wantExecs {
						t.Fatalf("H16Exec called %d times, want %d", tr.execCount, wantExecs)
					}
					if tr.maxConcurrentFDs != 1 || len(tr.MockTransport.openFDs) != 0 || tr.openCount != tr.closeCount {
						t.Fatalf("fd lifecycle violation: max=%d active=%d opens=%d closes=%d",
							tr.maxConcurrentFDs, len(tr.MockTransport.openFDs), tr.openCount, tr.closeCount)
					}
					if inPlace {
						if tr.mmapCount != 2 || tr.munmapCount != 2 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
							t.Fatalf("mmap lifecycle violation: mmap=%d munmap=%d active=%d closedBeforeUnmap=%d",
								tr.mmapCount, tr.munmapCount, len(tr.activeMmaps), tr.closedBeforeUnmap)
						}
					} else {
						if len(tr.ObservedOutputPoisonOK) != wantExecs {
							t.Fatalf("expected %d output poison checks, got %d", wantExecs, len(tr.ObservedOutputPoisonOK))
						}
						for i, ok := range tr.ObservedOutputPoisonOK {
							if !ok {
								t.Fatalf("tile exec %d did not observe 0xff output poison", i)
							}
						}
					}
					// Every observed tile input must have strictly zero 64B row-stride padding bytes.
					for idx, inSlice := range tr.observedInputSlices {
						assertPaddingZeroed(t, inSlice, C, tileH, tileW, 0)
						_ = idx
					}
					if rep.Mode != modeName || rep.BorderMode != borderMode || rep.ProgramCount != 1 || rep.TileCount != 4 ||
						rep.Warmup != warmup || rep.Runs != runs || !rep.Repeatable ||
						len(rep.LatenciesMS) != runs || len(rep.Tiles) != 4 ||
						rep.Comparison == nil || !rep.Comparison.Passed {
						t.Fatalf("unexpected TiledReport: %+v", rep)
					}
					for ti, trep := range rep.Tiles {
						if len(trep.LatenciesMS) != runs {
							t.Fatalf("tile[%d] latencies=%d, want %d", ti, len(trep.LatenciesMS), runs)
						}
						if !(trep.MinMS <= trep.MedianMS && trep.MedianMS <= trep.P95MS) {
							t.Fatalf("tile[%d] invalid latency order: min=%v med=%v p95=%v", ti, trep.MinMS, trep.MedianMS, trep.P95MS)
						}
					}
				})
			}
		})
	}

	// Verify 4 KiB page rejection in --in-place mode closes fds cleanly.
	tr4K := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	tr4K.HostPageSize = 4096
	manifest, _ := LoadTileManifest(filepath.Join(dir, "tiled_zero.json"))
	if _, _, err := ExecuteTiled(tr4K, manifest, nil, TiledExecOptions{Runs: 1, InPlace: true}); err == nil || !strings.Contains(err.Error(), "16 KiB") {
		t.Fatalf("expected 4 KiB rejection, got %v", err)
	}
	if len(tr4K.MockTransport.openFDs) != 0 {
		t.Fatalf("fd leak after 4 KiB rejection: %d", len(tr4K.MockTransport.openFDs))
	}
}

func TestExecuteTiledMultiProgramAltInputExpectedAndRepeatability(t *testing.T) {
	dir := t.TempDir()
	// Full frame: C=1, H=4, W=12 split horizontally into 2 asymmetric programs:
	// prog0 ("left_edge"):  in 4x6 -> out 4x6 (surface 0 = output, surface 1 = input to test direction order!)
	// prog1 ("right_body"): in 4x8 -> out 4x8 (surface 0 = input, surface 1 = output)
	_, _, leftBytes, _ := checkedSurfaceLayout(1, 4, 6, 0)
	_, _, rightBytes, _ := checkedSurfaceLayout(1, 4, 8, 0)

	writeStageFile(t, dir, "left.hwx", buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 2, size: uint64(leftBytes)},
		{dir: 1, size: uint64(leftBytes)},
	}))
	writeStageFile(t, dir, "right.hwx", buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 1, size: uint64(rightBytes)},
		{dir: 2, size: uint64(rightBytes)},
	}))

	manifest := &TileManifest{
		Version: 1,
		Input:   TileTensorSpec{Name: "x", C: 1, H: 4, W: 12},
		Output:  TileTensorSpec{Name: "y", C: 1, H: 4, W: 12},
		Programs: []TileProgramSpec{
			{Name: "left_edge", HWX: "left.hwx", InH: 4, InW: 6, OutH: 4, OutW: 6},
			{Name: "right_body", HWX: "right.hwx", InH: 4, InW: 8, OutH: 4, OutW: 8},
		},
		Tiles: []TileSpec{
			// default tile name ("tile_0") tested by leaving Name empty
			{Program: "left_edge", InY0: 0, InX0: 0, CropY: 0, CropX: 0, OutY0: 0, OutX0: 0, OutH: 4, OutW: 5},
			{Name: "right", Program: "right_body", InY0: 0, InX0: 4, CropY: 0, CropX: 1, OutY0: 0, OutX0: 5, OutH: 4, OutW: 7},
		},
		BaseDir: dir,
	}

	inA := packTestTensor(t, 1, 4, 12, 0, func(_, y, x int) uint16 {
		return fp16.FromFloat64(float64(y*12+x+1) * 0.5)
	})
	inB := packTestTensor(t, 1, 4, 12, 0, func(_, y, x int) uint16 {
		return fp16.FromFloat64(float64(y*12+x+1)*0.5 + 1.0)
	})
	wantA := packTestTensor(t, 1, 4, 12, 0, func(_, y, x int) uint16 {
		v := float64(y*12+x+1) * 0.5
		if x < 5 {
			return fp16.FromFloat64(v * 2.0) // left_edge doubles
		}
		return fp16.FromFloat64(v + 3.0) // right_body adds 3
	})

	compute := func(progIdx int, inBuf []byte, _ int) []byte {
		vals, _ := fp16.DecodeLE(inBuf)
		out := make([]uint16, len(vals))
		for i, u := range vals {
			f := fp16.ToFloat64(u)
			if progIdx == 0 {
				out[i] = fp16.FromFloat64(f * 2.0)
			} else {
				out[i] = fp16.FromFloat64(f + 3.0)
			}
		}
		return fp16.EncodeLE(out)
	}

	// 1. Multi-program + warmup=1 + runs=4 + alt-input + expected pass
	tr := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH16},
	}, compute)
	zeroULP := 0
	out, rep, err := ExecuteTiled(tr, manifest, inA, TiledExecOptions{
		Warmup:   1,
		Runs:     4,
		AltInput: inB,
		Expected: wantA,
		Atol:     1e-3,
		Rtol:     1e-3,
		MaxULP:   &zeroULP,
	})
	if err != nil {
		t.Fatalf("ExecuteTiled multi-program failed: %v", err)
	}
	if !bytes.Equal(out, wantA) {
		t.Fatalf("multi-program stitched output mismatch")
	}
	if tr.loadCount != 2 || tr.maxConcurrentFDs != 2 || tr.execCount != 10 {
		t.Fatalf("unexpected counts: load=%d maxFD=%d exec=%d", tr.loadCount, tr.maxConcurrentFDs, tr.execCount)
	}
	if rep.Tiles[0].Name != "tile_0" || rep.Tiles[1].Name != "right" || rep.BorderMode != TileBorderZero {
		t.Fatalf("unexpected tile names / border_mode: %+v", rep)
	}
	if rep.AltOutputSHA256 == "" || rep.AltOutputSHA256 == rep.OutputSHA256 {
		t.Fatalf("expected distinct primary and alt SHA256: %+v", rep)
	}
	if rep.Comparison == nil || !rep.Comparison.Passed {
		t.Fatalf("expected comparison pass, got %+v", rep.Comparison)
	}

	// 2. Expected fail reports Passed=false without returning execution error
	badExp := make([]byte, len(wantA))
	copy(badExp, wantA)
	badExp[0] ^= 0x3c
	trExpFail := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH16},
	}, compute)
	_, repFail, err := ExecuteTiled(trExpFail, manifest, inA, TiledExecOptions{
		Runs:     1,
		Expected: badExp,
		Atol:     1e-3,
		Rtol:     1e-3,
	})
	if err != nil {
		t.Fatalf("expected mismatch should return comparison result, got err: %v", err)
	}
	if repFail.Comparison == nil || repFail.Comparison.Passed {
		t.Fatalf("expected Passed=false, got %+v", repFail.Comparison)
	}

	// 3. Non-determinism on primary run fails
	trNonDet := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH16},
	}, func(progIdx int, inBuf []byte, call int) []byte {
		res := compute(progIdx, inBuf, call)
		if progIdx == 1 && call == 2 {
			res[2] ^= 0x01
		}
		return res
	})
	if _, _, err := ExecuteTiled(trNonDet, manifest, inA, TiledExecOptions{Runs: 2}); err == nil || !strings.Contains(err.Error(), "non-deterministic") {
		t.Fatalf("expected non-deterministic error, got %v", err)
	}

	// 4. Non-determinism on alt-input run fails
	trNonDetAlt := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH16},
	}, func(progIdx int, inBuf []byte, call int) []byte {
		res := compute(progIdx, inBuf, call)
		if progIdx == 0 && call == 4 {
			res[0] ^= 0x04
		}
		return res
	})
	if _, _, err := ExecuteTiled(trNonDetAlt, manifest, inA, TiledExecOptions{Runs: 4, AltInput: inB}); err == nil || !strings.Contains(err.Error(), "non-deterministic alt-input") {
		t.Fatalf("expected non-deterministic alt-input error, got %v", err)
	}

	// 5. --alt-input with --runs 1 rejected
	if _, _, err := ExecuteTiled(tr, manifest, inA, TiledExecOptions{Runs: 1, AltInput: inB}); err == nil || !strings.Contains(err.Error(), "--runs >= 2") {
		t.Fatalf("expected --runs >= 2 error, got %v", err)
	}
}

func TestExecuteTiledResourceCleanupAndRuntimeErrors(t *testing.T) {
	dir := t.TempDir()
	_, _, surfBytes, _ := checkedSurfaceLayout(1, 4, 4, 0)
	h17Valid := writeStageFile(t, dir, "h17.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(surfBytes)},
		{dir: 2, size: uint64(surfBytes)},
	}))
	h16Valid := writeStageFile(t, dir, "h16.hwx", buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 1, size: uint64(surfBytes)},
		{dir: 2, size: uint64(surfBytes)},
	}))
	h17TwoIn := writeStageFile(t, dir, "h17_2in.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(surfBytes)},
		{dir: 1, size: uint64(surfBytes)},
		{dir: 2, size: uint64(surfBytes)},
	}))
	h17BadInSz := writeStageFile(t, dir, "h17_bad_in.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(surfBytes + 64)},
		{dir: 2, size: uint64(surfBytes)},
	}))
	h17BadOutSz := writeStageFile(t, dir, "h17_bad_out.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(surfBytes)},
		{dir: 2, size: uint64(surfBytes + 64)},
	}))

	twoProgManifest := &TileManifest{
		Version: 1,
		Input:   TileTensorSpec{C: 1, H: 4, W: 8},
		Output:  TileTensorSpec{C: 1, H: 4, W: 8},
		Programs: []TileProgramSpec{
			{Name: "p0", HWX: h17Valid, InH: 4, InW: 4, OutH: 4, OutW: 4},
			{Name: "p1", HWX: h17Valid, InH: 4, InW: 4, OutH: 4, OutW: 4},
		},
		Tiles: []TileSpec{
			{Name: "left", Program: "p0", InY0: 0, InX0: 0, OutY0: 0, OutX0: 0, OutH: 4, OutW: 4},
			{Name: "right", Program: "p1", InY0: 0, InX0: 4, OutY0: 0, OutX0: 4, OutH: 4, OutW: 4},
		},
	}

	// 1. Partial setup / execution failure cleanup verification (LIFO Munmap before Close, zero leaks).
	cleanupCases := []struct {
		name    string
		inPlace bool
		setup   func(tr *tiledMockTransport)
	}{
		{"open_fail_prog1", false, func(tr *tiledMockTransport) { tr.openFailAt = 2 }},
		{"load_fail_prog1", false, func(tr *tiledMockTransport) { tr.loadFailAt = 2 }},
		{"mmap_fail_mid", true, func(tr *tiledMockTransport) { tr.mmapFailAt = 3 }},
		{"exec_fail_copy", false, func(tr *tiledMockTransport) { tr.execFailAt = 2 }},
		{"exec_fail_inplace", true, func(tr *tiledMockTransport) { tr.execFailAt = 2 }},
	}
	for _, tc := range cleanupCases {
		t.Run("cleanup_"+tc.name, func(t *testing.T) {
			tr := newTiledMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			tc.setup(tr)
			if _, _, err := ExecuteTiled(tr, twoProgManifest, nil, TiledExecOptions{Runs: 1, InPlace: tc.inPlace}); err == nil {
				t.Fatalf("expected failure for %s", tc.name)
			}
			if len(tr.MockTransport.openFDs) != 0 {
				t.Fatalf("%s leaked %d fds", tc.name, len(tr.MockTransport.openFDs))
			}
			if len(tr.activeMmaps) != 0 {
				t.Fatalf("%s leaked %d mmaps", tc.name, len(tr.activeMmaps))
			}
			if tr.closedBeforeUnmap != 0 {
				t.Fatalf("%s closed %d fds before munmap", tc.name, tr.closedBeforeUnmap)
			}
		})
	}

	// 2. Program 0 preserves ErrNoMatchingDevice; later program ENOENT returns a normal error (not ErrNoMatchingDevice).
	emptyTr := newTiledMockTransport(map[string]MockDeviceSpec{}, nil)
	if _, _, err := ExecuteTiled(emptyTr, twoProgManifest, nil, TiledExecOptions{Runs: 1}); !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("program 0 expected ErrNoMatchingDevice, got %v", err)
	}

	trDisappear := newTiledMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	trDisappear.failSecondDiscover = true
	_, _, err := ExecuteTiled(trDisappear, twoProgManifest, nil, TiledExecOptions{Runs: 1})
	if err == nil {
		t.Fatalf("expected failure when device disappears before program 1")
	}
	if errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("program 1 failure must NOT preserve ErrNoMatchingDevice (got %v)", err)
	}
	if len(trDisappear.MockTransport.openFDs) != 0 {
		t.Fatalf("fd leak after program 1 discover failure: %d", len(trDisappear.MockTransport.openFDs))
	}

	// 3. Runtime validation errors (mixed chips, wrong surface count, surface size mismatch, input/alt-input mismatch).
	runtimeErrCases := []struct {
		name    string
		m       *TileManifest
		input   []byte
		opts    TiledExecOptions
		wantSub string
	}{
		{
			name: "mixed_chips",
			m: &TileManifest{
				Version: 1,
				Input:   TileTensorSpec{C: 1, H: 4, W: 8},
				Output:  TileTensorSpec{C: 1, H: 4, W: 8},
				Programs: []TileProgramSpec{
					{Name: "p0", HWX: h17Valid, InH: 4, InW: 4, OutH: 4, OutW: 4},
					{Name: "p1", HWX: h16Valid, InH: 4, InW: 4, OutH: 4, OutW: 4},
				},
				Tiles: []TileSpec{
					{Program: "p0", OutY0: 0, OutX0: 0, OutH: 4, OutW: 4},
					{Program: "p1", OutY0: 0, OutX0: 4, OutH: 4, OutW: 4},
				},
			},
			wantSub: "mixed chip families",
		},
		{
			name: "wrong_surface_count",
			m: &TileManifest{
				Version:  1,
				Input:    TileTensorSpec{C: 1, H: 4, W: 4},
				Output:   TileTensorSpec{C: 1, H: 4, W: 4},
				Programs: []TileProgramSpec{{Name: "p0", HWX: h17TwoIn, InH: 4, InW: 4, OutH: 4, OutW: 4}},
				Tiles:    []TileSpec{{Program: "p0", OutH: 4, OutW: 4}},
			},
			wantSub: "exactly 1 input surface and 1 output surface",
		},
		{
			name: "input_surface_size_mismatch",
			m: &TileManifest{
				Version:  1,
				Input:    TileTensorSpec{C: 1, H: 4, W: 4},
				Output:   TileTensorSpec{C: 1, H: 4, W: 4},
				Programs: []TileProgramSpec{{Name: "p0", HWX: h17BadInSz, InH: 4, InW: 4, OutH: 4, OutW: 4}},
				Tiles:    []TileSpec{{Program: "p0", OutH: 4, OutW: 4}},
			},
			wantSub: "input surface size",
		},
		{
			name: "output_surface_size_mismatch",
			m: &TileManifest{
				Version:  1,
				Input:    TileTensorSpec{C: 1, H: 4, W: 4},
				Output:   TileTensorSpec{C: 1, H: 4, W: 4},
				Programs: []TileProgramSpec{{Name: "p0", HWX: h17BadOutSz, InH: 4, InW: 4, OutH: 4, OutW: 4}},
				Tiles:    []TileSpec{{Program: "p0", OutH: 4, OutW: 4}},
			},
			wantSub: "output surface size",
		},
		{
			name:    "input_payload_size_mismatch",
			m:       twoProgManifest,
			input:   make([]byte, 32),
			wantSub: "input size mismatch",
		},
		{
			name:    "alt_input_payload_size_mismatch",
			m:       twoProgManifest,
			opts:    TiledExecOptions{Runs: 2, AltInput: make([]byte, 32)},
			wantSub: "alt-input size mismatch",
		},
	}

	for _, tc := range runtimeErrCases {
		t.Run("runtime_"+tc.name, func(t *testing.T) {
			tr := newTiledMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			opts := tc.opts
			if opts.Runs == 0 {
				opts.Runs = 1
			}
			_, _, err := ExecuteTiled(tr, tc.m, tc.input, opts)
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ExecuteTiled(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("ExecuteTiled(%s) leaked fds=%d mmaps=%d", tc.name, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}

	// 4. TiledReport JSON marshaling sanity check
	rawRep, err := json.Marshal(TiledReport{Mode: "copy", BorderMode: "edge", ProgramCount: 1, TileCount: 4})
	if err != nil || !strings.Contains(string(rawRep), `"tile_count":4`) || !strings.Contains(string(rawRep), `"border_mode":"edge"`) {
		t.Fatalf("unexpected TiledReport JSON: %s (err=%v)", string(rawRep), err)
	}
}

func TestExtractAndStitchParallelLargeMultiChannel(t *testing.T) {
	// C=16, H=128, W=140 -> non-64B-aligned (W*2=280, default row_stride=320),
	// full surface = 655,360 bytes (> 512 KiB).
	// Tile input 100x100 -> 409,600 bytes (> 256 KiB parallel threshold).
	// Stitch crop 96x96 -> 192 * 96 * 16 = 294,912 bytes (> 256 KiB parallel threshold).
	const (
		C     = 16
		fullH = 128
		fullW = 140
		progH = 100
		progW = 100
		outH  = 96
		outW  = 96
	)

	prog := TileProgramSpec{Name: "p", HWX: "p.hwx", InH: progH, InW: progW, OutH: progH, OutW: progW}
	tileCases := []struct {
		name string
		tile TileSpec
	}{
		{
			name: "interior",
			tile: TileSpec{Name: "int", Program: "p", InY0: 10, InX0: 12, CropY: 2, CropX: 2, OutY0: 12, OutX0: 14, OutH: outH, OutW: outW},
		},
		{
			name: "overhang_top_left",
			tile: TileSpec{Name: "tl", Program: "p", InY0: -4, InX0: -5, CropY: 4, CropX: 4, OutY0: 0, OutX0: 0, OutH: outH, OutW: outW},
		},
		{
			name: "overhang_bottom_right",
			tile: TileSpec{Name: "br", Program: "p", InY0: 36, InX0: 48, CropY: 0, CropX: 0, OutY0: 32, OutX0: 44, OutH: outH, OutW: outW},
		},
	}

	_, tilePlane, tileBytes, err := checkedSurfaceLayout(C, progH, progW, 0)
	if err != nil {
		t.Fatal(err)
	}
	if tileBytes < tileParallelThresholdBytes {
		t.Fatalf("test setup error: tileBytes=%d < threshold=%d", tileBytes, tileParallelThresholdBytes)
	}

	for _, customRS := range []int{0, 384} {
		inSpec := TileTensorSpec{C: C, H: fullH, W: fullW, RowStride: customRS}
		outSpec := TileTensorSpec{C: C, H: fullH, W: fullW, RowStride: customRS}
		fullRS, fullPlane, fullBytes, err := checkedSurfaceLayout(C, fullH, fullW, customRS)
		if err != nil {
			t.Fatal(err)
		}
		if fullBytes <= 512*1024 {
			t.Fatalf("test setup error: fullBytes=%d <= 512 KiB", fullBytes)
		}

		// Populate fullIn with deterministic active pixels and zero padding.
		fullIn := make([]byte, fullBytes)
		for c := 0; c < C; c++ {
			for y := 0; y < fullH; y++ {
				rowOff := c*fullPlane + y*fullRS
				for x := 0; x < fullW; x++ {
					v := uint16(((c+1)*997 + y*131 + x*17) & 0xffff)
					binary.LittleEndian.PutUint16(fullIn[rowOff+x*2:], v)
				}
			}
		}

		singleInSpec := TileTensorSpec{C: 1, H: fullH, W: fullW, RowStride: customRS}
		singleOutSpec := TileTensorSpec{C: 1, H: fullH, W: fullW, RowStride: customRS}

		for _, borderMode := range []string{TileBorderZero, TileBorderEdge} {
			for _, tc := range tileCases {
				t.Run(fmt.Sprintf("rs_%d_%s_%s", customRS, borderMode, tc.name), func(t *testing.T) {
					// Parallel ExtractTileInput across all C=16 channels.
					gotTile := make([]byte, tileBytes)
					for i := range gotTile {
						gotTile[i] = 0xa5 // poison so every byte must be written/zeroed
					}
					if err := ExtractTileInput(fullIn, tc.tile, prog, inSpec, borderMode, gotTile); err != nil {
						t.Fatalf("ExtractTileInput: %v", err)
					}
					assertPaddingZeroed(t, gotTile, C, progH, progW, 0)

					// Reference: invoke single-channel (C=1) ExtractTileInput per plane.
					wantTile := make([]byte, tileBytes)
					for c := 0; c < C; c++ {
						srcPlane := fullIn[c*fullPlane : (c+1)*fullPlane]
						dstPlane := wantTile[c*tilePlane : (c+1)*tilePlane]
						if err := ExtractTileInput(srcPlane, tc.tile, prog, singleInSpec, borderMode, dstPlane); err != nil {
							t.Fatalf("reference ExtractTileInput(c=%d): %v", c, err)
						}
					}
					if !bytes.Equal(gotTile, wantTile) {
						t.Fatalf("parallel ExtractTileInput differs from C=1 reference")
					}

					// Parallel StitchTileOutput across all C=16 channels.
					gotFull := make([]byte, fullBytes)
					if err := StitchTileOutput(gotTile, tc.tile, prog, outSpec, gotFull); err != nil {
						t.Fatalf("StitchTileOutput: %v", err)
					}
					assertPaddingZeroed(t, gotFull, C, fullH, fullW, customRS)

					// Reference: invoke single-channel (C=1) StitchTileOutput per plane.
					wantFull := make([]byte, fullBytes)
					for c := 0; c < C; c++ {
						srcPlane := wantTile[c*tilePlane : (c+1)*tilePlane]
						dstPlane := wantFull[c*fullPlane : (c+1)*fullPlane]
						if err := StitchTileOutput(srcPlane, tc.tile, prog, singleOutSpec, dstPlane); err != nil {
							t.Fatalf("reference StitchTileOutput(c=%d): %v", c, err)
						}
					}
					if !bytes.Equal(gotFull, wantFull) {
						t.Fatalf("parallel StitchTileOutput differs from C=1 reference")
					}
				})
			}
		}
	}
}

func TestExecuteTiledLargeMultiChannelWarmupAltAndNoAliasing(t *testing.T) {
	dir := t.TempDir()
	// Full frame: C=16, H=128, W=138 (non-64B-aligned: W*2=276, fullRS=320, fullBytes=655,360 > 512 KiB).
	// 2x1 vertical split with 2px halo:
	//   prog: 68x138 -> tileBytes = 16 * 68 * 320 = 348,160 (> 256 KiB parallel extract)
	//   stitch per tile: 276 * 64 * 16 = 282,624 (> 256 KiB parallel stitch)
	const (
		C     = 16
		fullH = 128
		fullW = 138
		tileH = 68
		tileW = 138
	)
	fullRS, fullPlane, fullBytes, err := checkedSurfaceLayout(C, fullH, fullW, 0)
	if err != nil {
		t.Fatal(err)
	}
	tileRS, tilePlane, tileBytes, err := checkedSurfaceLayout(C, tileH, tileW, 0)
	if err != nil {
		t.Fatal(err)
	}

	writeStageFile(t, dir, "tile.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(tileBytes)},
		{dir: 2, size: uint64(tileBytes)},
	}))

	manifest := &TileManifest{
		Version:    1,
		Input:      TileTensorSpec{Name: "x", C: C, H: fullH, W: fullW},
		Output:     TileTensorSpec{Name: "y", C: C, H: fullH, W: fullW},
		BorderMode: TileBorderEdge,
		Programs: []TileProgramSpec{
			{Name: "p", HWX: "tile.hwx", InH: tileH, InW: tileW, OutH: tileH, OutW: tileW},
		},
		Tiles: []TileSpec{
			{Name: "top", Program: "p", InY0: -2, InX0: 0, CropY: 2, CropX: 0, OutY0: 0, OutX0: 0, OutH: 64, OutW: fullW},
			{Name: "bot", Program: "p", InY0: 62, InX0: 0, CropY: 2, CropX: 0, OutY0: 64, OutX0: 0, OutH: 64, OutW: fullW},
		},
		BaseDir: dir,
	}

	buildInput := func(seed byte) []byte {
		buf := make([]byte, fullBytes)
		activeBytes := fullW * 2
		for c := 0; c < C; c++ {
			for y := 0; y < fullH; y++ {
				rowOff := c*fullPlane + y*fullRS
				for b := 0; b < activeBytes; b++ {
					buf[rowOff+b] = byte((c*19 + y*7 + b*3 + int(seed)) & 0xff)
				}
			}
		}
		return buf
	}

	// Deterministic per-pixel transform (XOR active bytes with 0x55) that also writes
	// non-zero garbage (0xbb) into tile row-stride padding tails to verify StitchTileOutput
	// never leaks tile padding bytes into the reused full-frame runOut buffer.
	tileTransform := func(inBuf []byte) []byte {
		out := make([]byte, len(inBuf))
		activeBytes := tileW * 2
		for c := 0; c < C; c++ {
			for y := 0; y < tileH; y++ {
				rowOff := c*tilePlane + y*tileRS
				for b := 0; b < activeBytes; b++ {
					out[rowOff+b] = inBuf[rowOff+b] ^ 0x55
				}
				for b := activeBytes; b < tileRS; b++ {
					out[rowOff+b] = 0xbb
				}
			}
		}
		return out
	}

	expectedFull := func(in []byte) []byte {
		out := make([]byte, fullBytes)
		activeBytes := fullW * 2
		for c := 0; c < C; c++ {
			for y := 0; y < fullH; y++ {
				rowOff := c*fullPlane + y*fullRS
				for b := 0; b < activeBytes; b++ {
					out[rowOff+b] = in[rowOff+b] ^ 0x55
				}
			}
		}
		return out
	}

	inPrimary := buildInput(0x11)
	inAlt := buildInput(0x77)
	wantPrimary := expectedFull(inPrimary)
	wantAlt := expectedFull(inAlt)
	wantPrimarySHA := sha256.Sum256(wantPrimary)
	wantAltSHA := sha256.Sum256(wantAlt)

	compute := func(_ int, inBuf []byte, _ int) []byte {
		return tileTransform(inBuf)
	}

	for _, inPlace := range []bool{false, true} {
		modeName := "copy"
		if inPlace {
			modeName = "in-place"
		}
		t.Run(modeName, func(t *testing.T) {
			tr := newTiledMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, compute)

			// Warmup=2, Runs=4 => totalRuns=6, so the last iteration (r=5) runs AltInput and
			// overwrites the reused runOut buffer with alt pixels right before ExecuteTiled returns.
			// Verifying out == wantPrimary proves returned firstOutput never aliases runOut.
			out, rep, err := ExecuteTiled(tr, manifest, inPrimary, TiledExecOptions{
				Warmup:   2,
				Runs:     4,
				InPlace:  inPlace,
				AltInput: inAlt,
			})
			if err != nil {
				t.Fatalf("ExecuteTiled (%s): %v", modeName, err)
			}
			if !bytes.Equal(out, wantPrimary) {
				t.Fatalf("ExecuteTiled (%s) output mismatch or aliased reused runOut buffer", modeName)
			}
			assertPaddingZeroed(t, out, C, fullH, fullW, 0)
			if !rep.Repeatable || rep.Warmup != 2 || rep.Runs != 4 || len(rep.LatenciesMS) != 4 {
				t.Fatalf("unexpected report (%s): %+v", modeName, rep)
			}
			if rep.OutputSHA256 != hex.EncodeToString(wantPrimarySHA[:]) {
				t.Fatalf("primary SHA mismatch (%s): got %s, want %x", modeName, rep.OutputSHA256, wantPrimarySHA)
			}
			if rep.AltOutputSHA256 != hex.EncodeToString(wantAltSHA[:]) {
				t.Fatalf("alt SHA mismatch (%s): got %s, want %x", modeName, rep.AltOutputSHA256, wantAltSHA)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("resource lifecycle violation (%s): fds=%d mmaps=%d closedBeforeUnmap=%d",
					modeName, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}
		})
	}

	// Verify repeatability check catches a 1-byte flip on a later primary run and on a later alt run.
	t.Run("non_deterministic_primary", func(t *testing.T) {
		tr := newTiledMockTransport(map[string]MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
		}, func(_ int, inBuf []byte, call int) []byte {
			res := tileTransform(inBuf)
			if call == 6 { // r=2 bottom tile (second primary run)
				res[2*tileRS] ^= 0x01
			}
			return res
		})
		if _, _, err := ExecuteTiled(tr, manifest, inPrimary, TiledExecOptions{
			Warmup:   1,
			Runs:     4,
			InPlace:  true,
			AltInput: inAlt,
		}); err == nil || !strings.Contains(err.Error(), "non-deterministic output") {
			t.Fatalf("expected non-deterministic output error, got %v", err)
		}
	})

	t.Run("non_deterministic_alt", func(t *testing.T) {
		tr := newTiledMockTransport(map[string]MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
		}, func(_ int, inBuf []byte, call int) []byte {
			res := tileTransform(inBuf)
			if call == 8 { // r=3 bottom tile (second alt run)
				res[2*tileRS] ^= 0x04
			}
			return res
		})
		if _, _, err := ExecuteTiled(tr, manifest, inPrimary, TiledExecOptions{
			Warmup:   1,
			Runs:     4,
			InPlace:  true,
			AltInput: inAlt,
		}); err == nil || !strings.Contains(err.Error(), "non-deterministic alt-input") {
			t.Fatalf("expected non-deterministic alt-input error, got %v", err)
		}
	})
}
