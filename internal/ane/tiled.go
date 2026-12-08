package ane

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"syscall"
	"time"

	"github.com/aurora-silicon/vane/internal/ref"
)

// TileManifestVersion is the only supported 2D spatial tile manifest schema version.
const TileManifestVersion = 1

const (
	// TileRowAlign is the required ANE ABI v3 FP16 row-stride alignment in bytes.
	TileRowAlign = 64

	// TileBorderZero zero-fills out-of-bounds input halo pixels.
	TileBorderZero = "zero"
	// TileBorderEdge clamps out-of-bounds input halo coordinates to [0, dim-1].
	TileBorderEdge = "edge"
)

// TileTensorSpec describes a full-frame [1, C, H, W] FP16 strided surface.
// RowStride is optional and defaults to alignUp(W*2, 64).
type TileTensorSpec struct {
	Name      string `json:"name,omitempty"`
	C         int    `json:"c"`
	H         int    `json:"h"`
	W         int    `json:"w"`
	RowStride int    `json:"row_stride,omitempty"`
}

// TileProgramSpec describes one ABI v3 HWX tile program pre-loaded once on its own fd.
type TileProgramSpec struct {
	Name        string `json:"name"`
	HWX         string `json:"hwx"`
	SectionsDir string `json:"sections_dir,omitempty"`
	InH         int    `json:"in_h"`
	InW         int    `json:"in_w"`
	OutH        int    `json:"out_h"`
	OutW        int    `json:"out_w"`
}

// TileSpec describes one tile execution, its signed input halo window, output crop,
// and destination placement in the stitched full-frame output tensor.
type TileSpec struct {
	Name    string `json:"name,omitempty"`
	Program string `json:"program"`
	InY0    int    `json:"in_y0"`
	InX0    int    `json:"in_x0"`
	CropY   int    `json:"crop_y"`
	CropX   int    `json:"crop_x"`
	OutY0   int    `json:"out_y0"`
	OutX0   int    `json:"out_x0"`
	OutH    int    `json:"out_h"`
	OutW    int    `json:"out_w"`
}

// TileManifest describes a 2D spatially tiled ABI v3 HWX execution grid.
type TileManifest struct {
	Version    int               `json:"version"`
	Input      TileTensorSpec    `json:"input"`
	Output     TileTensorSpec    `json:"output"`
	BorderMode string            `json:"border_mode,omitempty"`
	Programs   []TileProgramSpec `json:"programs"`
	Tiles      []TileSpec        `json:"tiles"`
	BaseDir    string            `json:"-"`
}

// TiledExecOptions configures 2D spatially tiled execution and optional reference checking.
type TiledExecOptions struct {
	Device   string
	Runs     int
	Warmup   int
	InPlace  bool
	Pipeline bool   // Opt-in double-buffered CPU extract/stitch overlapped with ANE execution (when >= 2 tiles).
	AltInput []byte // Optional alternate full-frame input used on odd runs (r%2 == 1) when Runs >= 2.
	Expected []byte // Optional expected stitched full-frame output fp16 binary.
	Atol     float64
	Rtol     float64
	MaxULP   *int
}

// TileProgramReport summarizes one pre-loaded ABI v3 tile program's surface metadata.
type TileProgramReport struct {
	Name              string   `json:"name"`
	SurfaceCount      int      `json:"surface_count"`
	SurfaceSizes      []uint64 `json:"surface_sizes"`
	SurfaceDirections []uint32 `json:"surface_directions"`
}

// TileReport summarizes one spatial tile's coordinates and per-tile execution latency statistics.
type TileReport struct {
	Name        string    `json:"name"`
	Program     string    `json:"program"`
	InY0        int       `json:"in_y0"`
	InX0        int       `json:"in_x0"`
	CropY       int       `json:"crop_y"`
	CropX       int       `json:"crop_x"`
	OutY0       int       `json:"out_y0"`
	OutX0       int       `json:"out_x0"`
	OutH        int       `json:"out_h"`
	OutW        int       `json:"out_w"`
	LatenciesMS []float64 `json:"latencies_ms"`
	MinMS       float64   `json:"min_ms"`
	MedianMS    float64   `json:"median_ms"`
	P95MS       float64   `json:"p95_ms"`
	MeanMS      float64   `json:"mean_ms"`
}

// TiledReport summarizes 2D spatially tiled execution, per-tile and end-to-end latencies,
// repeatability, and optional reference comparison.
type TiledReport struct {
	Device          string                `json:"device"`
	ABIVersion      uint32                `json:"abi_version"`
	ChipFamily      uint32                `json:"chip_family"`
	Mode            string                `json:"mode"`
	Pipeline        bool                  `json:"pipeline,omitempty"`
	BorderMode      string                `json:"border_mode"`
	Runs            int                   `json:"runs"`
	Warmup          int                   `json:"warmup"`
	ProgramCount    int                   `json:"program_count"`
	TileCount       int                   `json:"tile_count"`
	Programs        []TileProgramReport   `json:"programs"`
	Tiles           []TileReport          `json:"tiles"`
	OutputSize      uint64                `json:"output_size"`
	OutputSHA256    string                `json:"output_sha256"`
	AltOutputSHA256 string                `json:"alt_output_sha256,omitempty"`
	LatenciesMS     []float64             `json:"latencies_ms"`
	MinMS           float64               `json:"min_ms"`
	MedianMS        float64               `json:"median_ms"`
	P95MS           float64               `json:"p95_ms"`
	MeanMS          float64               `json:"mean_ms"`
	Repeatable      bool                  `json:"repeatable"`
	Comparison      *ref.ComparisonResult `json:"comparison,omitempty"`
}

func alignUpInt(v, align int) (int, bool) {
	if align <= 0 || v < 0 {
		return 0, false
	}
	rem := v % align
	if rem == 0 {
		return v, true
	}
	add := align - rem
	if v > math.MaxInt-add {
		return 0, false
	}
	return v + add, true
}

func checkedSurfaceLayout(c, h, w, rowStride int) (rs, planeStride, totalBytes int, err error) {
	if c < 1 || h < 1 || w < 1 {
		return 0, 0, 0, fmt.Errorf("invalid tensor shape (c=%d, h=%d, w=%d): all dimensions must be >= 1", c, h, w)
	}
	if w > math.MaxInt/2 {
		return 0, 0, 0, fmt.Errorf("row byte width w=%d*2 overflows int", w)
	}
	minRow := w * 2
	if rowStride == 0 {
		var ok bool
		rs, ok = alignUpInt(minRow, TileRowAlign)
		if !ok {
			return 0, 0, 0, fmt.Errorf("aligned row_stride for w=%d overflows int", w)
		}
	} else {
		if rowStride < minRow {
			return 0, 0, 0, fmt.Errorf("row_stride %d < w*2 (%d)", rowStride, minRow)
		}
		if rowStride%TileRowAlign != 0 {
			return 0, 0, 0, fmt.Errorf("row_stride %d must be %d-byte aligned", rowStride, TileRowAlign)
		}
		rs = rowStride
	}
	if h > math.MaxInt/rs {
		return 0, 0, 0, fmt.Errorf("plane_stride h=%d * row_stride=%d overflows int", h, rs)
	}
	planeStride = h * rs
	if c > math.MaxInt/planeStride {
		return 0, 0, 0, fmt.Errorf("surface_bytes c=%d * plane_stride=%d overflows int", c, planeStride)
	}
	totalBytes = c * planeStride
	return rs, planeStride, totalBytes, nil
}

func normalizeBorderMode(mode string) (string, error) {
	switch mode {
	case "", TileBorderZero:
		return TileBorderZero, nil
	case TileBorderEdge:
		return TileBorderEdge, nil
	default:
		return "", fmt.Errorf("invalid border_mode %q (expected \"zero\" or \"edge\")", mode)
	}
}

func effectiveTileName(i int, tile TileSpec) string {
	if tile.Name != "" {
		return tile.Name
	}
	return fmt.Sprintf("tile_%d", i)
}

// ValidateTileManifest enforces schema, overflow-checked strides, program references,
// crop/placement bounds, and exact non-overlapping partition coverage of the output frame.
func ValidateTileManifest(m *TileManifest) error {
	if m == nil {
		return errors.New("nil TileManifest")
	}
	if m.Version != TileManifestVersion {
		return fmt.Errorf("tile manifest version %d unsupported (expected %d)", m.Version, TileManifestVersion)
	}
	if _, _, _, err := checkedSurfaceLayout(m.Input.C, m.Input.H, m.Input.W, m.Input.RowStride); err != nil {
		return fmt.Errorf("tile manifest input: %w", err)
	}
	if _, _, _, err := checkedSurfaceLayout(m.Output.C, m.Output.H, m.Output.W, m.Output.RowStride); err != nil {
		return fmt.Errorf("tile manifest output: %w", err)
	}
	if _, err := normalizeBorderMode(m.BorderMode); err != nil {
		return fmt.Errorf("tile manifest: %w", err)
	}
	if len(m.Programs) == 0 {
		return errors.New("tile manifest must declare at least 1 program")
	}
	if len(m.Tiles) == 0 {
		return errors.New("tile manifest must declare at least 1 tile")
	}

	progByName := make(map[string]int, len(m.Programs))
	for i, p := range m.Programs {
		if p.Name == "" {
			return fmt.Errorf("tile manifest programs[%d] missing program name", i)
		}
		if _, dup := progByName[p.Name]; dup {
			return fmt.Errorf("tile manifest duplicate program name %q", p.Name)
		}
		if p.HWX == "" {
			return fmt.Errorf("tile manifest program %q missing hwx path", p.Name)
		}
		if p.InH < 1 || p.InW < 1 {
			return fmt.Errorf("tile manifest program %q invalid input shape (%d, %d): must be >= 1", p.Name, p.InH, p.InW)
		}
		if p.OutH < 1 || p.OutW < 1 {
			return fmt.Errorf("tile manifest program %q invalid output shape (%d, %d): must be >= 1", p.Name, p.OutH, p.OutW)
		}
		if _, _, _, err := checkedSurfaceLayout(m.Input.C, p.InH, p.InW, 0); err != nil {
			return fmt.Errorf("tile manifest program %q input surface: %w", p.Name, err)
		}
		if _, _, _, err := checkedSurfaceLayout(m.Output.C, p.OutH, p.OutW, 0); err != nil {
			return fmt.Errorf("tile manifest program %q output surface: %w", p.Name, err)
		}
		progByName[p.Name] = i
	}

	var areaSumHi, areaSumLo uint64
	for i, t := range m.Tiles {
		tName := effectiveTileName(i, t)
		if t.Program == "" {
			return fmt.Errorf("tile manifest tile[%d] (%s) missing program reference", i, tName)
		}
		pIdx, ok := progByName[t.Program]
		if !ok {
			return fmt.Errorf("tile manifest tile[%d] (%s) references unknown program %q", i, tName, t.Program)
		}
		prog := m.Programs[pIdx]

		if t.InY0 > math.MaxInt-prog.InH {
			return fmt.Errorf("tile manifest tile[%d] (%s) in_y0 (%d) + prog.in_h (%d) overflows int", i, tName, t.InY0, prog.InH)
		}
		if t.InX0 > math.MaxInt-prog.InW {
			return fmt.Errorf("tile manifest tile[%d] (%s) in_x0 (%d) + prog.in_w (%d) overflows int", i, tName, t.InX0, prog.InW)
		}
		if t.CropY < 0 || t.CropX < 0 {
			return fmt.Errorf("tile manifest tile[%d] (%s) crop (%d, %d) must be non-negative", i, tName, t.CropY, t.CropX)
		}
		if t.OutH < 1 || t.OutW < 1 {
			return fmt.Errorf("tile manifest tile[%d] (%s) output size (%d, %d) must be >= 1", i, tName, t.OutH, t.OutW)
		}
		if t.OutH > prog.OutH || t.CropY > prog.OutH-t.OutH {
			return fmt.Errorf("tile manifest tile[%d] (%s) crop_y=%d + out_h=%d exceeds program %q out_h=%d",
				i, tName, t.CropY, t.OutH, prog.Name, prog.OutH)
		}
		if t.OutW > prog.OutW || t.CropX > prog.OutW-t.OutW {
			return fmt.Errorf("tile manifest tile[%d] (%s) crop_x=%d + out_w=%d exceeds program %q out_w=%d",
				i, tName, t.CropX, t.OutW, prog.Name, prog.OutW)
		}
		if t.OutY0 < 0 || t.OutX0 < 0 {
			return fmt.Errorf("tile manifest tile[%d] (%s) out origin (%d, %d) must be non-negative", i, tName, t.OutY0, t.OutX0)
		}
		if t.OutH > m.Output.H || t.OutY0 > m.Output.H-t.OutH {
			return fmt.Errorf("tile manifest tile[%d] (%s) out_y0=%d + out_h=%d exceeds output.h=%d",
				i, tName, t.OutY0, t.OutH, m.Output.H)
		}
		if t.OutW > m.Output.W || t.OutX0 > m.Output.W-t.OutW {
			return fmt.Errorf("tile manifest tile[%d] (%s) out_x0=%d + out_w=%d exceeds output.w=%d",
				i, tName, t.OutX0, t.OutW, m.Output.W)
		}

		tileHi, tileLo := bits.Mul64(uint64(t.OutH), uint64(t.OutW))
		var carry uint64
		areaSumLo, carry = bits.Add64(areaSumLo, tileLo, 0)
		areaSumHi, _ = bits.Add64(areaSumHi, tileHi, carry)
	}

	// Exact O(T^2) pairwise overlap check over output rectangles.
	for i := 0; i < len(m.Tiles); i++ {
		a := m.Tiles[i]
		ay1 := a.OutY0 + a.OutH
		ax1 := a.OutX0 + a.OutW
		for j := i + 1; j < len(m.Tiles); j++ {
			b := m.Tiles[j]
			by1 := b.OutY0 + b.OutH
			bx1 := b.OutX0 + b.OutW
			if a.OutY0 < by1 && b.OutY0 < ay1 && a.OutX0 < bx1 && b.OutX0 < ax1 {
				return fmt.Errorf("tile manifest tiles[%d] (%s) [%d:%d,%d:%d) and tiles[%d] (%s) [%d:%d,%d:%d) overlap",
					i, effectiveTileName(i, a), a.OutY0, ay1, a.OutX0, ax1,
					j, effectiveTileName(j, b), b.OutY0, by1, b.OutX0, bx1)
			}
		}
	}

	// Because every tile rect lies inside [0, output.H) x [0, output.W) and all tile rects are
	// pairwise disjoint, they partition the full output frame iff their total area equals H*W.
	fullHi, fullLo := bits.Mul64(uint64(m.Output.H), uint64(m.Output.W))
	if areaSumHi != fullHi || areaSumLo != fullLo {
		return fmt.Errorf("tile manifest tiles do not cover full output frame (%dx%d): covered area %d != expected area %d (gap detected)",
			m.Output.H, m.Output.W, areaSumLo, fullLo)
	}

	return nil
}

// ParseTileManifest decodes a strict JSON tile manifest, records baseDir for resolving
// relative HWX/sections paths, and validates all fields and tile partition invariants.
func ParseTileManifest(data []byte, baseDir string) (*TileManifest, error) {
	var m TileManifest
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&m); err != nil {
		return nil, fmt.Errorf("parse tile manifest: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, errors.New("parse tile manifest: trailing data after JSON object")
	}
	m.BaseDir = baseDir
	if err := ValidateTileManifest(&m); err != nil {
		return nil, err
	}
	return &m, nil
}

// LoadTileManifest reads and parses a 2D spatial tile manifest JSON file from disk.
func LoadTileManifest(path string) (*TileManifest, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseTileManifest(raw, filepath.Dir(path))
}

const tileParallelThresholdBytes = 256 * 1024

type extractTileParams struct {
	fullPlane   int
	tilePlane   int
	fullRS      int
	tileRS      int
	inY0        int
	inX0        int
	inH         int
	inW         int
	progInH     int
	progInW     int
	activeBytes int
	padBytes    int
	leftPad     int
	txAfterMid  int
	midCount    int
	sxStart     int
	interiorX   bool
	mode        string
}

func extractTileChannels(fullInput, dst []byte, p extractTileParams, cStart, cEnd int) {
	for c := cStart; c < cEnd; c++ {
		srcPlaneOff := c * p.fullPlane
		dstPlaneOff := c * p.tilePlane
		for ty := 0; ty < p.progInH; ty++ {
			sy := p.inY0 + ty
			dstRow := dst[dstPlaneOff+ty*p.tileRS : dstPlaneOff+(ty+1)*p.tileRS]

			if sy < 0 || sy >= p.inH {
				if p.mode == TileBorderZero {
					clear(dstRow)
					continue
				}
				if sy < 0 {
					sy = 0
				} else {
					sy = p.inH - 1
				}
			}

			srcRow := fullInput[srcPlaneOff+sy*p.fullRS : srcPlaneOff+(sy+1)*p.fullRS]
			if p.interiorX {
				srcOff := p.inX0 * 2
				copy(dstRow[:p.activeBytes], srcRow[srcOff:srcOff+p.activeBytes])
				if p.padBytes > 0 {
					clear(dstRow[p.activeBytes:])
				}
				continue
			}

			// Left overhang [0, leftPad)
			if p.leftPad > 0 {
				if p.mode == TileBorderZero {
					clear(dstRow[:p.leftPad*2])
				} else {
					b0, b1 := srcRow[0], srcRow[1]
					for tx := 0; tx < p.leftPad; tx++ {
						dstRow[tx*2] = b0
						dstRow[tx*2+1] = b1
					}
				}
			}

			// Interior contiguous overlap [leftPad, txAfterMid)
			if p.midCount > 0 {
				copy(dstRow[p.leftPad*2:p.txAfterMid*2], srcRow[p.sxStart*2:(p.sxStart+p.midCount)*2])
			}

			// Right overhang [txAfterMid, prog.InW)
			if p.txAfterMid < p.progInW {
				if p.mode == TileBorderZero {
					clear(dstRow[p.txAfterMid*2 : p.activeBytes])
				} else {
					lastOff := (p.inW - 1) * 2
					b0, b1 := srcRow[lastOff], srcRow[lastOff+1]
					for tx := p.txAfterMid; tx < p.progInW; tx++ {
						dstRow[tx*2] = b0
						dstRow[tx*2+1] = b1
					}
				}
			}

			// Zero 64-byte row-stride padding bytes so stale bytes never leak into ANE.
			if p.padBytes > 0 {
				clear(dstRow[p.activeBytes:])
			}
		}
	}
}

func stitchTileChannels(
	tileOut, fullOut []byte,
	tilePlane, fullPlane, tileRS, fullRS int,
	cropY, outY0, outH, srcXOff, dstXOff, rowCopyBytes int,
	cStart, cEnd int,
) {
	for c := cStart; c < cEnd; c++ {
		srcPlaneOff := c * tilePlane
		dstPlaneOff := c * fullPlane
		for dy := 0; dy < outH; dy++ {
			srcOff := srcPlaneOff + (cropY+dy)*tileRS + srcXOff
			dstOff := dstPlaneOff + (outY0+dy)*fullRS + dstXOff
			copy(fullOut[dstOff:dstOff+rowCopyBytes], tileOut[srcOff:srcOff+rowCopyBytes])
		}
	}
}

// ExtractTileInput extracts one tile's 64-byte row-aligned FP16 input surface from a full-frame
// [1, C, H, W] FP16 surface into dst, applying borderMode ("zero" or "edge") for halo coordinates
// extending outside [0, inSpec.H) x [0, inSpec.W) and zeroing all 64-byte row-stride padding bytes.
func ExtractTileInput(
	fullInput []byte,
	tile TileSpec,
	prog TileProgramSpec,
	inSpec TileTensorSpec,
	borderMode string,
	dst []byte,
) error {
	mode, err := normalizeBorderMode(borderMode)
	if err != nil {
		return err
	}
	fullRS, fullPlane, fullBytes, err := checkedSurfaceLayout(inSpec.C, inSpec.H, inSpec.W, inSpec.RowStride)
	if err != nil {
		return fmt.Errorf("full input layout: %w", err)
	}
	tileRS, tilePlane, tileBytes, err := checkedSurfaceLayout(inSpec.C, prog.InH, prog.InW, 0)
	if err != nil {
		return fmt.Errorf("tile input layout: %w", err)
	}
	if len(fullInput) != fullBytes {
		return fmt.Errorf("full input size %d != expected %d", len(fullInput), fullBytes)
	}
	if len(dst) != tileBytes {
		return fmt.Errorf("tile input destination size %d != expected %d", len(dst), tileBytes)
	}
	if tile.InY0 > math.MaxInt-prog.InH {
		return fmt.Errorf("in_y0 (%d) + prog.in_h (%d) overflows int", tile.InY0, prog.InH)
	}
	if tile.InX0 > math.MaxInt-prog.InW {
		return fmt.Errorf("in_x0 (%d) + prog.in_w (%d) overflows int", tile.InX0, prog.InW)
	}

	activeBytes := prog.InW * 2
	padBytes := tileRS - activeBytes
	interiorX := tile.InX0 >= 0 && tile.InX0 <= inSpec.W-prog.InW

	// Precompute horizontal span partition for non-interior rows.
	var leftPad, txAfterMid, midCount, sxStart int
	if !interiorX {
		if tile.InX0 < 0 {
			if tile.InX0 <= -prog.InW {
				leftPad = prog.InW
			} else {
				leftPad = -tile.InX0
			}
		}
		sxStart = tile.InX0 + leftPad
		if leftPad < prog.InW && sxStart < inSpec.W {
			availSrc := inSpec.W - sxStart
			availDst := prog.InW - leftPad
			midCount = availSrc
			if availDst < midCount {
				midCount = availDst
			}
		}
		txAfterMid = leftPad + midCount
	}

	params := extractTileParams{
		fullPlane:   fullPlane,
		tilePlane:   tilePlane,
		fullRS:      fullRS,
		tileRS:      tileRS,
		inY0:        tile.InY0,
		inX0:        tile.InX0,
		inH:         inSpec.H,
		inW:         inSpec.W,
		progInH:     prog.InH,
		progInW:     prog.InW,
		activeBytes: activeBytes,
		padBytes:    padBytes,
		leftPad:     leftPad,
		txAfterMid:  txAfterMid,
		midCount:    midCount,
		sxStart:     sxStart,
		interiorX:   interiorX,
		mode:        mode,
	}

	if inSpec.C >= 2 && tileBytes >= tileParallelThresholdBytes && !slicesOverlap(fullInput, dst) {
		if workers := min(runtime.GOMAXPROCS(0), inSpec.C, maxParallelWorkers); workers > 1 {
			base := inSpec.C / workers
			rem := inSpec.C % workers
			firstEnd := base
			if rem > 0 {
				firstEnd++
			}
			var wg sync.WaitGroup
			wg.Add(workers - 1)
			cStart := firstEnd
			for w := 1; w < workers; w++ {
				cEnd := cStart + base
				if w < rem {
					cEnd++
				}
				go func(s, e int) {
					defer wg.Done()
					extractTileChannels(fullInput, dst, params, s, e)
				}(cStart, cEnd)
				cStart = cEnd
			}
			extractTileChannels(fullInput, dst, params, 0, firstEnd)
			wg.Wait()
			return nil
		}
	}

	extractTileChannels(fullInput, dst, params, 0, inSpec.C)
	return nil
}

// StitchTileOutput copies the valid cropped region [crop_y:crop_y+out_h, crop_x:crop_x+out_w]
// from a tile's 64-byte row-aligned FP16 output surface into [out_y0:out_y0+out_h, out_x0:out_x0+out_w]
// of the full-frame [1, C, H, W] FP16 output surface fullOut.
func StitchTileOutput(
	tileOut []byte,
	tile TileSpec,
	prog TileProgramSpec,
	outSpec TileTensorSpec,
	fullOut []byte,
) error {
	tileRS, tilePlane, tileBytes, err := checkedSurfaceLayout(outSpec.C, prog.OutH, prog.OutW, 0)
	if err != nil {
		return fmt.Errorf("tile output layout: %w", err)
	}
	fullRS, fullPlane, fullBytes, err := checkedSurfaceLayout(outSpec.C, outSpec.H, outSpec.W, outSpec.RowStride)
	if err != nil {
		return fmt.Errorf("full output layout: %w", err)
	}
	if len(tileOut) != tileBytes {
		return fmt.Errorf("tile output size %d != expected %d", len(tileOut), tileBytes)
	}
	if len(fullOut) != fullBytes {
		return fmt.Errorf("full output size %d != expected %d", len(fullOut), fullBytes)
	}
	if tile.CropY < 0 || tile.CropX < 0 || tile.OutH < 1 || tile.OutW < 1 {
		return fmt.Errorf("invalid tile crop=(%d,%d) size=(%d,%d)", tile.CropY, tile.CropX, tile.OutH, tile.OutW)
	}
	if tile.OutH > prog.OutH || tile.CropY > prog.OutH-tile.OutH || tile.OutW > prog.OutW || tile.CropX > prog.OutW-tile.OutW {
		return fmt.Errorf("tile crop [%d:%d,%d:%d) out of bounds for program output (%d,%d)",
			tile.CropY, tile.CropY+tile.OutH, tile.CropX, tile.CropX+tile.OutW, prog.OutH, prog.OutW)
	}
	if tile.OutY0 < 0 || tile.OutX0 < 0 || tile.OutH > outSpec.H || tile.OutY0 > outSpec.H-tile.OutH || tile.OutW > outSpec.W || tile.OutX0 > outSpec.W-tile.OutW {
		return fmt.Errorf("tile destination [%d:%d,%d:%d) out of bounds for full output (%d,%d)",
			tile.OutY0, tile.OutY0+tile.OutH, tile.OutX0, tile.OutX0+tile.OutW, outSpec.H, outSpec.W)
	}

	rowCopyBytes := tile.OutW * 2
	srcXOff := tile.CropX * 2
	dstXOff := tile.OutX0 * 2
	workBytes := rowCopyBytes * tile.OutH * outSpec.C

	if outSpec.C >= 2 && workBytes >= tileParallelThresholdBytes && !slicesOverlap(tileOut, fullOut) {
		if workers := min(runtime.GOMAXPROCS(0), outSpec.C, maxParallelWorkers); workers > 1 {
			base := outSpec.C / workers
			rem := outSpec.C % workers
			firstEnd := base
			if rem > 0 {
				firstEnd++
			}
			var wg sync.WaitGroup
			wg.Add(workers - 1)
			cStart := firstEnd
			for w := 1; w < workers; w++ {
				cEnd := cStart + base
				if w < rem {
					cEnd++
				}
				go func(s, e int) {
					defer wg.Done()
					stitchTileChannels(tileOut, fullOut, tilePlane, fullPlane, tileRS, fullRS, tile.CropY, tile.OutY0, tile.OutH, srcXOff, dstXOff, rowCopyBytes, s, e)
				}(cStart, cEnd)
				cStart = cEnd
			}
			stitchTileChannels(tileOut, fullOut, tilePlane, fullPlane, tileRS, fullRS, tile.CropY, tile.OutY0, tile.OutH, srcXOff, dstXOff, rowCopyBytes, 0, firstEnd)
			wg.Wait()
			return nil
		}
	}

	stitchTileChannels(tileOut, fullOut, tilePlane, fullPlane, tileRS, fullRS, tile.CropY, tile.OutY0, tile.OutH, srcXOff, dstXOff, rowCopyBytes, 0, outSpec.C)
	return nil
}

// Package-internal seams defaulting to ExtractTileInput / StitchTileOutput so
// unit tests in package ane can deterministically inject extract/stitch errors
// without data races.
var (
	tiledExtractTileInput = ExtractTileInput
	tiledStitchTileOutput = StitchTileOutput
)

func poisonOutputSurface(buf []byte) {
	for j := range buf {
		buf[j] = 0xff
	}
}

// ExecuteTiled pre-loads every unique ABI v3 HWX tile program once onto its own /dev/accel
// file descriptor (or two double-buffered slots for programs used by adjacent tiles when
// opts.Pipeline is enabled and len(manifest.Tiles) >= 2) and executes the validated 2D spatial
// tile grid for opts.Warmup warmup runs followed by opts.Runs timed runs in copy or --in-place
// mmap mode.
func ExecuteTiled(
	tr Transport,
	manifest *TileManifest,
	input []byte,
	opts TiledExecOptions,
) ([]byte, TiledReport, error) {
	if tr == nil {
		return nil, TiledReport{}, errors.New("nil Transport")
	}
	if err := ValidateTileManifest(manifest); err != nil {
		return nil, TiledReport{}, err
	}

	runs := opts.Runs
	if runs < 0 {
		return nil, TiledReport{}, fmt.Errorf("--runs must be >= 1, got %d", runs)
	}
	if runs == 0 {
		runs = 1
	}
	warmup := opts.Warmup
	if warmup < 0 {
		return nil, TiledReport{}, fmt.Errorf("--warmup must be >= 0, got %d", warmup)
	}
	if warmup > math.MaxInt-runs {
		return nil, TiledReport{}, fmt.Errorf("warmup (%d) + runs (%d) overflows int", warmup, runs)
	}
	totalRuns := warmup + runs

	borderMode, err := normalizeBorderMode(manifest.BorderMode)
	if err != nil {
		return nil, TiledReport{}, err
	}
	_, _, fullInBytes, err := checkedSurfaceLayout(manifest.Input.C, manifest.Input.H, manifest.Input.W, manifest.Input.RowStride)
	if err != nil {
		return nil, TiledReport{}, err
	}
	_, _, fullOutBytes, err := checkedSurfaceLayout(manifest.Output.C, manifest.Output.H, manifest.Output.W, manifest.Output.RowStride)
	if err != nil {
		return nil, TiledReport{}, err
	}

	var resolvedInput []byte
	if input == nil {
		resolvedInput = make([]byte, fullInBytes)
	} else {
		if len(input) != fullInBytes {
			return nil, TiledReport{}, fmt.Errorf("input size mismatch: got %d, expected %d", len(input), fullInBytes)
		}
		resolvedInput = input
	}

	var resolvedAltInput []byte
	if opts.AltInput != nil {
		if runs < 2 {
			return nil, TiledReport{}, fmt.Errorf("--alt-input requires --runs >= 2, got %d", runs)
		}
		if len(opts.AltInput) != fullInBytes {
			return nil, TiledReport{}, fmt.Errorf("alt-input size mismatch: got %d, expected %d", len(opts.AltInput), fullInBytes)
		}
		resolvedAltInput = opts.AltInput
	}

	// Phase 1: Host-side HWX/section loading and chip consistency validation before opening any fd.
	type preparedProgram struct {
		spec     TileProgramSpec
		hwxBytes []byte
		sections map[uint32][]byte
		inBytes  int
		outBytes int
	}
	prepared := make([]preparedProgram, len(manifest.Programs))
	progByName := make(map[string]int, len(manifest.Programs))
	var expectedChip uint32
	for i, ps := range manifest.Programs {
		progByName[ps.Name] = i
		_, _, inBytes, err := checkedSurfaceLayout(manifest.Input.C, ps.InH, ps.InW, 0)
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("program %q input layout: %w", ps.Name, err)
		}
		_, _, outBytes, err := checkedSurfaceLayout(manifest.Output.C, ps.OutH, ps.OutW, 0)
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("program %q output layout: %w", ps.Name, err)
		}

		hwxPath := resolveChainPath(manifest.BaseDir, ps.HWX)
		hwxBytes, err := os.ReadFile(hwxPath)
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("program %q read HWX %q: %w", ps.Name, hwxPath, err)
		}
		chip, err := ExpectedChipFromHWX(hwxBytes)
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("program %q (%s): %w", ps.Name, hwxPath, err)
		}
		if i == 0 {
			expectedChip = chip
		} else if chip != expectedChip {
			return nil, TiledReport{}, fmt.Errorf("mixed chip families in tile manifest: program %q targets H%d, expected H%d (from program %q)",
				ps.Name, chip, expectedChip, manifest.Programs[0].Name)
		}

		var sections map[uint32][]byte
		if ps.SectionsDir != "" {
			secDir := resolveChainPath(manifest.BaseDir, ps.SectionsDir)
			sections, err = LoadSectionsFromDir(secDir)
		} else {
			sections, err = BuildSectionsFromHWX(hwxBytes)
		}
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("program %q load/build sections: %w", ps.Name, err)
		}

		prepared[i] = preparedProgram{
			spec:     ps,
			hwxBytes: hwxBytes,
			sections: sections,
			inBytes:  inBytes,
			outBytes: outBytes,
		}
	}

	tileProgIdx := make([]int, len(manifest.Tiles))
	for ti, tile := range manifest.Tiles {
		tileProgIdx[ti] = progByName[tile.Program]
	}
	// A program only needs 2 double-buffered slots when adjacent tiles execute it
	// back-to-back. When no two consecutive tiles share a program p, slot(ti) is
	// strictly disjoint from both slot(ti-1) and slot(ti+1) with a single slot
	// (and any ti-1/ti+1 reuse of another program q is serialized inside the single
	// background goroutine: stitch(ti-1) completes before extract/poison(ti+1)).
	progHasAdjacentUse := make([]bool, len(prepared))
	for ti := 0; ti+1 < len(tileProgIdx); ti++ {
		if tileProgIdx[ti] == tileProgIdx[ti+1] {
			progHasAdjacentUse[tileProgIdx[ti]] = true
		}
	}

	pipelineActive := opts.Pipeline && len(manifest.Tiles) >= 2
	progSlotCount := make([]int, len(prepared))
	totalSlots := 0
	for i := range prepared {
		if pipelineActive && progHasAdjacentUse[i] {
			progSlotCount[i] = 2
		} else {
			progSlotCount[i] = 1
		}
		totalSlots += progSlotCount[i]
	}

	tileSlotIdx := make([]int, len(manifest.Tiles))
	if pipelineActive {
		progOcc := make([]int, len(prepared))
		for ti, pIdx := range tileProgIdx {
			if progSlotCount[pIdx] > 1 {
				tileSlotIdx[ti] = progOcc[pIdx] % progSlotCount[pIdx]
				progOcc[pIdx]++
			}
		}
	}

	// Phase 2: Open /dev/accel fds and pre-load all HWX program slots up front.
	// Defer closing fds in LIFO order so cleanup is guaranteed on all paths.
	openedFDs := make([]int, 0, totalSlots)
	defer func() {
		for i := len(openedFDs) - 1; i >= 0; i-- {
			_ = tr.Close(openedFDs[i])
		}
	}()

	type runtimeSlot struct {
		fd           int
		loaded       LoadedProgram
		inIdx        int
		outIdx       int
		surfaceViews [][]byte
	}
	type runtimeProgram struct {
		spec  TileProgramSpec
		slots []runtimeSlot
	}
	programs := make([]runtimeProgram, len(prepared))
	var firstCaps DeviceCaps
	targetDevice := opts.Device

	for i, pp := range prepared {
		slots := make([]runtimeSlot, progSlotCount[i])
		for slotIdx := 0; slotIdx < progSlotCount[i]; slotIdx++ {
			fd, caps, err := DiscoverDevice(tr, targetDevice, expectedChip)
			if err != nil {
				if i == 0 && slotIdx == 0 && errors.Is(err, ErrNoMatchingDevice) {
					return nil, TiledReport{}, err
				}
				if errors.Is(err, ErrNoMatchingDevice) {
					return nil, TiledReport{}, fmt.Errorf("program %q discover/open device %q: %s", pp.spec.Name, targetDevice, err.Error())
				}
				return nil, TiledReport{}, fmt.Errorf("program %q discover/open device: %w", pp.spec.Name, err)
			}
			openedFDs = append(openedFDs, fd)
			if i == 0 && slotIdx == 0 {
				firstCaps = caps
				targetDevice = caps.Path
			}

			loaded, err := LoadProgram(tr, fd, pp.hwxBytes, pp.sections)
			if err != nil {
				return nil, TiledReport{}, fmt.Errorf("program %q load program: %w", pp.spec.Name, err)
			}

			inIdx, outIdx := -1, -1
			inCount, outCount := 0, 0
			for sIdx, dir := range loaded.SurfaceDirections {
				if loaded.SurfaceSizes[sIdx] > uint64(math.MaxInt) {
					return nil, TiledReport{}, fmt.Errorf("program %q surface %d size %d overflows int", pp.spec.Name, sIdx, loaded.SurfaceSizes[sIdx])
				}
				switch dir {
				case 1:
					inIdx = sIdx
					inCount++
				case 2:
					outIdx = sIdx
					outCount++
				default:
					return nil, TiledReport{}, fmt.Errorf("program %q surface %d invalid direction %d", pp.spec.Name, sIdx, dir)
				}
			}
			if inCount != 1 || outCount != 1 || loaded.SurfaceCount != 2 {
				return nil, TiledReport{}, fmt.Errorf("program %q must have exactly 1 input surface and 1 output surface, got %d inputs and %d outputs",
					pp.spec.Name, inCount, outCount)
			}
			if loaded.SurfaceSizes[inIdx] != uint64(pp.inBytes) {
				return nil, TiledReport{}, fmt.Errorf("program %q input surface size %d != expected %d (c=%d, in_h=%d, in_w=%d)",
					pp.spec.Name, loaded.SurfaceSizes[inIdx], pp.inBytes, manifest.Input.C, pp.spec.InH, pp.spec.InW)
			}
			if loaded.SurfaceSizes[outIdx] != uint64(pp.outBytes) {
				return nil, TiledReport{}, fmt.Errorf("program %q output surface size %d != expected %d (c=%d, out_h=%d, out_w=%d)",
					pp.spec.Name, loaded.SurfaceSizes[outIdx], pp.outBytes, manifest.Output.C, pp.spec.OutH, pp.spec.OutW)
			}

			slots[slotIdx] = runtimeSlot{
				fd:           fd,
				loaded:       loaded,
				inIdx:        inIdx,
				outIdx:       outIdx,
				surfaceViews: make([][]byte, loaded.SurfaceCount),
			}
		}
		programs[i] = runtimeProgram{
			spec:  pp.spec,
			slots: slots,
		}
	}

	// Phase 3: Prepare per-slot surface buffers (mmap in-place or heap copy buffers).
	// Registered AFTER openedFDs defer so LIFO executes all Munmap calls before any Close call.
	var mappings [][]byte
	defer func() {
		for i := len(mappings) - 1; i >= 0; i-- {
			_ = tr.Munmap(mappings[i])
		}
	}()

	// Hoist the pipeline worker WaitGroup and register defer bgWG.Wait() AFTER
	// the mappings defer so LIFO unwind order is always bgWG.Wait() -> Munmap -> Close,
	// even if tr.H16Exec panics while the background goroutine is in flight.
	var bgWG sync.WaitGroup
	defer bgWG.Wait()

	mode := "copy"
	if opts.InPlace {
		mode = "in-place"
		psize := tr.PageSize()
		if psize != PageSize16K {
			return nil, TiledReport{}, fmt.Errorf("--in-place requires 16 KiB host page size (%d), got %d", PageSize16K, psize)
		}
		for i := range programs {
			prog := &programs[i]
			for slotIdx := range prog.slots {
				slot := &prog.slots[slotIdx]
				for sIdx := 0; sIdx < slot.loaded.SurfaceCount; sIdx++ {
					sz := slot.loaded.SurfaceSizes[sIdx]
					mapLen, ok := alignUpU64(sz, PageSize16K)
					if !ok || mapLen > uint64(math.MaxInt) {
						return nil, TiledReport{}, fmt.Errorf("program %q surface %d mmap size %d overflows int", prog.spec.Name, sIdx, sz)
					}
					prot := syscall.PROT_READ
					if slot.loaded.SurfaceDirections[sIdx] == 1 {
						prot = syscall.PROT_READ | syscall.PROT_WRITE
					}
					mm, err := tr.Mmap(slot.fd, MmapOffset(sIdx), int(mapLen), prot, syscall.MAP_SHARED)
					if err != nil {
						return nil, TiledReport{}, fmt.Errorf("program %q mmap surface %d: %w", prog.spec.Name, sIdx, err)
					}
					mappings = append(mappings, mm)
					slot.surfaceViews[sIdx] = mm[:int(sz)]
				}
			}
		}
	} else {
		for i := range programs {
			prog := &programs[i]
			for slotIdx := range prog.slots {
				slot := &prog.slots[slotIdx]
				for sIdx := 0; sIdx < slot.loaded.SurfaceCount; sIdx++ {
					slot.surfaceViews[sIdx] = make([]byte, int(slot.loaded.SurfaceSizes[sIdx]))
				}
			}
		}
	}

	// Phase 4: Execute warmup + timed runs with per-tile and end-to-end latency tracking
	// and byte-exact repeatability checks over the stitched full-frame output.
	fullLatencies := make([]float64, 0, runs)
	tileLatencies := make([][]float64, len(manifest.Tiles))
	for ti := range manifest.Tiles {
		tileLatencies[ti] = make([]float64, 0, runs)
	}

	// Pre-allocate one reusable full-frame output buffer before the run loop so
	// large outputs avoid per-run heap allocations and OS page faults inside the
	// timed run window.
	//
	// Padding invariant: ValidateTileManifest enforces that manifest.Tiles form an
	// exact non-overlapping partition of [0, Output.H) x [0, Output.W), so every
	// active pixel byte is overwritten on every run by StitchTileOutput. When the
	// output width is not 64B-aligned (fullRS > Output.W*2), row-stride padding
	// tail bytes are zero-initialized once here and never written by
	// StitchTileOutput, so they remain deterministically zero across all runs.
	// First-run snapshots (firstOutput / firstAltOutput) are copied into freshly
	// allocated slices so they never alias runOut on subsequent runs or in the
	// returned slice.
	runOut := make([]byte, fullOutBytes)
	var firstOutput []byte
	var firstAltOutput []byte
	numTiles := len(manifest.Tiles)

	for r := 0; r < totalRuns; r++ {
		isAlt := resolvedAltInput != nil && (r%2 == 1)
		curInput := resolvedInput
		if isAlt {
			curInput = resolvedAltInput
		}

		runT0 := time.Now()
		if !pipelineActive {
			for ti, tile := range manifest.Tiles {
				prog := &programs[tileProgIdx[ti]]
				slot := &prog.slots[0]
				if err := tiledExtractTileInput(curInput, tile, prog.spec, manifest.Input, borderMode, slot.surfaceViews[slot.inIdx]); err != nil {
					return nil, TiledReport{}, fmt.Errorf("tile[%d] (%s) extract input: %w", ti, effectiveTileName(ti, tile), err)
				}

				if !opts.InPlace {
					poisonOutputSurface(slot.surfaceViews[slot.outIdx])
				}

				tileT0 := time.Now()
				var execErr error
				if opts.InPlace {
					execErr = tr.H16Exec(slot.fd, nil, slot.loaded.SurfaceCount, true)
				} else {
					execErr = tr.H16Exec(slot.fd, slot.surfaceViews, slot.loaded.SurfaceCount, false)
				}
				tileDT := float64(time.Since(tileT0).Nanoseconds()) / 1e6
				if execErr != nil {
					return nil, TiledReport{}, fmt.Errorf("tile[%d] (%s) program %q DRM_IOCTL_ANE_H16_EXEC (%s run %d): %w",
						ti, effectiveTileName(ti, tile), prog.spec.Name, mode, r+1, execErr)
				}
				if r >= warmup {
					tileLatencies[ti] = append(tileLatencies[ti], tileDT)
				}

				if err := tiledStitchTileOutput(slot.surfaceViews[slot.outIdx], tile, prog.spec, manifest.Output, runOut); err != nil {
					return nil, TiledReport{}, fmt.Errorf("tile[%d] (%s) stitch output: %w", ti, effectiveTileName(ti, tile), err)
				}
			}
		} else {
			// Double-buffered CPU/ANE pipeline:
			//   Pre-loop: extract tile 0 (+ poison tile 0 output in copy mode).
			//   Iteration ti: concurrently execute tile ti on ANE (slot(ti)) while one
			//   background goroutine stitches tile ti-1 from slot(ti-1) THEN extracts
			//   (+ poisons) tile ti+1 into slot(ti+1). Because slot(ti) is guaranteed
			//   disjoint from both slot(ti-1) and slot(ti+1), and stitch(ti-1) finishes
			//   strictly before extract/poison(ti+1), there are zero buffer races even
			//   when slot(ti-1) == slot(ti+1).
			//   Post-loop: stitch final tile N-1.
			firstTile := manifest.Tiles[0]
			firstProg := &programs[tileProgIdx[0]]
			firstSlot := &firstProg.slots[tileSlotIdx[0]]
			if err := tiledExtractTileInput(curInput, firstTile, firstProg.spec, manifest.Input, borderMode, firstSlot.surfaceViews[firstSlot.inIdx]); err != nil {
				return nil, TiledReport{}, fmt.Errorf("tile[0] (%s) extract input: %w", effectiveTileName(0, firstTile), err)
			}
			if !opts.InPlace {
				poisonOutputSurface(firstSlot.surfaceViews[firstSlot.outIdx])
			}

			for ti, tile := range manifest.Tiles {
				prog := &programs[tileProgIdx[ti]]
				slot := &prog.slots[tileSlotIdx[ti]]

				var bgErr error
				if ti > 0 || ti+1 < numTiles {
					bgWG.Add(1)
					go func(prevIdx, nextIdx int) {
						defer bgWG.Done()
						if prevIdx >= 0 {
							prevTile := manifest.Tiles[prevIdx]
							prevProg := &programs[tileProgIdx[prevIdx]]
							prevSlot := &prevProg.slots[tileSlotIdx[prevIdx]]
							if err := tiledStitchTileOutput(prevSlot.surfaceViews[prevSlot.outIdx], prevTile, prevProg.spec, manifest.Output, runOut); err != nil {
								bgErr = fmt.Errorf("tile[%d] (%s) stitch output: %w", prevIdx, effectiveTileName(prevIdx, prevTile), err)
								return
							}
						}
						if nextIdx < numTiles {
							nextTile := manifest.Tiles[nextIdx]
							nextProg := &programs[tileProgIdx[nextIdx]]
							nextSlot := &nextProg.slots[tileSlotIdx[nextIdx]]
							if err := tiledExtractTileInput(curInput, nextTile, nextProg.spec, manifest.Input, borderMode, nextSlot.surfaceViews[nextSlot.inIdx]); err != nil {
								bgErr = fmt.Errorf("tile[%d] (%s) extract input: %w", nextIdx, effectiveTileName(nextIdx, nextTile), err)
								return
							}
							if !opts.InPlace {
								poisonOutputSurface(nextSlot.surfaceViews[nextSlot.outIdx])
							}
						}
					}(ti-1, ti+1)
				}

				tileT0 := time.Now()
				var execErr error
				if opts.InPlace {
					execErr = tr.H16Exec(slot.fd, nil, slot.loaded.SurfaceCount, true)
				} else {
					execErr = tr.H16Exec(slot.fd, slot.surfaceViews, slot.loaded.SurfaceCount, false)
				}
				tileDT := float64(time.Since(tileT0).Nanoseconds()) / 1e6

				// Always join the background goroutine before returning so deferred
				// Munmap/Close calls never race with active extract/stitch slices.
				bgWG.Wait()
				if execErr != nil {
					return nil, TiledReport{}, fmt.Errorf("tile[%d] (%s) program %q DRM_IOCTL_ANE_H16_EXEC (%s run %d): %w",
						ti, effectiveTileName(ti, tile), prog.spec.Name, mode, r+1, execErr)
				}
				if bgErr != nil {
					return nil, TiledReport{}, bgErr
				}
				if r >= warmup {
					tileLatencies[ti] = append(tileLatencies[ti], tileDT)
				}
			}

			lastIdx := numTiles - 1
			lastTile := manifest.Tiles[lastIdx]
			lastProg := &programs[tileProgIdx[lastIdx]]
			lastSlot := &lastProg.slots[tileSlotIdx[lastIdx]]
			if err := tiledStitchTileOutput(lastSlot.surfaceViews[lastSlot.outIdx], lastTile, lastProg.spec, manifest.Output, runOut); err != nil {
				return nil, TiledReport{}, fmt.Errorf("tile[%d] (%s) stitch output: %w", lastIdx, effectiveTileName(lastIdx, lastTile), err)
			}
		}
		runDT := float64(time.Since(runT0).Nanoseconds()) / 1e6
		if r >= warmup {
			fullLatencies = append(fullLatencies, runDT)
		}

		if isAlt {
			if firstAltOutput == nil {
				firstAltOutput = make([]byte, fullOutBytes)
				parallelCopy(firstAltOutput, runOut)
			} else if !bytes.Equal(runOut, firstAltOutput) {
				s1 := sha256.Sum256(firstAltOutput)
				s2 := sha256.Sum256(runOut)
				return nil, TiledReport{}, fmt.Errorf("non-deterministic alt-input output on run %d: sha256 %s != first alt run sha256 %s",
					r+1, hex.EncodeToString(s2[:]), hex.EncodeToString(s1[:]))
			}
		} else {
			if firstOutput == nil {
				firstOutput = make([]byte, fullOutBytes)
				parallelCopy(firstOutput, runOut)
			} else if !bytes.Equal(runOut, firstOutput) {
				s1 := sha256.Sum256(firstOutput)
				s2 := sha256.Sum256(runOut)
				return nil, TiledReport{}, fmt.Errorf("non-deterministic output on run %d: sha256 %s != run 1 sha256 %s",
					r+1, hex.EncodeToString(s2[:]), hex.EncodeToString(s1[:]))
			}
		}
	}

	// Phase 5: Compute latency stats, SHA-256 digests, and optional reference comparison.
	minMS, medianMS, p95MS, meanMS := ComputeLatencyStats(fullLatencies)

	progReports := make([]TileProgramReport, len(programs))
	for i, p := range programs {
		slot0 := p.slots[0]
		progReports[i] = TileProgramReport{
			Name:              p.spec.Name,
			SurfaceCount:      slot0.loaded.SurfaceCount,
			SurfaceSizes:      slot0.loaded.SurfaceSizes,
			SurfaceDirections: slot0.loaded.SurfaceDirections,
		}
	}

	tileReports := make([]TileReport, len(manifest.Tiles))
	for ti, tile := range manifest.Tiles {
		tMin, tMed, tP95, tMean := ComputeLatencyStats(tileLatencies[ti])
		tileReports[ti] = TileReport{
			Name:        effectiveTileName(ti, tile),
			Program:     tile.Program,
			InY0:        tile.InY0,
			InX0:        tile.InX0,
			CropY:       tile.CropY,
			CropX:       tile.CropX,
			OutY0:       tile.OutY0,
			OutX0:       tile.OutX0,
			OutH:        tile.OutH,
			OutW:        tile.OutW,
			LatenciesMS: tileLatencies[ti],
			MinMS:       tMin,
			MedianMS:    tMed,
			P95MS:       tP95,
			MeanMS:      tMean,
		}
	}

	sum := sha256.Sum256(firstOutput)
	var altSHA string
	if firstAltOutput != nil {
		as := sha256.Sum256(firstAltOutput)
		altSHA = hex.EncodeToString(as[:])
	}

	var compPtr *ref.ComparisonResult
	if opts.Expected != nil {
		comp, err := ref.CompareFP16Bytes(firstOutput, opts.Expected, opts.Atol, opts.Rtol, opts.MaxULP)
		if err != nil {
			return nil, TiledReport{}, fmt.Errorf("reference comparison failed: %w", err)
		}
		compPtr = &comp
	}

	report := TiledReport{
		Device:          firstCaps.Path,
		ABIVersion:      firstCaps.ABIVersion,
		ChipFamily:      firstCaps.ChipFamily,
		Mode:            mode,
		Pipeline:        pipelineActive,
		BorderMode:      borderMode,
		Runs:            runs,
		Warmup:          warmup,
		ProgramCount:    len(programs),
		TileCount:       len(manifest.Tiles),
		Programs:        progReports,
		Tiles:           tileReports,
		OutputSize:      uint64(fullOutBytes),
		OutputSHA256:    hex.EncodeToString(sum[:]),
		AltOutputSHA256: altSHA,
		LatenciesMS:     fullLatencies,
		MinMS:           minMS,
		MedianMS:        medianMS,
		P95MS:           p95MS,
		MeanMS:          meanMS,
		Repeatable:      true,
		Comparison:      compPtr,
	}
	return firstOutput, report, nil
}
