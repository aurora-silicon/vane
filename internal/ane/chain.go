package ane

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"time"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/ref"
)

const (
	parallelCopyThreshold  = 1 << 20 // 1 MiB minimum byte count to parallelize contiguous copies
	parallelCopyChunkAlign = 4096    // 4 KiB chunk alignment for page/cache-friendly worker ranges
	maxParallelWorkers     = 8
)

// slicesOverlap reports whether the byte ranges a and b share any memory address.
func slicesOverlap(a, b []byte) bool {
	if len(a) == 0 || len(b) == 0 {
		return false
	}
	aStart := uintptr(unsafe.Pointer(&a[0]))
	aEnd := uintptr(unsafe.Pointer(&a[len(a)-1]))
	bStart := uintptr(unsafe.Pointer(&b[0]))
	bEnd := uintptr(unsafe.Pointer(&b[len(b)-1]))
	return aStart <= bEnd && bStart <= aEnd
}

// parallelCopy copies min(len(dst), len(src)) bytes from src into dst, splitting
// large non-overlapping copies across at most min(GOMAXPROCS, 8) disjoint 4 KiB-aligned
// contiguous chunks. Falls back directly to copy(dst, src) below threshold, when
// single-threaded, or when dst and src overlap.
func parallelCopy(dst, src []byte) {
	n := min(len(dst), len(src))
	if n == 0 {
		return
	}
	if n < parallelCopyThreshold || slicesOverlap(dst[:n], src[:n]) {
		copy(dst[:n], src[:n])
		return
	}
	workers := min(runtime.GOMAXPROCS(0), maxParallelWorkers)
	if workers <= 1 {
		copy(dst[:n], src[:n])
		return
	}

	rawChunk := n / workers
	if n%workers != 0 {
		rawChunk++
	}
	chunk, ok := alignUpInt(rawChunk, parallelCopyChunkAlign)
	if !ok || chunk >= n {
		copy(dst[:n], src[:n])
		return
	}

	numChunks := n / chunk
	if n%chunk != 0 {
		numChunks++
	}
	if numChunks <= 1 {
		copy(dst[:n], src[:n])
		return
	}

	var wg sync.WaitGroup
	wg.Add(numChunks - 1)
	for w := 1; w < numChunks; w++ {
		start := w * chunk
		end := min(start+chunk, n)
		go func(d, s []byte) {
			defer wg.Done()
			copy(d, s)
		}(dst[start:end], src[start:end])
	}
	// Run chunk 0 on the caller goroutine to minimize scheduling overhead.
	copy(dst[:chunk], src[:chunk])
	wg.Wait()
}

const (
	// ChainManifestVersionV2 is the only supported unified single-chain manifest schema version.
	ChainManifestVersionV2 = 2

	// ChainKindDAG identifies a 1-stage single-HWX or K-stage partitioned DAG chain.
	ChainKindDAG = "dag"
	// ChainKindSpatialTile identifies a T-step 2D spatial tile chain.
	ChainKindSpatialTile = "spatial_tile"

	// ChainVerificationSemantic tags chains that passed full formal semantic translation validation.
	ChainVerificationSemantic = "semantic"
	// ChainVerificationSemanticPostPTQ tags chains that passed formal semantic translation validation
	// on the post-PTQ CoreIR graph (after lossy post-training weight quantization).
	ChainVerificationSemanticPostPTQ = "semantic_post_ptq"
)

// ChainInputSpec declares one graph-level input tensor for a multi-stage HWX chain.
type ChainInputSpec struct {
	Name  string `json:"name,omitempty"`
	Bytes int    `json:"bytes,omitempty"`
}

// ChainPackedInputSlot describes one logical runtime input packed at a 64B-aligned byte
// offset inside a stage's shared packed physical input surface.
type ChainPackedInputSlot struct {
	From      string `json:"from"`
	Index     int    `json:"index,omitempty"`
	Stage     string `json:"stage,omitempty"`
	Output    int    `json:"output,omitempty"`
	DstOffset int    `json:"dst_offset"`
	Bytes     int    `json:"bytes"`
}

// ChainStageInputSource binds one stage input surface to either a graph-level input
// ("input"), an earlier stage's logical output ("stage"), a static constant slice
// ("const") from the chain's bundled constants.bin file, or a packed physical input
// surface combining multiple logical runtime inputs ("packed").
type ChainStageInputSource struct {
	From   string                 `json:"from"`
	Index  int                    `json:"index,omitempty"`
	Stage  string                 `json:"stage,omitempty"`
	Output int                    `json:"output,omitempty"`
	Offset int                    `json:"offset,omitempty"`
	Bytes  int                    `json:"bytes,omitempty"`
	Slots  []ChainPackedInputSlot `json:"slots,omitempty"`
}

// ChainStageSpec describes one ABI v3 HWX stage in topological execution order.
type ChainStageSpec struct {
	Name     string                  `json:"name"`
	HWX      string                  `json:"hwx"`
	Manifest string                  `json:"manifest,omitempty"`
	Inputs   []ChainStageInputSource `json:"inputs"`
}

// ChainOutputSpec selects one logical stage output as a graph-level chain output.
type ChainOutputSpec struct {
	Name   string `json:"name,omitempty"`
	Stage  string `json:"stage"`
	Output int    `json:"output,omitempty"`
}

// ChainManifest describes either a topological DAG of ABI v3 HWX stages (v2 with
// kind="dag") or a 2D spatially tiled execution grid (v2 with kind="spatial_tile").
type ChainManifest struct {
	Version              int               `json:"version"`
	Kind                 string            `json:"kind"`
	Verification         string            `json:"verification,omitempty"`
	RequiresNonNaNInputs bool              `json:"requires_non_nan_inputs,omitempty"`
	RequiresNeNormInputs bool              `json:"requires_ne_norm_inputs,omitempty"`
	Inputs               []ChainInputSpec  `json:"inputs,omitempty"`
	Constants            string            `json:"constants,omitempty"`
	ConstantsBytes       int               `json:"constants_bytes,omitempty"`
	Stages               []ChainStageSpec  `json:"stages,omitempty"`
	Outputs              []ChainOutputSpec `json:"outputs,omitempty"`
	Input                *TileTensorSpec   `json:"input,omitempty"`
	Output               *TileTensorSpec   `json:"output,omitempty"`
	BorderMode           string            `json:"border_mode,omitempty"`
	Programs             []TileProgramSpec `json:"programs,omitempty"`
	Tiles                []TileSpec        `json:"tiles,omitempty"`
	BaseDir              string            `json:"-"`
}

// EffectiveKind returns the chain kind declared by the manifest.
func (m *ChainManifest) EffectiveKind() string {
	if m == nil {
		return ""
	}
	return m.Kind
}

// OutputCount returns the number of graph-level outputs declared by the chain manifest.
func (m *ChainManifest) OutputCount() int {
	if m == nil {
		return 0
	}
	if m.EffectiveKind() == ChainKindSpatialTile {
		return 1
	}
	return len(m.Outputs)
}

// AsTileManifest converts a spatial_tile ChainManifest into a validated TileManifest view.
func (m *ChainManifest) AsTileManifest() (*TileManifest, error) {
	if m == nil {
		return nil, errors.New("nil ChainManifest")
	}
	if m.EffectiveKind() != ChainKindSpatialTile {
		return nil, fmt.Errorf("chain manifest kind %q is not %q", m.EffectiveKind(), ChainKindSpatialTile)
	}
	if m.Input == nil {
		return nil, errors.New("spatial_tile chain manifest missing input spec")
	}
	if m.Output == nil {
		return nil, errors.New("spatial_tile chain manifest missing output spec")
	}
	tm := &TileManifest{
		Version:              ChainManifestVersionV2,
		Verification:         m.Verification,
		RequiresNonNaNInputs: m.RequiresNonNaNInputs,
		RequiresNeNormInputs: m.RequiresNeNormInputs,
		Input:                *m.Input,
		Output:               *m.Output,
		BorderMode:           m.BorderMode,
		Programs:             m.Programs,
		Tiles:                m.Tiles,
		BaseDir:              m.BaseDir,
	}
	if err := ValidateTileManifest(tm); err != nil {
		return nil, err
	}
	return tm, nil
}

// ChainExecOptions configures unified chain execution and optional reference checking.
type ChainExecOptions struct {
	Device    string
	Runs      int
	Warmup    int
	InPlace   bool
	Pipeline  bool     // Opt-in double-buffered CPU extract/stitch overlapped with ANE execution (used for kind="spatial_tile").
	AltInputs [][]byte // Optional alternate graph inputs used on odd runs (r%2 == 1) when Runs >= 2.
	Expected  [][]byte // Optional expected output fp16 binaries, one per graph output.
	Atol      float64
	Rtol      float64
	MaxULP    *int
}

// StageReport summarizes per-stage surface metadata and execution latency statistics.
type StageReport struct {
	Name              string    `json:"name"`
	SurfaceCount      int       `json:"surface_count"`
	SurfaceSizes      []uint64  `json:"surface_sizes"`
	SurfaceDirections []uint32  `json:"surface_directions"`
	LatenciesMS       []float64 `json:"latencies_ms"`
	MinMS             float64   `json:"min_ms"`
	MedianMS          float64   `json:"median_ms"`
	P95MS             float64   `json:"p95_ms"`
	MeanMS            float64   `json:"mean_ms"`
}

// ChainOutputReport summarizes one graph-level output produced by ExecuteChain.
type ChainOutputReport struct {
	Name            string                `json:"name,omitempty"`
	Stage           string                `json:"stage"`
	OutputIndex     int                   `json:"output_index"`
	Offset          uint64                `json:"offset"`
	OutputSize      uint64                `json:"output_size"`
	OutputSHA256    string                `json:"output_sha256"`
	AltOutputSHA256 string                `json:"alt_output_sha256,omitempty"`
	Comparison      *ref.ComparisonResult `json:"comparison,omitempty"`
}

// ChainReport summarizes unified chain execution (DAG or spatial_tile), per-step and
// end-to-end latencies, repeatability, and optional per-output reference comparison.
type ChainReport struct {
	Kind         string              `json:"kind,omitempty"`
	Verification string              `json:"verification,omitempty"`
	Device       string              `json:"device"`
	ABIVersion   uint32              `json:"abi_version"`
	ChipFamily   uint32              `json:"chip_family"`
	Mode         string              `json:"mode"`
	Pipeline     bool                `json:"pipeline,omitempty"`
	BorderMode   string              `json:"border_mode,omitempty"`
	Runs         int                 `json:"runs"`
	Warmup       int                 `json:"warmup"`
	StageCount   int                 `json:"stage_count"`
	ProgramCount int                 `json:"program_count,omitempty"`
	TileCount    int                 `json:"tile_count,omitempty"`
	StageReports []StageReport       `json:"stages"`
	Programs     []TileProgramReport `json:"programs,omitempty"`
	Tiles        []TileReport        `json:"tiles,omitempty"`
	Outputs      []ChainOutputReport `json:"outputs"`
	LatenciesMS  []float64           `json:"latencies_ms"`
	MinMS        float64             `json:"min_ms"`
	MedianMS     float64             `json:"median_ms"`
	P95MS        float64             `json:"p95_ms"`
	MeanMS       float64             `json:"mean_ms"`
	Repeatable   bool                `json:"repeatable"`
}

// StageLogicalOutput describes one validated logical output slice packed inside
// a stage or single-HWX output surface.
type StageLogicalOutput struct {
	Name   string
	Offset int
	Bytes  int
	End    int
}

type stageManifestOutputJSON struct {
	Name   string `json:"name"`
	Offset int    `json:"offset"`
	Bytes  int    `json:"bytes"`
}

type stageManifestJSON struct {
	Verification         string                    `json:"verification,omitempty"`
	RequiresNonNaNInputs bool                      `json:"requires_non_nan_inputs,omitempty"`
	RequiresNeNormInputs bool                      `json:"requires_ne_norm_inputs,omitempty"`
	Outputs              []stageManifestOutputJSON `json:"outputs"`
}

// StageManifestMeta summarizes metadata from a compiled manifest.json.
type StageManifestMeta struct {
	Verification         string
	RequiresNonNaNInputs bool
	RequiresNeNormInputs bool
	Outputs              []StageLogicalOutput
}

func hasSpatialTileFields(m *ChainManifest) bool {
	return m.Input != nil || m.Output != nil || m.BorderMode != "" || m.Programs != nil || m.Tiles != nil
}

func hasDAGFields(m *ChainManifest) bool {
	return m.Inputs != nil || m.Stages != nil || m.Outputs != nil || m.Constants != "" || m.ConstantsBytes != 0
}

// ValidateChainManifest enforces v2 schema, uniqueness, bounds, non-mixing of
// dag/spatial_tile fields, and either topological DAG order or exact 2D spatial tile
// partition coverage.
func ValidateChainManifest(m *ChainManifest) error {
	if m == nil {
		return errors.New("nil ChainManifest")
	}
	if m.Version != ChainManifestVersionV2 {
		return fmt.Errorf("chain manifest version %d unsupported (expected %d)", m.Version, ChainManifestVersionV2)
	}
	if m.Verification != ChainVerificationSemantic {
		return fmt.Errorf("chain manifest invalid verification %q (expected %q)", m.Verification, ChainVerificationSemantic)
	}
	if m.Kind != ChainKindDAG && m.Kind != ChainKindSpatialTile {
		return fmt.Errorf("chain manifest version %d invalid kind %q (expected %q or %q)", m.Version, m.Kind, ChainKindDAG, ChainKindSpatialTile)
	}

	if m.Kind == ChainKindSpatialTile {
		if hasDAGFields(m) {
			return errors.New("chain manifest kind \"spatial_tile\" must not set dag fields (inputs, stages, outputs)")
		}
		_, err := m.AsTileManifest()
		return err
	}

	if hasSpatialTileFields(m) {
		return errors.New("chain manifest kind \"dag\" must not set spatial_tile fields (input, output, border_mode, programs, tiles)")
	}

	if len(m.Inputs) == 0 {
		return errors.New("chain manifest must declare at least 1 input")
	}
	for i, inp := range m.Inputs {
		if inp.Bytes < 0 {
			return fmt.Errorf("chain manifest inputs[%d] (%s) bytes %d must be non-negative", i, inp.Name, inp.Bytes)
		}
	}
	if m.ConstantsBytes < 0 {
		return fmt.Errorf("chain manifest constants_bytes %d must be non-negative", m.ConstantsBytes)
	}
	if m.Constants != "" && m.ConstantsBytes <= 0 {
		return fmt.Errorf("chain manifest constants %q requires positive constants_bytes, got %d", m.Constants, m.ConstantsBytes)
	}
	if m.Constants == "" && m.ConstantsBytes != 0 {
		return fmt.Errorf("chain manifest constants_bytes %d requires constants path", m.ConstantsBytes)
	}
	if len(m.Stages) == 0 {
		return errors.New("chain manifest must declare at least 1 stage")
	}
	if len(m.Outputs) == 0 {
		return errors.New("chain manifest must declare at least 1 output")
	}

	stageIdx := make(map[string]int, len(m.Stages))
	for i, st := range m.Stages {
		if st.Name == "" {
			return fmt.Errorf("chain manifest stages[%d] missing stage name", i)
		}
		if _, dup := stageIdx[st.Name]; dup {
			return fmt.Errorf("chain manifest duplicate stage name %q", st.Name)
		}
		stageIdx[st.Name] = i
	}

	for i, st := range m.Stages {
		if st.HWX == "" {
			return fmt.Errorf("chain manifest stage %q missing hwx path", st.Name)
		}
		if len(st.Inputs) == 0 {
			return fmt.Errorf("chain manifest stage %q must declare at least 1 input", st.Name)
		}
		for k, src := range st.Inputs {
			switch src.From {
			case "input":
				if src.Stage != "" || src.Output != 0 || src.Offset != 0 || src.Bytes != 0 || len(src.Slots) != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"input\" must not set stage, output, offset, bytes, or slots", st.Name, k)
				}
				if src.Index < 0 || src.Index >= len(m.Inputs) {
					return fmt.Errorf("chain manifest stage %q inputs[%d] input index %d out of range [0, %d)", st.Name, k, src.Index, len(m.Inputs))
				}
			case "stage":
				if src.Stage == "" {
					return fmt.Errorf("chain manifest stage %q inputs[%d] missing source stage name", st.Name, k)
				}
				if src.Index != 0 || src.Offset != 0 || src.Bytes != 0 || len(src.Slots) != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"stage\" must not set index, offset, bytes, or slots", st.Name, k)
				}
				if src.Output < 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] output index %d must be non-negative", st.Name, k, src.Output)
				}
				refIdx, exists := stageIdx[src.Stage]
				if !exists {
					return fmt.Errorf("chain manifest stage %q inputs[%d] references unknown stage %q", st.Name, k, src.Stage)
				}
				if refIdx == i {
					return fmt.Errorf("chain manifest stage %q inputs[%d] cannot reference itself (cycle)", st.Name, k)
				}
				if refIdx > i {
					return fmt.Errorf("chain manifest stage %q inputs[%d] references later stage %q (topological order required)", st.Name, k, src.Stage)
				}
			case "const":
				if m.Constants == "" {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"const\" requires top-level constants file", st.Name, k)
				}
				if src.Stage != "" || src.Index != 0 || src.Output != 0 || len(src.Slots) != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"const\" must not set index, stage, output, or slots", st.Name, k)
				}
				if src.Offset < 0 || src.Offset%64 != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] const offset %d must be non-negative and 64-byte aligned", st.Name, k, src.Offset)
				}
				if src.Bytes <= 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] const bytes %d must be positive", st.Name, k, src.Bytes)
				}
				if _, err := CheckedSliceRange(src.Offset, src.Bytes, m.ConstantsBytes); err != nil {
					return fmt.Errorf("chain manifest stage %q inputs[%d] const slice out of constants_bytes (%d): %w", st.Name, k, m.ConstantsBytes, err)
				}
			case "packed":
				if src.Stage != "" || src.Index != 0 || src.Output != 0 || src.Offset != 0 || src.Bytes != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"packed\" must not set index, stage, output, offset, or bytes", st.Name, k)
				}
				if len(src.Slots) == 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"packed\" must declare at least 1 slot", st.Name, k)
				}
				prevEnd := 0
				for si, sl := range src.Slots {
					if sl.DstOffset < 0 || sl.DstOffset%64 != 0 {
						return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] dst_offset %d must be non-negative and 64-byte aligned", st.Name, k, si, sl.DstOffset)
					}
					if sl.Bytes <= 0 {
						return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] bytes %d must be positive", st.Name, k, si, sl.Bytes)
					}
					if sl.DstOffset > math.MaxInt-sl.Bytes {
						return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] range dst_offset=%d bytes=%d overflows int", st.Name, k, si, sl.DstOffset, sl.Bytes)
					}
					if sl.DstOffset < prevEnd {
						return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] dst_offset %d overlaps or precedes previous slot end %d", st.Name, k, si, sl.DstOffset, prevEnd)
					}
					switch sl.From {
					case "input":
						if sl.Stage != "" || sl.Output != 0 {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] with from=\"input\" must not set stage or output", st.Name, k, si)
						}
						if sl.Index < 0 || sl.Index >= len(m.Inputs) {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] input index %d out of range [0, %d)", st.Name, k, si, sl.Index, len(m.Inputs))
						}
					case "stage":
						if sl.Stage == "" {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] missing source stage name", st.Name, k, si)
						}
						if sl.Index != 0 {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] with from=\"stage\" must not set index", st.Name, k, si)
						}
						if sl.Output < 0 {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] output index %d must be non-negative", st.Name, k, si, sl.Output)
						}
						refIdx, exists := stageIdx[sl.Stage]
						if !exists {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] references unknown stage %q", st.Name, k, si, sl.Stage)
						}
						if refIdx == i {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] cannot reference itself (cycle)", st.Name, k, si)
						}
						if refIdx > i {
							return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] references later stage %q (topological order required)", st.Name, k, si, sl.Stage)
						}
					default:
						return fmt.Errorf("chain manifest stage %q inputs[%d] packed slot[%d] invalid from %q (expected \"input\" or \"stage\")", st.Name, k, si, sl.From)
					}
					prevEnd = sl.DstOffset + sl.Bytes
				}
			default:
				return fmt.Errorf("chain manifest stage %q inputs[%d] invalid from %q (expected \"input\", \"stage\", \"const\", or \"packed\")", st.Name, k, src.From)
			}
		}
	}

	for oi, out := range m.Outputs {
		if out.Stage == "" {
			return fmt.Errorf("chain manifest outputs[%d] missing stage name", oi)
		}
		if _, exists := stageIdx[out.Stage]; !exists {
			return fmt.Errorf("chain manifest outputs[%d] references unknown stage %q", oi, out.Stage)
		}
		if out.Output < 0 {
			return fmt.Errorf("chain manifest outputs[%d] output index %d must be non-negative", oi, out.Output)
		}
	}

	return nil
}

// ParseChainManifest decodes a JSON chain manifest, records baseDir for resolving relative
// stage paths, and validates the manifest structure.
func ParseChainManifest(data []byte, baseDir string) (*ChainManifest, error) {
	var m ChainManifest
	if err := strictUnmarshalJSON(data, &m, "parse chain manifest"); err != nil {
		return nil, err
	}
	m.BaseDir = baseDir
	if err := ValidateChainManifest(&m); err != nil {
		return nil, err
	}
	return &m, nil
}

// LoadChainManifest reads and parses a chain manifest JSON file from disk.
func LoadChainManifest(path string) (*ChainManifest, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseChainManifest(raw, filepath.Dir(path))
}

// CheckedSliceRange validates that [offset, offset+size) is a positive-length,
// non-overflowing byte slice within a buffer of length bufLen, returning offset+size.
func CheckedSliceRange(offset, size, bufLen int) (int, error) {
	if offset < 0 || size <= 0 {
		return 0, fmt.Errorf("invalid slice offset=%d bytes=%d", offset, size)
	}
	if offset > math.MaxInt-size {
		return 0, fmt.Errorf("slice range offset=%d bytes=%d overflows int", offset, size)
	}
	if bufLen < 0 || offset > bufLen || size > bufLen-offset {
		return 0, fmt.Errorf("slice range offset=%d bytes=%d exceeds output size %d", offset, size, bufLen)
	}
	return offset + size, nil
}

// ValidateFP16Inputs enforces the manifest's requires_non_nan_inputs and
// requires_ne_norm_inputs preconditions on runtime FP16 surface buffers.
// When reqNonNaN is set, any IEEE-754 binary16 NaN bit pattern is rejected.
// When reqNeNorm is set, both NaN and -0.0 (0x8000) are rejected.
func ValidateFP16Inputs(inputs [][]byte, reqNonNaN, reqNeNorm bool, label string) error {
	if !reqNonNaN && !reqNeNorm {
		return nil
	}
	for idx, buf := range inputs {
		if len(buf)%2 != 0 {
			return fmt.Errorf("%s[%d] length %d is not a multiple of 2 bytes (fp16)", label, idx, len(buf))
		}
		for off := 0; off < len(buf); off += 2 {
			u := uint16(buf[off]) | uint16(buf[off+1])<<8
			isNaN := (u&0x7c00) == 0x7c00 && (u&0x03ff) != 0
			if isNaN {
				return fmt.Errorf("%s[%d] contains FP16 NaN (0x%04x) at element %d (requires_non_nan_inputs=%t, requires_ne_norm_inputs=%t)",
					label, idx, u, off/2, reqNonNaN, reqNeNorm)
			}
			if reqNeNorm && u == 0x8000 {
				return fmt.Errorf("%s[%d] contains FP16 -0.0 (0x8000) at element %d (requires_ne_norm_inputs=true)",
					label, idx, off/2)
			}
		}
	}
	return nil
}

func parseStageManifestBytes(path string, raw []byte) (StageManifestMeta, error) {
	var man stageManifestJSON
	if err := json.Unmarshal(raw, &man); err != nil {
		return StageManifestMeta{}, fmt.Errorf("parse stage manifest %q: %w", path, err)
	}
	if man.Verification != ChainVerificationSemantic {
		return StageManifestMeta{}, fmt.Errorf("stage manifest %q invalid verification %q (expected %q)", path, man.Verification, ChainVerificationSemantic)
	}
	meta := StageManifestMeta{
		Verification:         man.Verification,
		RequiresNonNaNInputs: man.RequiresNonNaNInputs,
		RequiresNeNormInputs: man.RequiresNeNormInputs,
	}
	if len(man.Outputs) == 0 {
		return meta, nil
	}
	outs := make([]StageLogicalOutput, len(man.Outputs))
	for i, spec := range man.Outputs {
		if spec.Offset < 0 || spec.Offset%64 != 0 {
			return StageManifestMeta{}, fmt.Errorf("stage manifest %q output[%d] (%s) offset %d must be non-negative and 64-byte aligned", path, i, spec.Name, spec.Offset)
		}
		if spec.Bytes <= 0 {
			return StageManifestMeta{}, fmt.Errorf("stage manifest %q output[%d] (%s) bytes %d must be positive", path, i, spec.Name, spec.Bytes)
		}
		if spec.Offset > math.MaxInt-spec.Bytes {
			return StageManifestMeta{}, fmt.Errorf("stage manifest %q output[%d] (%s) range offset=%d bytes=%d overflows int", path, i, spec.Name, spec.Offset, spec.Bytes)
		}
		outs[i] = StageLogicalOutput{
			Name:   spec.Name,
			Offset: spec.Offset,
			Bytes:  spec.Bytes,
			End:    spec.Offset + spec.Bytes,
		}
	}
	for i := range outs {
		for j := i + 1; j < len(outs); j++ {
			if outs[i].Offset < outs[j].End && outs[j].Offset < outs[i].End {
				return StageManifestMeta{}, fmt.Errorf("stage manifest %q outputs[%d] (%s) [%d,%d) and [%d] (%s) [%d,%d) overlap",
					path, i, outs[i].Name, outs[i].Offset, outs[i].End,
					j, outs[j].Name, outs[j].Offset, outs[j].End)
			}
		}
	}
	meta.Outputs = outs
	return meta, nil
}

// LoadStageManifestMeta reads a compiled stage or HWX manifest JSON file and returns
// its verification tag, input precondition flags, and validated logical output slices.
func LoadStageManifestMeta(path string) (StageManifestMeta, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return StageManifestMeta{}, fmt.Errorf("read stage manifest %q: %w", path, err)
	}
	return parseStageManifestBytes(path, raw)
}

// LoadStageOutputsManifest reads a compiled stage or HWX manifest JSON file and
// validates its logical output slices (64-byte alignment, positive byte size,
// int overflow, and pairwise non-overlap).
func LoadStageOutputsManifest(path string) ([]StageLogicalOutput, error) {
	meta, err := LoadStageManifestMeta(path)
	if err != nil {
		return nil, err
	}
	return meta.Outputs, nil
}

// ExecuteChain pre-loads every ABI v3 HWX stage on its own /dev/accel file descriptor
// and executes the validated stage DAG for opts.Warmup warmup runs followed by opts.Runs
// timed runs in either copy mode or --in-place mmap mode.
func ExecuteChain(
	tr Transport,
	manifest *ChainManifest,
	inputs [][]byte,
	opts ChainExecOptions,
) ([][]byte, ChainReport, error) {
	if tr == nil {
		return nil, ChainReport{}, errors.New("nil Transport")
	}
	if err := ValidateChainManifest(manifest); err != nil {
		return nil, ChainReport{}, err
	}

	if manifest.EffectiveKind() == ChainKindSpatialTile {
		if len(inputs) > 1 {
			return nil, ChainReport{}, fmt.Errorf("provided %d input buffers, spatial_tile chain expects at most 1", len(inputs))
		}
		if len(opts.AltInputs) > 1 {
			return nil, ChainReport{}, fmt.Errorf("provided %d alt-input buffers, spatial_tile chain expects at most 1", len(opts.AltInputs))
		}
		if len(opts.Expected) > 1 {
			return nil, ChainReport{}, fmt.Errorf("provided %d expected outputs, spatial_tile chain declares 1", len(opts.Expected))
		}
		var inBuf, altBuf, expBuf []byte
		if len(inputs) == 1 {
			inBuf = inputs[0]
		}
		if len(opts.AltInputs) == 1 {
			altBuf = opts.AltInputs[0]
		}
		if len(opts.Expected) == 1 {
			expBuf = opts.Expected[0]
		}
		tm, err := manifest.AsTileManifest()
		if err != nil {
			return nil, ChainReport{}, err
		}
		outBytes, tiledRep, err := ExecuteTiled(tr, tm, inBuf, TiledExecOptions{
			Device:   opts.Device,
			Runs:     opts.Runs,
			Warmup:   opts.Warmup,
			InPlace:  opts.InPlace,
			Pipeline: opts.Pipeline,
			AltInput: altBuf,
			Expected: expBuf,
			Atol:     opts.Atol,
			Rtol:     opts.Rtol,
			MaxULP:   opts.MaxULP,
		})
		if err != nil {
			return nil, ChainReport{}, err
		}
		progByName := make(map[string]TileProgramReport, len(tiledRep.Programs))
		for _, pr := range tiledRep.Programs {
			progByName[pr.Name] = pr
		}
		stageReports := make([]StageReport, len(tiledRep.Tiles))
		for ti, tileRep := range tiledRep.Tiles {
			pr := progByName[tileRep.Program]
			stageReports[ti] = StageReport{
				Name:              tileRep.Name,
				SurfaceCount:      pr.SurfaceCount,
				SurfaceSizes:      pr.SurfaceSizes,
				SurfaceDirections: pr.SurfaceDirections,
				LatenciesMS:       tileRep.LatenciesMS,
				MinMS:             tileRep.MinMS,
				MedianMS:          tileRep.MedianMS,
				P95MS:             tileRep.P95MS,
				MeanMS:            tileRep.MeanMS,
			}
		}
		outName := manifest.Output.Name
		if outName == "" {
			outName = "y"
		}
		report := ChainReport{
			Kind:         ChainKindSpatialTile,
			Verification: manifest.Verification,
			Device:       tiledRep.Device,
			ABIVersion:   tiledRep.ABIVersion,
			ChipFamily:   tiledRep.ChipFamily,
			Mode:         tiledRep.Mode,
			Pipeline:     tiledRep.Pipeline,
			BorderMode:   tiledRep.BorderMode,
			Runs:         tiledRep.Runs,
			Warmup:       tiledRep.Warmup,
			StageCount:   tiledRep.TileCount,
			ProgramCount: tiledRep.ProgramCount,
			TileCount:    tiledRep.TileCount,
			StageReports: stageReports,
			Programs:     tiledRep.Programs,
			Tiles:        tiledRep.Tiles,
			Outputs: []ChainOutputReport{{
				Name:            outName,
				Stage:           ChainKindSpatialTile,
				OutputIndex:     0,
				Offset:          0,
				OutputSize:      tiledRep.OutputSize,
				OutputSHA256:    tiledRep.OutputSHA256,
				AltOutputSHA256: tiledRep.AltOutputSHA256,
				Comparison:      tiledRep.Comparison,
			}},
			LatenciesMS: tiledRep.LatenciesMS,
			MinMS:       tiledRep.MinMS,
			MedianMS:    tiledRep.MedianMS,
			P95MS:       tiledRep.P95MS,
			MeanMS:      tiledRep.MeanMS,
			Repeatable:  tiledRep.Repeatable,
		}
		return [][]byte{outBytes}, report, nil
	}

	runs, warmup, totalRuns, err := normalizeRunCounts(opts.Runs, opts.Warmup)
	if err != nil {
		return nil, ChainReport{}, err
	}

	if len(inputs) > 0 && len(inputs) != len(manifest.Inputs) {
		return nil, ChainReport{}, fmt.Errorf("provided %d input buffers, chain expects %d", len(inputs), len(manifest.Inputs))
	}
	if len(opts.AltInputs) > 0 {
		if runs < 2 {
			return nil, ChainReport{}, fmt.Errorf("--alt-input requires --runs >= 2, got %d", runs)
		}
		if len(opts.AltInputs) != len(manifest.Inputs) {
			return nil, ChainReport{}, fmt.Errorf("provided %d alt-input buffers, chain expects %d", len(opts.AltInputs), len(manifest.Inputs))
		}
	}
	if len(opts.Expected) > len(manifest.Outputs) {
		return nil, ChainReport{}, fmt.Errorf("provided %d expected outputs, chain declares %d", len(opts.Expected), len(manifest.Outputs))
	}

	// Phase 1: Host-side stage asset loading and static chip/manifest validation before opening any /dev/accel device.
	var constantsData []byte
	if manifest.Constants != "" {
		constPath := resolveRelativePath(manifest.BaseDir, manifest.Constants)
		rawConsts, err := os.ReadFile(constPath)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("read chain constants %q: %w", constPath, err)
		}
		if len(rawConsts) != manifest.ConstantsBytes {
			return nil, ChainReport{}, fmt.Errorf("chain constants %q size %d != manifest constants_bytes %d",
				constPath, len(rawConsts), manifest.ConstantsBytes)
		}
		constantsData = rawConsts
	}

	type preparedStage struct {
		spec            ChainStageSpec
		asset           hwxAsset
		manifestOutputs []StageLogicalOutput
	}

	prepared := make([]preparedStage, len(manifest.Stages))
	stageByName := make(map[string]int, len(manifest.Stages))
	var expectedChip uint32
	effReqNonNaN := manifest.RequiresNonNaNInputs
	effReqNeNorm := manifest.RequiresNeNormInputs
	for i, st := range manifest.Stages {
		stageByName[st.Name] = i
		asset, err := loadHWXAsset(manifest.BaseDir, st.HWX)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q %w", st.Name, err)
		}
		if i == 0 {
			expectedChip = asset.expectedChip
		} else if asset.expectedChip != expectedChip {
			return nil, ChainReport{}, fmt.Errorf("mixed chip families in chain: stage %q targets H%d, expected H%d (from stage %q)",
				st.Name, asset.expectedChip, expectedChip, manifest.Stages[0].Name)
		}

		var manOuts []StageLogicalOutput
		if st.Manifest != "" {
			manPath := resolveRelativePath(manifest.BaseDir, st.Manifest)
			stMeta, err := LoadStageManifestMeta(manPath)
			if err != nil {
				return nil, ChainReport{}, fmt.Errorf("stage %q: %w", st.Name, err)
			}
			effReqNonNaN = effReqNonNaN || stMeta.RequiresNonNaNInputs
			effReqNeNorm = effReqNeNorm || stMeta.RequiresNeNormInputs
			manOuts = stMeta.Outputs
		}

		prepared[i] = preparedStage{
			spec:            st,
			asset:           asset,
			manifestOutputs: manOuts,
		}
	}

	// Validate explicit graph inputs/alt-inputs against FP16 preconditions BEFORE opening
	// any /dev/accel device or loading any HWX program onto the ANE.
	if len(inputs) > 0 {
		if err := ValidateFP16Inputs(inputs, effReqNonNaN, effReqNeNorm, "graph input"); err != nil {
			return nil, ChainReport{}, err
		}
	}
	if len(opts.AltInputs) > 0 {
		if err := ValidateFP16Inputs(opts.AltInputs, effReqNonNaN, effReqNeNorm, "graph alt-input"); err != nil {
			return nil, ChainReport{}, err
		}
	}

	// Phase 2: Open one /dev/accel fd per stage and pre-load all HWX programs up front.
	// Defer pool.Close() so all Munmap calls execute in LIFO order before any Close call.
	pool := newSurfaceProgramPool(tr)
	defer pool.Close()

	type downstreamCopy struct {
		dstStageIdx int
		dstSurfIdx  int
		dstOffset   int
		dstEnd      int
		srcOffset   int
		srcEnd      int
	}
	type graphInputBind struct {
		graphInputIdx int
		dstSurfIdx    int
		dstOffset     int
		dstEnd        int
	}
	type staticConstBind struct {
		dstSurfIdx int
		offset     int
		bytes      int
	}
	type runtimeStage struct {
		name           string
		fd             int
		loaded         LoadedProgram
		inIndices      []int
		outIdx         int
		outSize        int
		logicalOutputs []StageLogicalOutput
		inputBinds     []graphInputBind
		constBinds     []staticConstBind
		packedSurfIdxs []int
		downstream     []downstreamCopy
		surfaceViews   [][]byte
	}

	stages := make([]runtimeStage, len(prepared))
	var firstCaps DeviceCaps
	targetDevice := opts.Device
	for i, ps := range prepared {
		fd, caps, err := DiscoverDevice(tr, targetDevice, expectedChip)
		if err != nil {
			if errors.Is(err, ErrNoMatchingDevice) {
				return nil, ChainReport{}, err
			}
			return nil, ChainReport{}, fmt.Errorf("stage %q discover/open device: %w", ps.spec.Name, err)
		}
		pool.TrackFD(fd)
		if i == 0 {
			firstCaps = caps
			targetDevice = caps.Path
		}

		loaded, err := LoadProgram(tr, fd, ps.asset.hwxBytes, ps.asset.sections)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q load program: %w", ps.spec.Name, err)
		}

		inIndices, outIndices, err := classifySurfaces(loaded, fmt.Sprintf("stage %q", ps.spec.Name))
		if err != nil {
			return nil, ChainReport{}, err
		}
		if len(outIndices) != 1 {
			return nil, ChainReport{}, fmt.Errorf("stage %q ABI v3 program must have exactly 1 output surface, got %d", ps.spec.Name, len(outIndices))
		}
		outIdx := outIndices[0]
		if len(ps.spec.Inputs) != len(inIndices) {
			return nil, ChainReport{}, fmt.Errorf("stage %q declares %d inputs in chain manifest, HWX expects %d input surfaces",
				ps.spec.Name, len(ps.spec.Inputs), len(inIndices))
		}

		outSize := int(loaded.SurfaceSizes[outIdx])
		var logicalOuts []StageLogicalOutput
		if len(ps.manifestOutputs) > 0 {
			logicalOuts = make([]StageLogicalOutput, len(ps.manifestOutputs))
			for oi, lo := range ps.manifestOutputs {
				end, err := CheckedSliceRange(lo.Offset, lo.Bytes, outSize)
				if err != nil {
					return nil, ChainReport{}, fmt.Errorf("stage %q logical output[%d] (%s): %w", ps.spec.Name, oi, lo.Name, err)
				}
				lo.End = end
				logicalOuts[oi] = lo
			}
		} else {
			logicalOuts = []StageLogicalOutput{{
				Name:   "",
				Offset: 0,
				Bytes:  outSize,
				End:    outSize,
			}}
		}

		stages[i] = runtimeStage{
			name:           ps.spec.Name,
			fd:             fd,
			loaded:         loaded,
			inIndices:      inIndices,
			outIdx:         outIdx,
			outSize:        outSize,
			logicalOutputs: logicalOuts,
		}
	}

	// Phase 3: Strict DAG binding and exact byte-size validation across all edges and I/Os.
	requiredGraphInputSize := make([]int, len(manifest.Inputs))
	for g, inp := range manifest.Inputs {
		if inp.Bytes > 0 {
			requiredGraphInputSize[g] = inp.Bytes
		}
	}

	for i, ps := range prepared {
		for k, src := range ps.spec.Inputs {
			dstSurfIdx := stages[i].inIndices[k]
			dstSurfSize := int(stages[i].loaded.SurfaceSizes[dstSurfIdx])
			switch src.From {
			case "input":
				g := src.Index
				if manifest.Inputs[g].Bytes > 0 && manifest.Inputs[g].Bytes != dstSurfSize {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] expects %d bytes, but graph input[%d] (%s) declares %d bytes",
						ps.spec.Name, k, dstSurfSize, g, manifest.Inputs[g].Name, manifest.Inputs[g].Bytes)
				}
				if requiredGraphInputSize[g] > 0 && requiredGraphInputSize[g] != dstSurfSize {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] expects %d bytes from graph input[%d] (%s), conflicting with %d bytes required elsewhere",
						ps.spec.Name, k, dstSurfSize, g, manifest.Inputs[g].Name, requiredGraphInputSize[g])
				}
				requiredGraphInputSize[g] = dstSurfSize
				stages[i].inputBinds = append(stages[i].inputBinds, graphInputBind{
					graphInputIdx: g,
					dstSurfIdx:    dstSurfIdx,
					dstOffset:     0,
					dstEnd:        dstSurfSize,
				})
			case "stage":
				srcStageIdx := stageByName[src.Stage]
				srcOuts := stages[srcStageIdx].logicalOutputs
				if src.Output < 0 || src.Output >= len(srcOuts) {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] references stage %q output %d, which has only %d logical output(s)",
						ps.spec.Name, k, src.Stage, src.Output, len(srcOuts))
				}
				lo := srcOuts[src.Output]
				if lo.Bytes != dstSurfSize {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] surface size %d != stage %q output[%d] slice size %d",
						ps.spec.Name, k, dstSurfSize, src.Stage, src.Output, lo.Bytes)
				}
				stages[srcStageIdx].downstream = append(stages[srcStageIdx].downstream, downstreamCopy{
					dstStageIdx: i,
					dstSurfIdx:  dstSurfIdx,
					dstOffset:   0,
					dstEnd:      dstSurfSize,
					srcOffset:   lo.Offset,
					srcEnd:      lo.End,
				})
			case "const":
				if src.Bytes != dstSurfSize {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] const slice bytes %d != HWX surface size %d",
						ps.spec.Name, k, src.Bytes, dstSurfSize)
				}
				if _, err := CheckedSliceRange(src.Offset, src.Bytes, len(constantsData)); err != nil {
					return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] const slice: %w", ps.spec.Name, k, err)
				}
				stages[i].constBinds = append(stages[i].constBinds, staticConstBind{
					dstSurfIdx: dstSurfIdx,
					offset:     src.Offset,
					bytes:      src.Bytes,
				})
			case "packed":
				stages[i].packedSurfIdxs = append(stages[i].packedSurfIdxs, dstSurfIdx)
				for si, sl := range src.Slots {
					dstEnd, err := CheckedSliceRange(sl.DstOffset, sl.Bytes, dstSurfSize)
					if err != nil {
						return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] packed slot[%d] exceeds physical input surface size %d: %w",
							ps.spec.Name, k, si, dstSurfSize, err)
					}
					switch sl.From {
					case "input":
						g := sl.Index
						if manifest.Inputs[g].Bytes > 0 && manifest.Inputs[g].Bytes != sl.Bytes {
							return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] packed slot[%d] expects %d bytes, but graph input[%d] (%s) declares %d bytes",
								ps.spec.Name, k, si, sl.Bytes, g, manifest.Inputs[g].Name, manifest.Inputs[g].Bytes)
						}
						if requiredGraphInputSize[g] > 0 && requiredGraphInputSize[g] != sl.Bytes {
							return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] packed slot[%d] expects %d bytes from graph input[%d] (%s), conflicting with %d bytes required elsewhere",
								ps.spec.Name, k, si, sl.Bytes, g, manifest.Inputs[g].Name, requiredGraphInputSize[g])
						}
						requiredGraphInputSize[g] = sl.Bytes
						stages[i].inputBinds = append(stages[i].inputBinds, graphInputBind{
							graphInputIdx: g,
							dstSurfIdx:    dstSurfIdx,
							dstOffset:     sl.DstOffset,
							dstEnd:        dstEnd,
						})
					case "stage":
						srcStageIdx := stageByName[sl.Stage]
						srcOuts := stages[srcStageIdx].logicalOutputs
						if sl.Output < 0 || sl.Output >= len(srcOuts) {
							return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] packed slot[%d] references stage %q output %d, which has only %d logical output(s)",
								ps.spec.Name, k, si, sl.Stage, sl.Output, len(srcOuts))
						}
						lo := srcOuts[sl.Output]
						if lo.Bytes != sl.Bytes {
							return nil, ChainReport{}, fmt.Errorf("stage %q input[%d] packed slot[%d] bytes %d != stage %q output[%d] slice size %d",
								ps.spec.Name, k, si, sl.Bytes, sl.Stage, sl.Output, lo.Bytes)
						}
						stages[srcStageIdx].downstream = append(stages[srcStageIdx].downstream, downstreamCopy{
							dstStageIdx: i,
							dstSurfIdx:  dstSurfIdx,
							dstOffset:   sl.DstOffset,
							dstEnd:      dstEnd,
							srcOffset:   lo.Offset,
							srcEnd:      lo.End,
						})
					}
				}
			}
		}
	}

	resolvedInputs := make([][]byte, len(manifest.Inputs))
	if len(inputs) == 0 {
		for g := range manifest.Inputs {
			resolvedInputs[g] = make([]byte, requiredGraphInputSize[g])
		}
	} else {
		for g := range manifest.Inputs {
			if requiredGraphInputSize[g] > 0 && len(inputs[g]) != requiredGraphInputSize[g] {
				return nil, ChainReport{}, fmt.Errorf("graph input[%d] (%s) size mismatch: got %d, expected %d",
					g, manifest.Inputs[g].Name, len(inputs[g]), requiredGraphInputSize[g])
			}
			resolvedInputs[g] = inputs[g]
		}
	}

	if err := ValidateFP16Inputs(resolvedInputs, effReqNonNaN, effReqNeNorm, "graph input"); err != nil {
		return nil, ChainReport{}, err
	}

	var resolvedAltInputs [][]byte
	if len(opts.AltInputs) > 0 {
		resolvedAltInputs = make([][]byte, len(manifest.Inputs))
		for g := range manifest.Inputs {
			if requiredGraphInputSize[g] > 0 && len(opts.AltInputs[g]) != requiredGraphInputSize[g] {
				return nil, ChainReport{}, fmt.Errorf("graph alt-input[%d] (%s) size mismatch: got %d, expected %d",
					g, manifest.Inputs[g].Name, len(opts.AltInputs[g]), requiredGraphInputSize[g])
			}
			resolvedAltInputs[g] = opts.AltInputs[g]
		}
		if err := ValidateFP16Inputs(resolvedAltInputs, effReqNonNaN, effReqNeNorm, "graph alt-input"); err != nil {
			return nil, ChainReport{}, err
		}
	}

	type graphOutputBind struct {
		name      string
		stageName string
		stageIdx  int
		outIndex  int
		offset    int
		bytes     int
		end       int
	}
	graphOutputs := make([]graphOutputBind, len(manifest.Outputs))
	for oi, outSpec := range manifest.Outputs {
		srcStageIdx := stageByName[outSpec.Stage]
		srcOuts := stages[srcStageIdx].logicalOutputs
		if outSpec.Output < 0 || outSpec.Output >= len(srcOuts) {
			return nil, ChainReport{}, fmt.Errorf("chain output[%d] (%s) references stage %q output %d, which has only %d logical output(s)",
				oi, outSpec.Name, outSpec.Stage, outSpec.Output, len(srcOuts))
		}
		lo := srcOuts[outSpec.Output]
		name := outSpec.Name
		if name == "" {
			name = lo.Name
		}
		graphOutputs[oi] = graphOutputBind{
			name:      name,
			stageName: outSpec.Stage,
			stageIdx:  srcStageIdx,
			outIndex:  outSpec.Output,
			offset:    lo.Offset,
			bytes:     lo.Bytes,
			end:       lo.End,
		}
	}

	// Phase 4: Prepare per-stage surface buffers (either mmap in-place or heap copy buffers).
	mode := execModeString(opts.InPlace)
	if opts.InPlace {
		if err := pool.CheckInPlacePageSize(); err != nil {
			return nil, ChainReport{}, err
		}
	}
	for i := range stages {
		st := &stages[i]
		views, err := pool.PrepareSurfaces(st.fd, st.loaded, opts.InPlace, fmt.Sprintf("stage %q", st.name))
		if err != nil {
			return nil, ChainReport{}, err
		}
		st.surfaceViews = views
		// Zero-initialize packed physical input surfaces ONCE at init time so alignment
		// gaps and tail padding are deterministically zero.
		for _, surfIdx := range st.packedSurfIdxs {
			clear(st.surfaceViews[surfIdx])
		}
		// Upload bundled static constant surfaces ONCE at init time (0 per-inference copy).
		for _, cb := range st.constBinds {
			view := st.surfaceViews[cb.dstSurfIdx]
			parallelCopy(view, constantsData[cb.offset:cb.offset+cb.bytes])
		}
	}

	// Phase 5: Execute warmup + timed runs with end-to-end and per-stage timing and
	// byte-exact repeatability verification across all graph outputs.
	chainLatencies := make([]float64, 0, runs)
	stageLatencies := make([][]float64, len(stages))
	for i := range stages {
		stageLatencies[i] = make([]float64, 0, runs)
	}

	outNames := make([]string, len(graphOutputs))
	for oi, goBind := range graphOutputs {
		outNames[oi] = goBind.name
	}
	tracker := newMultiRepeatabilityTracker(outNames)
	curOutputs := make([][]byte, len(graphOutputs))

	for r := 0; r < totalRuns; r++ {
		isAlt := resolvedAltInputs != nil && (r%2 == 1)
		curInputs := resolvedInputs
		if isAlt {
			curInputs = resolvedAltInputs
		}

		// Populate all stage inputs sourced from graph-level inputs.
		for i := range stages {
			for _, bind := range stages[i].inputBinds {
				parallelCopy(stages[i].surfaceViews[bind.dstSurfIdx][bind.dstOffset:bind.dstEnd], curInputs[bind.graphInputIdx])
			}
		}

		// In copy mode, poison every stage's output surface with 0xff before executing.
		if !opts.InPlace {
			for i := range stages {
				poisonBytes(stages[i].surfaceViews[stages[i].outIdx])
			}
		}

		chainT0 := time.Now()
		for i := range stages {
			st := &stages[i]
			stT0 := time.Now()
			err := execH16(tr, st.fd, st.surfaceViews, st.loaded.SurfaceCount, opts.InPlace)
			stDT := float64(time.Since(stT0).Nanoseconds()) / 1e6
			if err != nil {
				return nil, ChainReport{}, fmt.Errorf("stage %q DRM_IOCTL_ANE_H16_EXEC (%s run %d): %w", st.name, mode, r+1, err)
			}
			if r >= warmup {
				stageLatencies[i] = append(stageLatencies[i], stDT)
			}

			// Fan out stage output slices to all downstream stage inputs that reference them.
			outBuf := st.surfaceViews[st.outIdx]
			for _, edge := range st.downstream {
				parallelCopy(stages[edge.dstStageIdx].surfaceViews[edge.dstSurfIdx][edge.dstOffset:edge.dstEnd], outBuf[edge.srcOffset:edge.srcEnd])
			}
		}
		chainDT := float64(time.Since(chainT0).Nanoseconds()) / 1e6
		if r >= warmup {
			chainLatencies = append(chainLatencies, chainDT)
		}

		// Snapshot graph-level outputs once per input variant (so returned bytes never
		// alias mmap/surface buffers after Munmap) and compare directly on subsequent
		// runs without allocating per-run output copies.
		for oi, goBind := range graphOutputs {
			srcOut := stages[goBind.stageIdx].surfaceViews[stages[goBind.stageIdx].outIdx]
			curOutputs[oi] = srcOut[goBind.offset:goBind.end]
		}
		if err := tracker.RecordMany(r, isAlt, curOutputs); err != nil {
			return nil, ChainReport{}, err
		}
	}

	// Phase 6: Compute latency stats, output SHA-256 digests, and optional reference comparisons.
	minMS, medianMS, p95MS, meanMS := ComputeLatencyStats(chainLatencies)
	stageReports := make([]StageReport, len(stages))
	for i, st := range stages {
		sMin, sMed, sP95, sMean := ComputeLatencyStats(stageLatencies[i])
		stageReports[i] = StageReport{
			Name:              st.name,
			SurfaceCount:      st.loaded.SurfaceCount,
			SurfaceSizes:      st.loaded.SurfaceSizes,
			SurfaceDirections: st.loaded.SurfaceDirections,
			LatenciesMS:       stageLatencies[i],
			MinMS:             sMin,
			MedianMS:          sMed,
			P95MS:             sP95,
			MeanMS:            sMean,
		}
	}

	outReports := make([]ChainOutputReport, len(graphOutputs))
	for oi, goBind := range graphOutputs {
		outSHA, altSHA := tracker.Digests(oi)
		var expected []byte
		if oi < len(opts.Expected) {
			expected = opts.Expected[oi]
		}
		compPtr, err := tracker.CompareAt(oi, expected, opts.Atol, opts.Rtol, opts.MaxULP)
		if err != nil {
			return nil, ChainReport{}, err
		}
		outReports[oi] = ChainOutputReport{
			Name:            goBind.name,
			Stage:           goBind.stageName,
			OutputIndex:     goBind.outIndex,
			Offset:          uint64(goBind.offset),
			OutputSize:      uint64(goBind.bytes),
			OutputSHA256:    outSHA,
			AltOutputSHA256: altSHA,
			Comparison:      compPtr,
		}
	}

	report := ChainReport{
		Kind:         ChainKindDAG,
		Verification: manifest.Verification,
		Device:       firstCaps.Path,
		ABIVersion:   firstCaps.ABIVersion,
		ChipFamily:   firstCaps.ChipFamily,
		Mode:         mode,
		Runs:         runs,
		Warmup:       warmup,
		StageCount:   len(stages),
		StageReports: stageReports,
		Outputs:      outReports,
		LatenciesMS:  chainLatencies,
		MinMS:        minMS,
		MedianMS:     medianMS,
		P95MS:        p95MS,
		MeanMS:       meanMS,
		Repeatable:   true,
	}
	return tracker.PrimaryAll(), report, nil
}
