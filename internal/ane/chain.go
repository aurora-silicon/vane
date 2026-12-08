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
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"syscall"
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

// ChainManifestVersion is the only supported chain manifest schema version.
const ChainManifestVersion = 1

// ChainInputSpec declares one graph-level input tensor for a multi-stage HWX chain.
type ChainInputSpec struct {
	Name  string `json:"name,omitempty"`
	Bytes int    `json:"bytes,omitempty"`
}

// ChainStageInputSource binds one stage input surface to either a graph-level input
// ("input") or an earlier stage's logical output ("stage").
type ChainStageInputSource struct {
	From   string `json:"from"`
	Index  int    `json:"index,omitempty"`
	Stage  string `json:"stage,omitempty"`
	Output int    `json:"output,omitempty"`
}

// ChainStageSpec describes one ABI v3 HWX stage in topological execution order.
type ChainStageSpec struct {
	Name        string                  `json:"name"`
	HWX         string                  `json:"hwx"`
	SectionsDir string                  `json:"sections_dir,omitempty"`
	Manifest    string                  `json:"manifest,omitempty"`
	Inputs      []ChainStageInputSource `json:"inputs"`
}

// ChainOutputSpec selects one logical stage output as a graph-level chain output.
type ChainOutputSpec struct {
	Name   string `json:"name,omitempty"`
	Stage  string `json:"stage"`
	Output int    `json:"output,omitempty"`
}

// ChainManifest describes a topological DAG of ABI v3 HWX stages.
type ChainManifest struct {
	Version int               `json:"version"`
	Inputs  []ChainInputSpec  `json:"inputs"`
	Stages  []ChainStageSpec  `json:"stages"`
	Outputs []ChainOutputSpec `json:"outputs"`
	BaseDir string            `json:"-"`
}

// ChainExecOptions configures multi-stage chain execution and optional reference checking.
type ChainExecOptions struct {
	Device    string
	Runs      int
	Warmup    int
	InPlace   bool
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

// ChainReport summarizes multi-stage execution, per-stage and end-to-end latencies,
// repeatability, and optional per-output reference comparison.
type ChainReport struct {
	Device       string              `json:"device"`
	ABIVersion   uint32              `json:"abi_version"`
	ChipFamily   uint32              `json:"chip_family"`
	Mode         string              `json:"mode"`
	Runs         int                 `json:"runs"`
	Warmup       int                 `json:"warmup"`
	StageCount   int                 `json:"stage_count"`
	StageReports []StageReport       `json:"stages"`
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
	Outputs []stageManifestOutputJSON `json:"outputs"`
}

// ValidateChainManifest enforces schema, uniqueness, bounds, and topological DAG order.
func ValidateChainManifest(m *ChainManifest) error {
	if m == nil {
		return errors.New("nil ChainManifest")
	}
	if m.Version != ChainManifestVersion {
		return fmt.Errorf("chain manifest version %d unsupported (expected %d)", m.Version, ChainManifestVersion)
	}
	if len(m.Inputs) == 0 {
		return errors.New("chain manifest must declare at least 1 input")
	}
	for i, inp := range m.Inputs {
		if inp.Bytes < 0 {
			return fmt.Errorf("chain manifest inputs[%d] (%s) bytes %d must be non-negative", i, inp.Name, inp.Bytes)
		}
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
				if src.Stage != "" || src.Output != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"input\" must not set stage or output", st.Name, k)
				}
				if src.Index < 0 || src.Index >= len(m.Inputs) {
					return fmt.Errorf("chain manifest stage %q inputs[%d] input index %d out of range [0, %d)", st.Name, k, src.Index, len(m.Inputs))
				}
			case "stage":
				if src.Stage == "" {
					return fmt.Errorf("chain manifest stage %q inputs[%d] missing source stage name", st.Name, k)
				}
				if src.Index != 0 {
					return fmt.Errorf("chain manifest stage %q inputs[%d] with from=\"stage\" must not set index", st.Name, k)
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
			default:
				return fmt.Errorf("chain manifest stage %q inputs[%d] invalid from %q (expected \"input\" or \"stage\")", st.Name, k, src.From)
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
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&m); err != nil {
		return nil, fmt.Errorf("parse chain manifest: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, errors.New("parse chain manifest: trailing data after JSON object")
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

func resolveChainPath(baseDir, p string) string {
	if p == "" || filepath.IsAbs(p) || baseDir == "" {
		return p
	}
	return filepath.Join(baseDir, p)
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

// LoadStageOutputsManifest reads a compiled stage or HWX manifest JSON file and
// validates its logical output slices (64-byte alignment, positive byte size,
// int overflow, and pairwise non-overlap).
func LoadStageOutputsManifest(path string) ([]StageLogicalOutput, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read stage manifest %q: %w", path, err)
	}
	var man stageManifestJSON
	if err := json.Unmarshal(raw, &man); err != nil {
		return nil, fmt.Errorf("parse stage manifest %q: %w", path, err)
	}
	if len(man.Outputs) == 0 {
		return nil, nil
	}
	outs := make([]StageLogicalOutput, len(man.Outputs))
	for i, spec := range man.Outputs {
		if spec.Offset < 0 || spec.Offset%64 != 0 {
			return nil, fmt.Errorf("stage manifest %q output[%d] (%s) offset %d must be non-negative and 64-byte aligned", path, i, spec.Name, spec.Offset)
		}
		if spec.Bytes <= 0 {
			return nil, fmt.Errorf("stage manifest %q output[%d] (%s) bytes %d must be positive", path, i, spec.Name, spec.Bytes)
		}
		if spec.Offset > math.MaxInt-spec.Bytes {
			return nil, fmt.Errorf("stage manifest %q output[%d] (%s) range offset=%d bytes=%d overflows int", path, i, spec.Name, spec.Offset, spec.Bytes)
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
				return nil, fmt.Errorf("stage manifest %q outputs[%d] (%s) [%d,%d) and [%d] (%s) [%d,%d) overlap",
					path, i, outs[i].Name, outs[i].Offset, outs[i].End,
					j, outs[j].Name, outs[j].Offset, outs[j].End)
			}
		}
	}
	return outs, nil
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

	runs := opts.Runs
	if runs < 0 {
		return nil, ChainReport{}, fmt.Errorf("--runs must be >= 1, got %d", runs)
	}
	if runs == 0 {
		runs = 1
	}
	warmup := opts.Warmup
	if warmup < 0 {
		return nil, ChainReport{}, fmt.Errorf("--warmup must be >= 0, got %d", warmup)
	}
	if warmup > math.MaxInt-runs {
		return nil, ChainReport{}, fmt.Errorf("warmup (%d) + runs (%d) overflows int", warmup, runs)
	}
	totalRuns := warmup + runs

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

	// Phase 1: Host-side stage asset loading and static chip/manifest validation
	// before opening any /dev/accel device.
	type preparedStage struct {
		spec            ChainStageSpec
		hwxBytes        []byte
		sections        map[uint32][]byte
		manifestOutputs []StageLogicalOutput
	}

	prepared := make([]preparedStage, len(manifest.Stages))
	stageByName := make(map[string]int, len(manifest.Stages))
	var expectedChip uint32
	for i, st := range manifest.Stages {
		stageByName[st.Name] = i
		hwxPath := resolveChainPath(manifest.BaseDir, st.HWX)
		hwxBytes, err := os.ReadFile(hwxPath)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q read HWX %q: %w", st.Name, hwxPath, err)
		}
		chip, err := ExpectedChipFromHWX(hwxBytes)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q (%s): %w", st.Name, hwxPath, err)
		}
		if i == 0 {
			expectedChip = chip
		} else if chip != expectedChip {
			return nil, ChainReport{}, fmt.Errorf("mixed chip families in chain: stage %q targets H%d, expected H%d (from stage %q)",
				st.Name, chip, expectedChip, manifest.Stages[0].Name)
		}

		var sections map[uint32][]byte
		if st.SectionsDir != "" {
			secDir := resolveChainPath(manifest.BaseDir, st.SectionsDir)
			sections, err = LoadSectionsFromDir(secDir)
		} else {
			sections, err = BuildSectionsFromHWX(hwxBytes)
		}
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q load/build sections: %w", st.Name, err)
		}

		var manOuts []StageLogicalOutput
		if st.Manifest != "" {
			manPath := resolveChainPath(manifest.BaseDir, st.Manifest)
			manOuts, err = LoadStageOutputsManifest(manPath)
			if err != nil {
				return nil, ChainReport{}, fmt.Errorf("stage %q: %w", st.Name, err)
			}
		}

		prepared[i] = preparedStage{
			spec:            st,
			hwxBytes:        hwxBytes,
			sections:        sections,
			manifestOutputs: manOuts,
		}
	}

	// Phase 2: Open one /dev/accel fd per stage and pre-load all HWX programs up front.
	// Defer closing every opened fd (in reverse order) so cleanup is guaranteed on all paths.
	openedFDs := make([]int, 0, len(prepared))
	defer func() {
		for i := len(openedFDs) - 1; i >= 0; i-- {
			_ = tr.Close(openedFDs[i])
		}
	}()

	type downstreamCopy struct {
		dstStageIdx int
		dstSurfIdx  int
		srcOffset   int
		srcEnd      int
	}
	type graphInputBind struct {
		graphInputIdx int
		dstSurfIdx    int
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
		openedFDs = append(openedFDs, fd)
		if i == 0 {
			firstCaps = caps
			targetDevice = caps.Path
		}

		loaded, err := LoadProgram(tr, fd, ps.hwxBytes, ps.sections)
		if err != nil {
			return nil, ChainReport{}, fmt.Errorf("stage %q load program: %w", ps.spec.Name, err)
		}

		var inIndices []int
		outIdx := -1
		outCount := 0
		for sIdx, dir := range loaded.SurfaceDirections {
			if loaded.SurfaceSizes[sIdx] > uint64(math.MaxInt) {
				return nil, ChainReport{}, fmt.Errorf("stage %q surface %d size %d overflows int", ps.spec.Name, sIdx, loaded.SurfaceSizes[sIdx])
			}
			switch dir {
			case 1:
				inIndices = append(inIndices, sIdx)
			case 2:
				outIdx = sIdx
				outCount++
			default:
				return nil, ChainReport{}, fmt.Errorf("stage %q surface %d invalid direction %d", ps.spec.Name, sIdx, dir)
			}
		}
		if outCount != 1 || outIdx < 0 {
			return nil, ChainReport{}, fmt.Errorf("stage %q ABI v3 program must have exactly 1 output surface, got %d", ps.spec.Name, outCount)
		}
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
			surfaceViews:   make([][]byte, loaded.SurfaceCount),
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
					srcOffset:   lo.Offset,
					srcEnd:      lo.End,
				})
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
	// Registered AFTER openedFDs defer so all Munmap calls execute before any Close call.
	var mappings [][]byte
	defer func() {
		for i := len(mappings) - 1; i >= 0; i-- {
			_ = tr.Munmap(mappings[i])
		}
	}()

	mode := "copy"
	if opts.InPlace {
		mode = "in-place"
		psize := tr.PageSize()
		if psize != PageSize16K {
			return nil, ChainReport{}, fmt.Errorf("--in-place requires 16 KiB host page size (%d), got %d", PageSize16K, psize)
		}
		for i := range stages {
			st := &stages[i]
			for sIdx := 0; sIdx < st.loaded.SurfaceCount; sIdx++ {
				sz := st.loaded.SurfaceSizes[sIdx]
				mapLen, ok := alignUpU64(sz, PageSize16K)
				if !ok || mapLen > uint64(math.MaxInt) {
					return nil, ChainReport{}, fmt.Errorf("stage %q surface %d mmap size %d overflows int", st.name, sIdx, sz)
				}
				prot := syscall.PROT_READ
				if st.loaded.SurfaceDirections[sIdx] == 1 {
					prot = syscall.PROT_READ | syscall.PROT_WRITE
				}
				mm, err := tr.Mmap(st.fd, MmapOffset(sIdx), int(mapLen), prot, syscall.MAP_SHARED)
				if err != nil {
					return nil, ChainReport{}, fmt.Errorf("stage %q mmap surface %d: %w", st.name, sIdx, err)
				}
				mappings = append(mappings, mm)
				st.surfaceViews[sIdx] = mm[:int(sz)]
			}
		}
	} else {
		for i := range stages {
			st := &stages[i]
			for sIdx := 0; sIdx < st.loaded.SurfaceCount; sIdx++ {
				st.surfaceViews[sIdx] = make([]byte, int(st.loaded.SurfaceSizes[sIdx]))
			}
		}
	}

	// Phase 5: Execute warmup + timed runs with end-to-end and per-stage timing and
	// byte-exact repeatability verification across all graph outputs.
	chainLatencies := make([]float64, 0, runs)
	stageLatencies := make([][]float64, len(stages))
	for i := range stages {
		stageLatencies[i] = make([]float64, 0, runs)
	}

	var firstOutputs [][]byte
	var firstAltOutputs [][]byte

	for r := 0; r < totalRuns; r++ {
		isAlt := resolvedAltInputs != nil && (r%2 == 1)
		curInputs := resolvedInputs
		if isAlt {
			curInputs = resolvedAltInputs
		}

		// Populate all stage inputs sourced from graph-level inputs.
		for i := range stages {
			for _, bind := range stages[i].inputBinds {
				parallelCopy(stages[i].surfaceViews[bind.dstSurfIdx], curInputs[bind.graphInputIdx])
			}
		}

		// In copy mode, poison every stage's output surface with 0xff before executing.
		if !opts.InPlace {
			for i := range stages {
				outBuf := stages[i].surfaceViews[stages[i].outIdx]
				for j := range outBuf {
					outBuf[j] = 0xff
				}
			}
		}

		chainT0 := time.Now()
		for i := range stages {
			st := &stages[i]
			stT0 := time.Now()
			var err error
			if opts.InPlace {
				err = tr.H16Exec(st.fd, nil, st.loaded.SurfaceCount, true)
			} else {
				err = tr.H16Exec(st.fd, st.surfaceViews, st.loaded.SurfaceCount, false)
			}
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
				parallelCopy(stages[edge.dstStageIdx].surfaceViews[edge.dstSurfIdx], outBuf[edge.srcOffset:edge.srcEnd])
			}
		}
		chainDT := float64(time.Since(chainT0).Nanoseconds()) / 1e6
		if r >= warmup {
			chainLatencies = append(chainLatencies, chainDT)
		}

		// Snapshot graph-level outputs once per input variant (so returned bytes never
		// alias mmap/surface buffers after Munmap) and compare directly on subsequent
		// runs without allocating per-run output copies.
		if isAlt {
			if firstAltOutputs == nil {
				firstAltOutputs = make([][]byte, len(graphOutputs))
				for oi, goBind := range graphOutputs {
					srcOut := stages[goBind.stageIdx].surfaceViews[stages[goBind.stageIdx].outIdx]
					cp := make([]byte, goBind.bytes)
					parallelCopy(cp, srcOut[goBind.offset:goBind.end])
					firstAltOutputs[oi] = cp
				}
			} else {
				for oi, goBind := range graphOutputs {
					srcOut := stages[goBind.stageIdx].surfaceViews[stages[goBind.stageIdx].outIdx]
					got := srcOut[goBind.offset:goBind.end]
					if !bytes.Equal(got, firstAltOutputs[oi]) {
						s1 := sha256.Sum256(firstAltOutputs[oi])
						s2 := sha256.Sum256(got)
						return nil, ChainReport{}, fmt.Errorf("non-deterministic alt-input output[%d] (%s) on run %d: sha256 %s != first alt run sha256 %s",
							oi, goBind.name, r+1, hex.EncodeToString(s2[:]), hex.EncodeToString(s1[:]))
					}
				}
			}
		} else {
			if firstOutputs == nil {
				firstOutputs = make([][]byte, len(graphOutputs))
				for oi, goBind := range graphOutputs {
					srcOut := stages[goBind.stageIdx].surfaceViews[stages[goBind.stageIdx].outIdx]
					cp := make([]byte, goBind.bytes)
					parallelCopy(cp, srcOut[goBind.offset:goBind.end])
					firstOutputs[oi] = cp
				}
			} else {
				for oi, goBind := range graphOutputs {
					srcOut := stages[goBind.stageIdx].surfaceViews[stages[goBind.stageIdx].outIdx]
					got := srcOut[goBind.offset:goBind.end]
					if !bytes.Equal(got, firstOutputs[oi]) {
						s1 := sha256.Sum256(firstOutputs[oi])
						s2 := sha256.Sum256(got)
						return nil, ChainReport{}, fmt.Errorf("non-deterministic output[%d] (%s) on run %d: sha256 %s != run 1 sha256 %s",
							oi, goBind.name, r+1, hex.EncodeToString(s2[:]), hex.EncodeToString(s1[:]))
					}
				}
			}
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
		sum := sha256.Sum256(firstOutputs[oi])
		var altSHA string
		if firstAltOutputs != nil {
			as := sha256.Sum256(firstAltOutputs[oi])
			altSHA = hex.EncodeToString(as[:])
		}
		var compPtr *ref.ComparisonResult
		if oi < len(opts.Expected) && opts.Expected[oi] != nil {
			comp, err := ref.CompareFP16Bytes(firstOutputs[oi], opts.Expected[oi], opts.Atol, opts.Rtol, opts.MaxULP)
			if err != nil {
				return nil, ChainReport{}, fmt.Errorf("reference comparison failed for output[%d] (%s): %w", oi, goBind.name, err)
			}
			compPtr = &comp
		}
		outReports[oi] = ChainOutputReport{
			Name:            goBind.name,
			Stage:           goBind.stageName,
			OutputIndex:     goBind.outIndex,
			Offset:          uint64(goBind.offset),
			OutputSize:      uint64(goBind.bytes),
			OutputSHA256:    hex.EncodeToString(sum[:]),
			AltOutputSHA256: altSHA,
			Comparison:      compPtr,
		}
	}

	report := ChainReport{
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
	return firstOutputs, report, nil
}
