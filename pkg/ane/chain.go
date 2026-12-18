package ane

import (
	internalane "github.com/aurora-silicon/vane/internal/ane"
)

// Unified v2 chain manifest schema and verification constants.
const (
	ChainManifestVersionV2           = internalane.ChainManifestVersionV2
	ChainKindDAG                     = internalane.ChainKindDAG
	ChainKindSpatialTile             = internalane.ChainKindSpatialTile
	ChainVerificationSemantic        = internalane.ChainVerificationSemantic
	ChainVerificationSemanticPostPTQ = internalane.ChainVerificationSemanticPostPTQ
)

// Chain manifest, prepared runtime, and execution report types aliased directly
// from internal/ane.
type (
	ChainManifest         = internalane.ChainManifest
	ChainInputSpec        = internalane.ChainInputSpec
	ChainPackedInputSlot  = internalane.ChainPackedInputSlot
	ChainStageInputSource = internalane.ChainStageInputSource
	ChainStageSpec        = internalane.ChainStageSpec
	ChainOutputSpec       = internalane.ChainOutputSpec
	ChainPrepareOptions   = internalane.ChainPrepareOptions
	ChainExecOptions      = internalane.ChainExecOptions
	PreparedChain         = internalane.PreparedChain
	StageLogicalOutput    = internalane.StageLogicalOutput
	StageManifestMeta     = internalane.StageManifestMeta
	StageReport           = internalane.StageReport
	ChainOutputReport     = internalane.ChainOutputReport
	ChainReport           = internalane.ChainReport
)

// LoadChainManifest reads and parses a chain manifest JSON file from disk.
func LoadChainManifest(path string) (*ChainManifest, error) {
	return internalane.LoadChainManifest(path)
}

// ParseChainManifest decodes a JSON chain manifest, records baseDir for resolving
// relative stage paths, and validates the manifest structure.
func ParseChainManifest(data []byte, baseDir string) (*ChainManifest, error) {
	return internalane.ParseChainManifest(data, baseDir)
}

// ValidateChainManifest enforces v2 schema, uniqueness, bounds, non-mixing of
// dag/spatial_tile fields, and topological DAG order or exact tile partition coverage.
func ValidateChainManifest(m *ChainManifest) error {
	return internalane.ValidateChainManifest(m)
}

// LoadStageManifestMeta reads a compiled stage or HWX manifest JSON file and returns
// its verification tag, input precondition flags, and validated logical output slices.
func LoadStageManifestMeta(path string) (StageManifestMeta, error) {
	return internalane.LoadStageManifestMeta(path)
}

// LoadStageOutputsManifest reads a compiled stage or HWX manifest JSON file and
// validates its logical output slices.
func LoadStageOutputsManifest(path string) ([]StageLogicalOutput, error) {
	return internalane.LoadStageOutputsManifest(path)
}

// PrepareChain validates a DAG ChainManifest, opens one /dev/accel file descriptor per
// stage, pre-loads all HWX programs, binds surfaces (in-place mmap or copy-mode buffers),
// zero-initializes packed input surfaces, and uploads bundled static constants once.
// On any error, all partially opened descriptors and mappings are cleaned up before returning.
func PrepareChain(tr Transport, manifest *ChainManifest, opts ChainPrepareOptions) (*PreparedChain, error) {
	return internalane.PrepareChain(tr, manifest, opts)
}

// ExecuteChain pre-loads every ABI v3 HWX stage on its own /dev/accel file descriptor
// and executes the validated stage DAG (or spatial_tile grid) for opts.Warmup warmup
// runs followed by opts.Runs timed runs in either copy mode or in-place mmap mode.
func ExecuteChain(tr Transport, manifest *ChainManifest, inputs [][]byte, opts ChainExecOptions) ([][]byte, ChainReport, error) {
	return internalane.ExecuteChain(tr, manifest, inputs, opts)
}

// ValidateFP16Inputs enforces the manifest's requires_non_nan_inputs and
// requires_ne_norm_inputs preconditions on runtime FP16 surface buffers.
func ValidateFP16Inputs(inputs [][]byte, reqNonNaN, reqNeNorm bool, label string) error {
	return internalane.ValidateFP16Inputs(inputs, reqNonNaN, reqNeNorm, label)
}

// CheckedSliceRange validates that [offset, offset+size) is a positive-length,
// non-overflowing byte slice within a buffer of length bufLen, returning offset+size.
func CheckedSliceRange(offset, size, bufLen int) (int, error) {
	return internalane.CheckedSliceRange(offset, size, bufLen)
}
