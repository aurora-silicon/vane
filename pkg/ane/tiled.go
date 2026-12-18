package ane

import (
	internalane "github.com/aurora-silicon/vane/internal/ane"
)

// 2D spatial tile manifest and border constants.
const (
	TileManifestVersion = internalane.TileManifestVersion
	TileRowAlign        = internalane.TileRowAlign
	TileBorderZero      = internalane.TileBorderZero
	TileBorderEdge      = internalane.TileBorderEdge
)

// Spatial tile manifest and execution report types aliased directly from internal/ane.
type (
	TileTensorSpec    = internalane.TileTensorSpec
	TileProgramSpec   = internalane.TileProgramSpec
	TileSpec          = internalane.TileSpec
	TileManifest      = internalane.TileManifest
	TiledExecOptions  = internalane.TiledExecOptions
	TileProgramReport = internalane.TileProgramReport
	TileReport        = internalane.TileReport
	TiledReport       = internalane.TiledReport
)

// LoadTileManifest reads and parses a 2D spatial tile manifest JSON file from disk.
func LoadTileManifest(path string) (*TileManifest, error) {
	return internalane.LoadTileManifest(path)
}

// ParseTileManifest decodes a unified v2 chain.json with kind="spatial_tile",
// records baseDir for resolving relative HWX paths, and validates all invariants.
func ParseTileManifest(data []byte, baseDir string) (*TileManifest, error) {
	return internalane.ParseTileManifest(data, baseDir)
}

// ValidateTileManifest enforces schema, overflow-checked strides, program references,
// crop/placement bounds, and exact non-overlapping partition coverage of the output frame.
func ValidateTileManifest(m *TileManifest) error {
	return internalane.ValidateTileManifest(m)
}

// ExtractTileInput extracts one tile's 64-byte row-aligned FP16 input surface from a
// full-frame [1, C, H, W] FP16 surface into dst.
func ExtractTileInput(
	fullInput []byte,
	tile TileSpec,
	prog TileProgramSpec,
	inSpec TileTensorSpec,
	borderMode string,
	dst []byte,
) error {
	return internalane.ExtractTileInput(fullInput, tile, prog, inSpec, borderMode, dst)
}

// StitchTileOutput copies the valid cropped region from a tile's 64-byte row-aligned
// FP16 output surface into the full-frame [1, C, H, W] FP16 output surface fullOut.
func StitchTileOutput(
	tileOut []byte,
	tile TileSpec,
	prog TileProgramSpec,
	outSpec TileTensorSpec,
	fullOut []byte,
) error {
	return internalane.StitchTileOutput(tileOut, tile, prog, outSpec, fullOut)
}

// ExecuteTiled pre-loads every unique ABI v3 HWX tile program once onto its own /dev/accel
// file descriptor and executes the validated 2D spatial tile grid.
func ExecuteTiled(tr Transport, manifest *TileManifest, input []byte, opts TiledExecOptions) ([]byte, TiledReport, error) {
	return internalane.ExecuteTiled(tr, manifest, input, opts)
}
