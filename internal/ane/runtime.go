package ane

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"syscall"

	"github.com/aurora-silicon/vane/internal/ref"
)

func alignUpU64(n, align uint64) (uint64, bool) {
	if align == 0 {
		return n, true
	}
	rem := n % align
	if rem == 0 {
		return n, true
	}
	add := align - rem
	if n > ^uint64(0)-add {
		return 0, false
	}
	return n + add, true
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

// strictUnmarshalJSON decodes a single JSON object into dst with DisallowUnknownFields
// and rejects any trailing tokens after the root value.
func strictUnmarshalJSON[T any](data []byte, dst *T, label string) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return fmt.Errorf("%s: %w", label, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return fmt.Errorf("%s: trailing data after JSON object", label)
	}
	return nil
}

// normalizeRunCounts validates timed run and warmup counts (defaulting zero runs
// to 1 for Go zero-value option structs) and returns their sum with strict bounds
// and int overflow checking.
func normalizeRunCounts(runs, warmup int) (normRuns, normWarmup, totalRuns int, err error) {
	if runs < 0 {
		return 0, 0, 0, fmt.Errorf("--runs must be >= 1, got %d", runs)
	}
	if runs == 0 {
		runs = 1
	}
	if warmup < 0 {
		return 0, 0, 0, fmt.Errorf("--warmup must be >= 0, got %d", warmup)
	}
	if runs > math.MaxInt-warmup {
		return 0, 0, 0, fmt.Errorf("warmup (%d) + runs (%d) overflows int", warmup, runs)
	}
	return runs, warmup, warmup + runs, nil
}

// poisonBytes fills b with 0xff to catch stale/unwritten output buffers.
func poisonBytes(b []byte) {
	for i := range b {
		b[i] = 0xff
	}
}

func resolveRelativePath(baseDir, p string) string {
	if p == "" || filepath.IsAbs(p) || baseDir == "" {
		return p
	}
	return filepath.Join(baseDir, p)
}

func labelPrefix(label string) string {
	if label == "" {
		return ""
	}
	return label + " "
}

func execModeString(inPlace bool) string {
	if inPlace {
		return "in-place"
	}
	return "copy"
}

func execH16(tr Transport, fd int, views [][]byte, surfaceCount int, inPlace bool) error {
	if inPlace {
		return tr.H16Exec(fd, nil, surfaceCount, true)
	}
	return tr.H16Exec(fd, views, surfaceCount, false)
}

// hwxAsset holds host-loaded HWX bytes, derived or loaded LOAD sections, and target chip family.
type hwxAsset struct {
	hwxBytes     []byte
	sections     map[uint32][]byte
	expectedChip uint32
}

// loadHWXAsset reads an HWX file relative to baseDir, checks its target chip family,
// and loads LOAD sections from sectionsDirRel or derives them from the HWX bytes.
func loadHWXAsset(baseDir, hwxRel, sectionsDirRel string) (hwxAsset, error) {
	hwxPath := resolveRelativePath(baseDir, hwxRel)
	hwxBytes, err := os.ReadFile(hwxPath)
	if err != nil {
		return hwxAsset{}, fmt.Errorf("read HWX %q: %w", hwxPath, err)
	}
	chip, err := ExpectedChipFromHWX(hwxBytes)
	if err != nil {
		return hwxAsset{}, fmt.Errorf("(%s): %w", hwxPath, err)
	}
	var sections map[uint32][]byte
	if sectionsDirRel != "" {
		secDir := resolveRelativePath(baseDir, sectionsDirRel)
		sections, err = LoadSectionsFromDir(secDir)
	} else {
		sections, err = BuildSectionsFromHWX(hwxBytes)
	}
	if err != nil {
		return hwxAsset{}, fmt.Errorf("load/build sections: %w", err)
	}
	return hwxAsset{
		hwxBytes:     hwxBytes,
		sections:     sections,
		expectedChip: chip,
	}, nil
}

// boPool tracks ABI v1/v2 BO handles and their mmaps on a single fd, guaranteeing
// strict LIFO Munmap-before-BoFree teardown across normal and error exits.
type boEntry struct {
	handle uint32
	mapped []byte
}

type boPool struct {
	tr      Transport
	fd      int
	entries []boEntry
}

func newBOPool(tr Transport, fd int) *boPool {
	return &boPool{tr: tr, fd: fd}
}

func (p *boPool) AllocAndMap(size uint64, label string) (handle uint32, mapped []byte, idx int, err error) {
	if size > uint64(math.MaxInt) {
		return 0, nil, -1, fmt.Errorf("BO_INIT %s (%d bytes): size overflows int", label, size)
	}
	bo, err := p.tr.BoInit(p.fd, size)
	if err != nil {
		return 0, nil, -1, fmt.Errorf("BO_INIT %s (%d bytes): %w", label, size, err)
	}
	idx = len(p.entries)
	p.entries = append(p.entries, boEntry{handle: bo.Handle})
	mm, err := p.tr.Mmap(p.fd, int64(bo.Offset), int(size), syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED)
	if err != nil {
		return 0, nil, -1, fmt.Errorf("mmap %s (%d bytes): %w", label, size, err)
	}
	p.entries[idx].mapped = mm
	return bo.Handle, mm, idx, nil
}

func (p *boPool) Unmap(idx int, label string) error {
	if idx < 0 || idx >= len(p.entries) || p.entries[idx].mapped == nil {
		return nil
	}
	if err := p.tr.Munmap(p.entries[idx].mapped); err != nil {
		return fmt.Errorf("munmap %s: %w", label, err)
	}
	p.entries[idx].mapped = nil
	return nil
}

func (p *boPool) Close() {
	for i := len(p.entries) - 1; i >= 0; i-- {
		if p.entries[i].mapped != nil {
			_ = p.tr.Munmap(p.entries[i].mapped)
			p.entries[i].mapped = nil
		}
	}
	for i := len(p.entries) - 1; i >= 0; i-- {
		_ = p.tr.BoFree(p.fd, p.entries[i].handle)
	}
	p.entries = nil
}

// classifySurfaces validates surface sizes and directions on a loaded ABI v3 program,
// returning input and output surface indices.
func classifySurfaces(loaded LoadedProgram, label string) (inIndices, outIndices []int, err error) {
	pfx := labelPrefix(label)
	if loaded.SurfaceCount < 0 || len(loaded.SurfaceSizes) != loaded.SurfaceCount || len(loaded.SurfaceDirections) != loaded.SurfaceCount {
		return nil, nil, fmt.Errorf("%sinvalid loaded surface metadata (count=%d sizes=%d dirs=%d)",
			pfx, loaded.SurfaceCount, len(loaded.SurfaceSizes), len(loaded.SurfaceDirections))
	}
	for sIdx, dir := range loaded.SurfaceDirections {
		if loaded.SurfaceSizes[sIdx] > uint64(math.MaxInt) {
			return nil, nil, fmt.Errorf("%ssurface %d size %d overflows int", pfx, sIdx, loaded.SurfaceSizes[sIdx])
		}
		switch dir {
		case 1:
			inIndices = append(inIndices, sIdx)
		case 2:
			outIndices = append(outIndices, sIdx)
		default:
			return nil, nil, fmt.Errorf("%ssurface %d invalid direction %d", pfx, sIdx, dir)
		}
	}
	return inIndices, outIndices, nil
}

// surfaceProgramPool owns opened ABI v3 accel fds and surface mmaps, guaranteeing
// strict LIFO Munmap before LIFO Close on teardown.
type surfaceProgramPool struct {
	tr       Transport
	fds      []int
	mappings [][]byte
}

func newSurfaceProgramPool(tr Transport) *surfaceProgramPool {
	return &surfaceProgramPool{tr: tr}
}

func (p *surfaceProgramPool) TrackFD(fd int) {
	p.fds = append(p.fds, fd)
}

func (p *surfaceProgramPool) CheckInPlacePageSize() error {
	psize := p.tr.PageSize()
	if psize != PageSize16K {
		return fmt.Errorf("--in-place requires 16 KiB host page size (%d), got %d", PageSize16K, psize)
	}
	return nil
}

func (p *surfaceProgramPool) PrepareSurfaces(fd int, loaded LoadedProgram, inPlace bool, label string) ([][]byte, error) {
	pfx := labelPrefix(label)
	if loaded.SurfaceCount < 0 || len(loaded.SurfaceSizes) < loaded.SurfaceCount || len(loaded.SurfaceDirections) < loaded.SurfaceCount {
		return nil, fmt.Errorf("%sinvalid loaded surface metadata (count=%d sizes=%d dirs=%d)",
			pfx, loaded.SurfaceCount, len(loaded.SurfaceSizes), len(loaded.SurfaceDirections))
	}
	views := make([][]byte, loaded.SurfaceCount)
	if !inPlace {
		for sIdx := 0; sIdx < loaded.SurfaceCount; sIdx++ {
			sz := loaded.SurfaceSizes[sIdx]
			if sz > uint64(math.MaxInt) {
				return nil, fmt.Errorf("%ssurface %d size %d overflows int", pfx, sIdx, sz)
			}
			views[sIdx] = make([]byte, int(sz))
		}
		return views, nil
	}
	for sIdx := 0; sIdx < loaded.SurfaceCount; sIdx++ {
		sz := loaded.SurfaceSizes[sIdx]
		mapLen, ok := alignUpU64(sz, PageSize16K)
		if !ok || mapLen > uint64(math.MaxInt) {
			return nil, fmt.Errorf("%ssurface %d mmap size %d overflows int", pfx, sIdx, sz)
		}
		prot := syscall.PROT_READ
		if loaded.SurfaceDirections[sIdx] == 1 {
			prot = syscall.PROT_READ | syscall.PROT_WRITE
		}
		mm, err := p.tr.Mmap(fd, MmapOffset(sIdx), int(mapLen), prot, syscall.MAP_SHARED)
		if err != nil {
			return nil, fmt.Errorf("%smmap surface %d: %w", pfx, sIdx, err)
		}
		p.mappings = append(p.mappings, mm)
		views[sIdx] = mm[:int(sz)]
	}
	return views, nil
}

func (p *surfaceProgramPool) Close() {
	for i := len(p.mappings) - 1; i >= 0; i-- {
		_ = p.tr.Munmap(p.mappings[i])
	}
	p.mappings = nil
	for i := len(p.fds) - 1; i >= 0; i-- {
		_ = p.tr.Close(p.fds[i])
	}
	p.fds = nil
}

// repeatabilityTracker snapshots the first primary and optional first alt-input
// outputs once (avoiding per-run output slice allocations) and verifies byte-exact
// repeatability across all subsequent runs, digests, and optional FP16 comparison.
type repeatabilityTracker struct {
	multi   bool
	names   []string
	primary [][]byte
	alt     [][]byte
}

func newSingleRepeatabilityTracker() *repeatabilityTracker {
	return &repeatabilityTracker{}
}

func newMultiRepeatabilityTracker(names []string) *repeatabilityTracker {
	cp := make([]string, len(names))
	copy(cp, names)
	return &repeatabilityTracker{multi: true, names: cp}
}

func (rt *repeatabilityTracker) compareSlot(runIdx int, isAlt bool, outIdx int, got, want []byte) error {
	if bytes.Equal(got, want) {
		return nil
	}
	s1 := sha256.Sum256(want)
	s2 := sha256.Sum256(got)
	h1 := hex.EncodeToString(s1[:])
	h2 := hex.EncodeToString(s2[:])
	if rt.multi {
		name := ""
		if outIdx >= 0 && outIdx < len(rt.names) {
			name = rt.names[outIdx]
		}
		if isAlt {
			return fmt.Errorf("non-deterministic alt-input output[%d] (%s) on run %d: sha256 %s != first alt run sha256 %s",
				outIdx, name, runIdx+1, h2, h1)
		}
		return fmt.Errorf("non-deterministic output[%d] (%s) on run %d: sha256 %s != run 1 sha256 %s",
			outIdx, name, runIdx+1, h2, h1)
	}
	if isAlt {
		return fmt.Errorf("non-deterministic alt-input output on run %d: sha256 %s != first alt run sha256 %s",
			runIdx+1, h2, h1)
	}
	return fmt.Errorf("non-deterministic output on run %d: sha256 %s != run 1 sha256 %s",
		runIdx+1, h2, h1)
}

func (rt *repeatabilityTracker) RecordOne(runIdx int, isAlt bool, got []byte) error {
	target := &rt.primary
	if isAlt {
		target = &rt.alt
	}
	if *target == nil {
		cp := make([]byte, len(got))
		parallelCopy(cp, got)
		*target = [][]byte{cp}
		return nil
	}
	return rt.compareSlot(runIdx, isAlt, 0, got, (*target)[0])
}

func (rt *repeatabilityTracker) RecordMany(runIdx int, isAlt bool, outputs [][]byte) error {
	if rt.multi && len(outputs) != len(rt.names) {
		return fmt.Errorf("repeatability tracker expected %d outputs, got %d", len(rt.names), len(outputs))
	}
	target := &rt.primary
	if isAlt {
		target = &rt.alt
	}
	if *target == nil {
		snap := make([][]byte, len(outputs))
		for i, out := range outputs {
			cp := make([]byte, len(out))
			parallelCopy(cp, out)
			snap[i] = cp
		}
		*target = snap
		return nil
	}
	baseline := *target
	if len(outputs) != len(baseline) {
		return fmt.Errorf("repeatability tracker output count changed: got %d, want %d", len(outputs), len(baseline))
	}
	for i, out := range outputs {
		if err := rt.compareSlot(runIdx, isAlt, i, out, baseline[i]); err != nil {
			return err
		}
	}
	return nil
}

func (rt *repeatabilityTracker) Primary() []byte {
	if len(rt.primary) == 0 {
		return nil
	}
	return rt.primary[0]
}

func (rt *repeatabilityTracker) Alt() []byte {
	if len(rt.alt) == 0 {
		return nil
	}
	return rt.alt[0]
}

func (rt *repeatabilityTracker) PrimaryAll() [][]byte {
	return rt.primary
}

func (rt *repeatabilityTracker) Digests(i int) (primarySHA, altSHA string) {
	if i >= 0 && i < len(rt.primary) {
		s := sha256.Sum256(rt.primary[i])
		primarySHA = hex.EncodeToString(s[:])
	}
	if i >= 0 && i < len(rt.alt) {
		as := sha256.Sum256(rt.alt[i])
		altSHA = hex.EncodeToString(as[:])
	}
	return primarySHA, altSHA
}

func (rt *repeatabilityTracker) CompareOne(expected []byte, atol, rtol float64, maxULP *int) (*ref.ComparisonResult, error) {
	if expected == nil {
		return nil, nil
	}
	comp, err := ref.CompareFP16Bytes(rt.Primary(), expected, atol, rtol, maxULP)
	if err != nil {
		return nil, fmt.Errorf("reference comparison failed: %w", err)
	}
	return &comp, nil
}

func (rt *repeatabilityTracker) CompareAt(i int, expected []byte, atol, rtol float64, maxULP *int) (*ref.ComparisonResult, error) {
	if expected == nil {
		return nil, nil
	}
	if i < 0 || i >= len(rt.primary) {
		return nil, fmt.Errorf("repeatability output index %d out of range [0, %d)", i, len(rt.primary))
	}
	comp, err := ref.CompareFP16Bytes(rt.primary[i], expected, atol, rtol, maxULP)
	if err != nil {
		name := ""
		if i >= 0 && i < len(rt.names) {
			name = rt.names[i]
		}
		return nil, fmt.Errorf("reference comparison failed for output[%d] (%s): %w", i, name, err)
	}
	return &comp, nil
}
