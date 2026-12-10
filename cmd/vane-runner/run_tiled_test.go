package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/ref"
)

type cliTiledTransport struct {
	*ane.MockTransport
	fdToProg    map[int]int
	nextProgIdx int
	openFDs     map[int]bool
	activeMmaps int
	loadCount   int
	execCount   int
	progFn      func(progIdx int, input []byte) []byte
}

func newCLITiledTransport(devs map[string]ane.MockDeviceSpec, fn func(progIdx int, input []byte) []byte) *cliTiledTransport {
	return &cliTiledTransport{
		MockTransport: ane.NewMockTransport(devs, nil),
		fdToProg:      map[int]int{},
		openFDs:       map[int]bool{},
		progFn:        fn,
	}
}

func (c *cliTiledTransport) Open(path string) (int, error) {
	fd, err := c.MockTransport.Open(path)
	if err == nil {
		c.openFDs[fd] = true
	}
	return fd, err
}

func (c *cliTiledTransport) Close(fd int) error {
	delete(c.openFDs, fd)
	return c.MockTransport.Close(fd)
}

func (c *cliTiledTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	b, err := c.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil {
		c.activeMmaps++
	}
	return b, err
}

func (c *cliTiledTransport) Munmap(b []byte) error {
	c.activeMmaps--
	return c.MockTransport.Munmap(b)
}

func (c *cliTiledTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (ane.H16LoadArgs, error) {
	c.loadCount++
	args, err := c.MockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		c.fdToProg[fd] = c.nextProgIdx
		c.nextProgIdx++
	}
	return args, err
}

func (c *cliTiledTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	c.execCount++
	pIdx, ok := c.fdToProg[fd]
	if !ok {
		return syscall.EINVAL
	}
	if c.progFn != nil {
		c.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
			return c.progFn(pIdx, inputs[0])
		}
	}
	return c.MockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func buildTestTiledFixture(t *testing.T) (manifestPath, inPath, altInPath, expPath string, wantOut []byte) {
	t.Helper()
	dir := t.TempDir()
	mustWrite := func(rel string, data []byte) string {
		p := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	// Full tensor: C=2, H=8, W=8 (row_stride=64), 2x2 grid with halo=1 -> tile 6x6.
	const C, fullH, fullW = 2, 8, 8
	const tileH, tileW = 6, 6
	tileRS := ref.AlignUp(tileW*2, 64)
	tileBytes := uint64(C * tileH * tileRS)

	tileHWX := makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{
		{dir: 1, size: tileBytes},
		{dir: 2, size: tileBytes},
	})
	mustWrite("prog/tile.hwx", tileHWX)

	manifestJSON := fmt.Sprintf(`{
		"version": 2,
		"kind": "spatial_tile",
		"verification": "semantic",
		"input":  {"name": "x", "c": %d, "h": %d, "w": %d},
		"output": {"name": "y", "c": %d, "h": %d, "w": %d},
		"border_mode": "zero",
		"programs": [
			{"name": "tile_prog", "hwx": "prog/tile.hwx", "in_h": %d, "in_w": %d, "out_h": %d, "out_w": %d}
		],
		"tiles": [
			{"name": "tl", "program": "tile_prog", "in_y0": -1, "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 0, "out_h": 4, "out_w": 4},
			{"name": "tr", "program": "tile_prog", "in_y0": -1, "in_x0": 3,  "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 4, "out_h": 4, "out_w": 4},
			{"name": "bl", "program": "tile_prog", "in_y0": 3,  "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 4, "out_x0": 0, "out_h": 4, "out_w": 4},
			{"name": "br", "program": "tile_prog", "in_y0": 3,  "in_x0": 3,  "crop_y": 1, "crop_x": 1, "out_y0": 4, "out_x0": 4, "out_h": 4, "out_w": 4}
		]
	}`, C, fullH, fullW, C, fullH, fullW, tileH, tileW, tileH, tileW)
	manifestPath = mustWrite("tiled.json", []byte(manifestJSON))

	inT, _ := ref.NewTensor(1, C, fullH, fullW)
	altT, _ := ref.NewTensor(1, C, fullH, fullW)
	outT, _ := ref.NewTensor(1, C, fullH, fullW)
	for ci := 0; ci < C; ci++ {
		for hi := 0; hi < fullH; hi++ {
			for wi := 0; wi < fullW; wi++ {
				v := float64(ci*10+hi+wi+1) * 0.25
				inT.Data[inT.Index(0, ci, hi, wi)] = fp16.FromFloat64(v)
				altT.Data[altT.Index(0, ci, hi, wi)] = fp16.FromFloat64(v + 0.5)
				outT.Data[outT.Index(0, ci, hi, wi)] = fp16.FromFloat64(v*2.0 + 1.0)
			}
		}
	}
	fullRS := ref.AlignUp(fullW*2, 64)
	inBytes, err := ref.PackSurface(inT, 0, 0, fullRS, 0)
	if err != nil {
		t.Fatal(err)
	}
	altBytes, err := ref.PackSurface(altT, 0, 0, fullRS, 0)
	if err != nil {
		t.Fatal(err)
	}
	wantOut, err = ref.PackSurface(outT, 0, 0, fullRS, 0)
	if err != nil {
		t.Fatal(err)
	}

	inPath = mustWrite("x.bin", inBytes)
	altInPath = mustWrite("x_alt.bin", altBytes)
	expPath = mustWrite("exp.bin", wantOut)
	return manifestPath, inPath, altInPath, expPath, wantOut
}

func makeTiledScaleBiasFn() func(progIdx int, input []byte) []byte {
	return func(_ int, input []byte) []byte {
		vals, _ := fp16.DecodeLE(input)
		out := make([]uint16, len(vals))
		for i, u := range vals {
			out[i] = fp16.FromFloat64(fp16.ToFloat64(u)*2.0 + 1.0)
		}
		return fp16.EncodeLE(out)
	}
}

func TestRunTiledCLIHappyPathCopyInPlaceExpectedAndJSON(t *testing.T) {
	manifestPath, inPath, altInPath, expPath, wantOut := buildTestTiledFixture(t)
	tmp := t.TempDir()
	outPath := filepath.Join(tmp, "out.bin")
	jsonPath := filepath.Join(tmp, "report.json")
	badExpPath := filepath.Join(tmp, "bad_exp.bin")
	badExp := make([]byte, len(wantOut))
	copy(badExp, wantOut)
	badExp[0] ^= 0x3f
	_ = os.WriteFile(badExpPath, badExp, 0o644)

	// 1. Copy mode + --json + --json-out + --output-out + --expected (pass) + --alt-input + --warmup + --runs
	tr := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--alt-input", altInPath,
		"--output-out", outPath,
		"--expected", expPath,
		"--warmup", "1",
		"--runs", "4",
		"--max-ulp", "0",
		"--json",
		"--json-out", jsonPath,
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled failed rc=%d stderr=%s", rc, stderr.String())
	}

	var rep ane.TiledReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse run-tiled JSON: %v\nstdout=%s", err, stdout.String())
	}
	if rep.Mode != "copy" || rep.BorderMode != "zero" || rep.ABIVersion != ane.ABIV3 || rep.ChipFamily != ane.ChipH17 ||
		rep.ProgramCount != 1 || rep.TileCount != 4 || rep.Warmup != 1 || rep.Runs != 4 || !rep.Repeatable {
		t.Fatalf("unexpected TiledReport header: %+v", rep)
	}
	if len(rep.LatenciesMS) != 4 || len(rep.Tiles) != 4 || len(rep.Programs) != 1 {
		t.Fatalf("unexpected TiledReport counts: %+v", rep)
	}
	if rep.AltOutputSHA256 == "" || rep.AltOutputSHA256 == rep.OutputSHA256 {
		t.Fatalf("expected distinct primary and alt hashes: %+v", rep)
	}
	if rep.Comparison == nil || !rep.Comparison.Passed {
		t.Fatalf("expected comparison pass: %+v", rep.Comparison)
	}
	if tr.loadCount != 1 || tr.execCount != 20 || len(tr.openFDs) != 0 || tr.activeMmaps != 0 {
		t.Fatalf("unexpected transport stats: load=%d exec=%d openFDs=%d mmaps=%d",
			tr.loadCount, tr.execCount, len(tr.openFDs), tr.activeMmaps)
	}

	gotOut, err := os.ReadFile(outPath)
	if err != nil || !bytes.Equal(gotOut, wantOut) {
		t.Fatalf("output-out mismatch err=%v", err)
	}
	jsonFileBytes, err := os.ReadFile(jsonPath)
	if err != nil {
		t.Fatalf("read --json-out: %v", err)
	}
	var fileRep ane.TiledReport
	if err := json.Unmarshal(jsonFileBytes, &fileRep); err != nil || fileRep.TileCount != 4 {
		t.Fatalf("invalid --json-out content: err=%v rep=%+v", err, fileRep)
	}

	// 2. --in-place mode with human-readable stdout
	trIP := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--expected", expPath,
		"--in-place",
		"--runs", "2",
		"--warmup", "1",
	}, trIP, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled --in-place failed rc=%d stderr=%s", rc, stderr.String())
	}
	text := stdout.String()
	for _, sub := range []string{
		"mode=in-place", "border=zero", "programs=1", "tiles=4", "warmup=1",
		"tile[0] (tl)", "tile[1] (tr)", "tile[2] (bl)", "tile[3] (br)",
		"reference: passed=true",
	} {
		if !strings.Contains(text, sub) {
			t.Fatalf("human stdout missing %q:\n%s", sub, text)
		}
	}
	if len(trIP.openFDs) != 0 || trIP.activeMmaps != 0 {
		t.Fatalf("in-place leak: openFDs=%d activeMmaps=%d", len(trIP.openFDs), trIP.activeMmaps)
	}

	// 3. Omitting --input runs cleanly with zero-initialized full-frame input
	trZero := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{"run-tiled", "--manifest", manifestPath}, trZero, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled without --input failed rc=%d stderr=%s", rc, stderr.String())
	}

	// 4. --expected mismatch returns exit code 1 and prints reference: passed=false
	trFail := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--expected", badExpPath,
		"--runs", "1",
	}, trFail, &stdout, &stderr)
	if rc != 1 {
		t.Fatalf("expected mismatch rc=%d, want 1", rc)
	}
	if !strings.Contains(stdout.String(), "reference: passed=false") {
		t.Fatalf("expected passed=false in stdout:\n%s", stdout.String())
	}
	if len(trFail.openFDs) != 0 || trFail.activeMmaps != 0 {
		t.Fatalf("leak after expected failure: openFDs=%d activeMmaps=%d", len(trFail.openFDs), trFail.activeMmaps)
	}
}

func TestRunTiledCLISkipUsageAndErrors(t *testing.T) {
	manifestPath, inPath, _, _, _ := buildTestTiledFixture(t)

	// 1. Help usage mentions run-tiled
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{"--help"}, ane.NewMockTransport(nil, nil), &stdout, &stderr)
	if rc != 0 || !strings.Contains(stdout.String(), "vane-runner run-tiled") {
		t.Fatalf("--help missing run-tiled usage (rc=%d): %s", rc, stdout.String())
	}

	// 2. No matching device -> exit code ExitSkip (4)
	for _, tc := range []struct {
		name string
		devs map[string]ane.MockDeviceSpec
	}{
		{"empty", map[string]ane.MockDeviceSpec{}},
		{"wrong_chip_h16", map[string]ane.MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH16},
		}},
		{"wrong_abi_v2", map[string]ane.MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ane.ABIV2, ChipFamily: ane.ChipH14},
		}},
	} {
		t.Run("skip_"+tc.name, func(t *testing.T) {
			tr := ane.NewMockTransport(tc.devs, nil)
			var out, errBuf bytes.Buffer
			got := runCLI([]string{"run-tiled", "--manifest", manifestPath, "--input", inPath}, tr, &out, &errBuf)
			if got != ane.ExitSkip {
				t.Fatalf("run-tiled (%s) rc=%d, want %d (stderr=%s)", tc.name, got, ane.ExitSkip, errBuf.String())
			}
		})
	}

	// 3. CLI flag / file / manifest error cases -> exit code 1
	tmp := t.TempDir()
	badManifest := filepath.Join(tmp, "bad.json")
	_ = os.WriteFile(badManifest, []byte(`{"version":99}`), 0o644)

	errCases := []struct {
		name string
		args []string
	}{
		{"missing_manifest", []string{"run-tiled"}},
		{"nonexistent_manifest", []string{"run-tiled", "--manifest", filepath.Join(tmp, "nope.json")}},
		{"bad_manifest", []string{"run-tiled", "--manifest", badManifest}},
		{"bad_runs", []string{"run-tiled", "--manifest", manifestPath, "--runs", "0"}},
		{"bad_warmup", []string{"run-tiled", "--manifest", manifestPath, "--warmup", "-1"}},
		{"unexpected_positional", []string{"run-tiled", "--manifest", manifestPath, "extra.bin"}},
		{"missing_input_file", []string{"run-tiled", "--manifest", manifestPath, "--input", filepath.Join(tmp, "no_in.bin")}},
		{"missing_alt_input_file", []string{"run-tiled", "--manifest", manifestPath, "--alt-input", filepath.Join(tmp, "no_alt.bin")}},
		{"missing_expected_file", []string{"run-tiled", "--manifest", manifestPath, "--expected", filepath.Join(tmp, "no_exp.bin")}},
		{"unknown_flag", []string{"run-tiled", "--bogus"}},
	}
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	for _, tc := range errCases {
		t.Run("err_"+tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			got := runCLI(tc.args, emptyTr, &out, &errBuf)
			if got != 1 {
				t.Fatalf("run-tiled (%s) rc=%d, want 1 (stderr=%s)", tc.name, got, errBuf.String())
			}
		})
	}
}

func TestRunTiledCLIPipelineCopyInPlaceJSONAndHelp(t *testing.T) {
	manifestPath, inPath, altInPath, expPath, wantOut := buildTestTiledFixture(t)
	tmp := t.TempDir()
	outPath := filepath.Join(tmp, "out_pipe.bin")
	jsonPath := filepath.Join(tmp, "report_pipe.json")

	// 1. Subcommand --help mentions --pipeline
	var stdout, stderr bytes.Buffer
	_ = runCLI([]string{"run-tiled", "--help"}, ane.NewMockTransport(nil, nil), &stdout, &stderr)
	if !strings.Contains(stderr.String(), "-pipeline") {
		t.Fatalf("run-tiled --help missing -pipeline flag:\n%s", stderr.String())
	}

	// 2. Default (non-pipelined) omits "pipeline" from JSON and "pipeline=" from human output
	trDef := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc := runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--json",
	}, trDef, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("default run-tiled failed rc=%d stderr=%s", rc, stderr.String())
	}
	if strings.Contains(stdout.String(), `"pipeline"`) {
		t.Fatalf("default JSON should omit pipeline field:\n%s", stdout.String())
	}
	if trDef.loadCount != 1 {
		t.Fatalf("default loadCount=%d, want 1", trDef.loadCount)
	}
	trDefHuman := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
	}, trDefHuman, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("default human run-tiled failed rc=%d stderr=%s", rc, stderr.String())
	}
	if strings.Contains(stdout.String(), "pipeline=") {
		t.Fatalf("default human output should omit pipeline=:\n%s", stdout.String())
	}

	// 3. --pipeline copy mode with --json, --json-out, --output-out, --expected, --alt-input, --warmup, --runs
	trPipe := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--alt-input", altInPath,
		"--output-out", outPath,
		"--expected", expPath,
		"--warmup", "1",
		"--runs", "4",
		"--max-ulp", "0",
		"--pipeline",
		"--json",
		"--json-out", jsonPath,
	}, trPipe, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled --pipeline failed rc=%d stderr=%s", rc, stderr.String())
	}
	if !strings.Contains(stdout.String(), `"pipeline": true`) {
		t.Fatalf("pipelined JSON missing \"pipeline\": true:\n%s", stdout.String())
	}
	var rep ane.TiledReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse pipelined JSON: %v", err)
	}
	if !rep.Pipeline || rep.Mode != "copy" || rep.ProgramCount != 1 || rep.TileCount != 4 ||
		rep.Warmup != 1 || rep.Runs != 4 || !rep.Repeatable ||
		rep.Comparison == nil || !rep.Comparison.Passed ||
		rep.AltOutputSHA256 == "" || rep.AltOutputSHA256 == rep.OutputSHA256 {
		t.Fatalf("unexpected pipelined report: %+v", rep)
	}
	// Shared program across 4 tiles loads 2 double-buffered slots.
	if trPipe.loadCount != 2 || trPipe.execCount != 20 || len(trPipe.openFDs) != 0 || trPipe.activeMmaps != 0 {
		t.Fatalf("unexpected pipelined transport stats: load=%d exec=%d openFDs=%d mmaps=%d",
			trPipe.loadCount, trPipe.execCount, len(trPipe.openFDs), trPipe.activeMmaps)
	}
	gotOut, err := os.ReadFile(outPath)
	if err != nil || !bytes.Equal(gotOut, wantOut) {
		t.Fatalf("pipelined --output-out mismatch err=%v", err)
	}
	jsonFileBytes, err := os.ReadFile(jsonPath)
	if err != nil || !strings.Contains(string(jsonFileBytes), `"pipeline": true`) {
		t.Fatalf("pipelined --json-out mismatch err=%v content=%s", err, string(jsonFileBytes))
	}

	// 4. --pipeline --in-place human summary prints pipeline=true
	trIP := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-tiled",
		"--manifest", manifestPath,
		"--input", inPath,
		"--expected", expPath,
		"--in-place",
		"--pipeline",
		"--runs", "2",
		"--warmup", "1",
	}, trIP, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled --pipeline --in-place failed rc=%d stderr=%s", rc, stderr.String())
	}
	text := stdout.String()
	for _, sub := range []string{
		"mode=in-place", "border=zero", "programs=1", "tiles=4", "pipeline=true", "warmup=1",
		"tile[0] (tl)", "tile[1] (tr)", "tile[2] (bl)", "tile[3] (br)",
		"reference: passed=true",
	} {
		if !strings.Contains(text, sub) {
			t.Fatalf("pipelined human stdout missing %q:\n%s", sub, text)
		}
	}
	if trIP.loadCount != 2 || len(trIP.openFDs) != 0 || trIP.activeMmaps != 0 {
		t.Fatalf("pipelined --in-place stats/leak: load=%d openFDs=%d mmaps=%d",
			trIP.loadCount, len(trIP.openFDs), trIP.activeMmaps)
	}
}

func TestRunTiledRejectsLegacyV1Unconditionally(t *testing.T) {
	dir := t.TempDir()
	const C, fullH, fullW = 1, 4, 4
	tileRS := ref.AlignUp(fullW*2, 64)
	tileBytes := uint64(C * fullH * tileRS)
	hwxPath := filepath.Join(dir, "tile.hwx")
	if err := os.WriteFile(hwxPath, makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{
		{dir: 1, size: tileBytes},
		{dir: 2, size: tileBytes},
	}), 0o644); err != nil {
		t.Fatal(err)
	}
	v1Path := filepath.Join(dir, "legacy_v1.json")
	v1JSON := `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"tile.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`
	if err := os.WriteFile(v1Path, []byte(v1JSON), 0o644); err != nil {
		t.Fatal(err)
	}

	tr := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeTiledScaleBiasFn())
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{"run-tiled", "--manifest", v1Path}, tr, &stdout, &stderr)
	if rc == 0 || !strings.Contains(stderr.String(), "version 1 unsupported") {
		t.Fatalf("expected run-tiled to reject legacy v1 unconditionally, rc=%d stderr=%s", rc, stderr.String())
	}
	if tr.loadCount != 0 {
		t.Fatalf("legacy v1 rejection must occur before H16_LOAD, got loads=%d", tr.loadCount)
	}

	// Also verify unverified border_mode="edge" and missing/invalid verification are rejected before H16_LOAD.
	rejectCases := []struct {
		name    string
		json    string
		wantSub string
	}{
		{
			name:    "edge_border_mode",
			json:    `{"version":2,"kind":"spatial_tile","verification":"semantic","border_mode":"edge","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"tile.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: `border_mode "edge" is unverified`,
		},
		{
			name:    "missing_verification",
			json:    `{"version":2,"kind":"spatial_tile","border_mode":"zero","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"tile.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "invalid_verification",
			json:    `{"version":2,"kind":"spatial_tile","verification":"semantic_post_ptq","border_mode":"zero","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"tile.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid verification",
		},
	}
	for _, tc := range rejectCases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".json")
			if err := os.WriteFile(p, []byte(tc.json), 0o644); err != nil {
				t.Fatal(err)
			}
			trCase := newCLITiledTransport(map[string]ane.MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
			}, makeTiledScaleBiasFn())
			var out, errBuf bytes.Buffer
			got := runCLI([]string{"run-tiled", "--manifest", p}, trCase, &out, &errBuf)
			if got == 0 || !strings.Contains(errBuf.String(), tc.wantSub) {
				t.Fatalf("run-tiled(%s) rc=%d stderr=%q, want non-zero with %q", tc.name, got, errBuf.String(), tc.wantSub)
			}
			if trCase.loadCount != 0 {
				t.Fatalf("run-tiled(%s) loaded program before rejecting manifest (loads=%d)", tc.name, trCase.loadCount)
			}
		})
	}
}
