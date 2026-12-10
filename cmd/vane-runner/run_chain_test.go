package main

import (
	"bytes"
	"encoding/binary"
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

type cliTestSurface struct {
	dir  uint32
	size uint64
}

func makeCLISyntheticHWX(chip uint32, surfaces []cliTestSurface) []byte {
	var subtype uint32 = 9
	if chip == ane.ChipH16 {
		subtype = 7
	}
	taskWords := 9 + 2*len(surfaces)
	textBytes := make([]byte, ane.PrologueFrameBytes+4*taskWords)
	binary.LittleEndian.PutUint32(textBytes[ane.PrologueFrameBytes:], uint32(taskWords)<<16)
	recOff := ane.PrologueFrameBytes + 4*9
	for k := range surfaces {
		hdr := (uint32(1) << 29) | (uint32(k) << 23)
		binary.LittleEndian.PutUint32(textBytes[recOff:], hdr)
		recOff += 8
	}

	const segSize = 72 + 80
	const bufRefSize = 32
	const tdSize = 0x90
	pdSize := 0x10 * (len(surfaces) + 2)
	sizeofcmds := segSize + len(surfaces)*(segSize+bufRefSize+tdSize) + pdSize
	textOff := uint32(32 + sizeofcmds)

	var cmds bytes.Buffer
	ncmds := uint32(0)

	seg := make([]byte, segSize)
	binary.LittleEndian.PutUint32(seg[0:], 0x19)
	binary.LittleEndian.PutUint32(seg[4:], segSize)
	copy(seg[8:24], "__TEXT")
	binary.LittleEndian.PutUint32(seg[0x40:], 1)
	copy(seg[72:88], "__text")
	binary.LittleEndian.PutUint64(seg[72+0x20:], 0x10000)
	binary.LittleEndian.PutUint64(seg[72+0x28:], uint64(len(textBytes)))
	binary.LittleEndian.PutUint32(seg[72+0x30:], textOff)
	cmds.Write(seg)
	ncmds++

	for k, sf := range surfaces {
		vmBase := uint64(0x200000) + uint64(k)*0x100000
		sname := fmt.Sprintf("b%d", k)

		fseg := make([]byte, segSize)
		binary.LittleEndian.PutUint32(fseg[0:], 0x19)
		binary.LittleEndian.PutUint32(fseg[4:], segSize)
		copy(fseg[8:24], "__FVMLIB")
		binary.LittleEndian.PutUint64(fseg[0x20:], sf.size)
		binary.LittleEndian.PutUint32(fseg[0x3c:], sf.dir)
		binary.LittleEndian.PutUint32(fseg[0x40:], 1)
		copy(fseg[72:88], sname)
		binary.LittleEndian.PutUint64(fseg[72+0x20:], vmBase)
		binary.LittleEndian.PutUint64(fseg[72+0x28:], sf.size)
		cmds.Write(fseg)
		ncmds++

		refCmd := make([]byte, bufRefSize)
		binary.LittleEndian.PutUint32(refCmd[0:], 0x40)
		binary.LittleEndian.PutUint32(refCmd[4:], bufRefSize)
		copy(refCmd[24:32], sname)
		cmds.Write(refCmd)
		ncmds++

		td := make([]byte, tdSize)
		binary.LittleEndian.PutUint32(td[0:], 4)
		binary.LittleEndian.PutUint32(td[4:], tdSize)
		binary.LittleEndian.PutUint32(td[8:], 3)
		binary.LittleEndian.PutUint32(td[0x14:], sf.dir)
		binary.LittleEndian.PutUint32(td[0x28:], 1)
		binary.LittleEndian.PutUint64(td[0x50:], sf.size)
		binary.LittleEndian.PutUint32(td[0x7c:], 0x80)
		copy(td[0x80:0x90], sname)
		cmds.Write(td)
		ncmds++
	}

	pd := make([]byte, pdSize)
	binary.LittleEndian.PutUint32(pd[0:], 4)
	binary.LittleEndian.PutUint32(pd[4:], uint32(pdSize))
	binary.LittleEndian.PutUint32(pd[8:], 4)
	for k := range surfaces {
		binary.LittleEndian.PutUint64(pd[0x10*(k+1):], uint64(0x200000)+uint64(k)*0x100000)
	}
	cmds.Write(pd)
	ncmds++

	hdr := make([]byte, 32)
	binary.LittleEndian.PutUint32(hdr[0x00:], 0xbeefface)
	binary.LittleEndian.PutUint32(hdr[0x04:], 0x80)
	binary.LittleEndian.PutUint32(hdr[0x08:], subtype)
	binary.LittleEndian.PutUint32(hdr[0x0c:], 2)
	binary.LittleEndian.PutUint32(hdr[0x10:], ncmds)
	binary.LittleEndian.PutUint32(hdr[0x14:], uint32(cmds.Len()))
	binary.LittleEndian.PutUint32(hdr[0x18:], 0x200000)
	binary.LittleEndian.PutUint32(hdr[0x1c:], 0)

	var out bytes.Buffer
	out.Write(hdr)
	out.Write(cmds.Bytes())
	out.Write(textBytes)
	return out.Bytes()
}

type cliChainTransport struct {
	*ane.MockTransport
	fdToStage    map[int]int
	nextStageIdx int
	openFDs      map[int]bool
	activeMmaps  int
	stageFn      func(stageIdx int, inputs [][]byte) []byte
}

func newCLIChainTransport(devs map[string]ane.MockDeviceSpec, fn func(stageIdx int, inputs [][]byte) []byte) *cliChainTransport {
	return &cliChainTransport{
		MockTransport: ane.NewMockTransport(devs, nil),
		fdToStage:     map[int]int{},
		openFDs:       map[int]bool{},
		stageFn:       fn,
	}
}

func (c *cliChainTransport) Open(path string) (int, error) {
	fd, err := c.MockTransport.Open(path)
	if err == nil {
		c.openFDs[fd] = true
	}
	return fd, err
}

func (c *cliChainTransport) Close(fd int) error {
	delete(c.openFDs, fd)
	return c.MockTransport.Close(fd)
}

func (c *cliChainTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	b, err := c.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil {
		c.activeMmaps++
	}
	return b, err
}

func (c *cliChainTransport) Munmap(b []byte) error {
	c.activeMmaps--
	return c.MockTransport.Munmap(b)
}

func (c *cliChainTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (ane.H16LoadArgs, error) {
	args, err := c.MockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		c.fdToStage[fd] = c.nextStageIdx
		c.nextStageIdx++
	}
	return args, err
}

func (c *cliChainTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	stIdx, ok := c.fdToStage[fd]
	if !ok {
		return syscall.EINVAL
	}
	if c.stageFn != nil {
		c.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
			return c.stageFn(stIdx, inputs)
		}
	}
	return c.MockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func buildTestUNetChainFixture(t *testing.T) (chainPath, inPath, altInPath, exp0Path, exp1Path string, want0, want1 []byte) {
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

	hwx0 := makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{{1, 64}, {2, 128}})
	man0 := []byte(`{"outputs":[{"name":"enc","offset":0,"bytes":64},{"name":"skip","offset":64,"bytes":64}]}`)
	hwx1 := makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{{1, 64}, {2, 64}})
	hwx2 := makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{{1, 64}, {1, 64}, {2, 128}})
	man2 := []byte(`{"outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":64,"bytes":64}]}`)

	mustWrite("s0_enc/program.hwx", hwx0)
	mustWrite("s0_enc/manifest.json", man0)
	mustWrite("s1_mid/program.hwx", hwx1)
	mustWrite("s2_dec/program.hwx", hwx2)
	mustWrite("s2_dec/manifest.json", man2)

	chainJSON := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [{"name": "x", "bytes": 64}],
		"stages": [
			{
				"name": "s0_enc",
				"hwx": "s0_enc/program.hwx",
				"manifest": "s0_enc/manifest.json",
				"inputs": [{"from": "input", "index": 0}]
			},
			{
				"name": "s1_mid",
				"hwx": "s1_mid/program.hwx",
				"inputs": [{"from": "stage", "stage": "s0_enc", "output": 0}]
			},
			{
				"name": "s2_dec",
				"hwx": "s2_dec/program.hwx",
				"manifest": "s2_dec/manifest.json",
				"inputs": [
					{"from": "stage", "stage": "s1_mid", "output": 0},
					{"from": "stage", "stage": "s0_enc", "output": 1}
				]
			}
		],
		"outputs": [
			{"name": "y0", "stage": "s2_dec", "output": 0},
			{"name": "y1", "stage": "s2_dec", "output": 1}
		]
	}`
	chainPath = mustWrite("chain.json", []byte(chainJSON))

	inVals := make([]uint16, 32)
	altVals := make([]uint16, 32)
	w0 := make([]uint16, 32)
	w1 := make([]uint16, 32)
	for i := range inVals {
		v := float64(i%8+1) * 0.25
		inVals[i] = fp16.FromFloat64(v)
		altVals[i] = fp16.FromFloat64(v + 0.5)
		enc := v * 2.0
		skip := v + 1.0
		mid := enc + 0.5
		w0[i] = fp16.FromFloat64(mid + skip)
		w1[i] = fp16.FromFloat64(mid - skip)
	}
	want0 = fp16.EncodeLE(w0)
	want1 = fp16.EncodeLE(w1)
	inPath = mustWrite("x.bin", fp16.EncodeLE(inVals))
	altInPath = mustWrite("x_alt.bin", fp16.EncodeLE(altVals))
	exp0Path = mustWrite("exp0.bin", want0)
	exp1Path = mustWrite("exp1.bin", want1)
	return chainPath, inPath, altInPath, exp0Path, exp1Path, want0, want1
}

func makeUNetComputeFn() func(stageIdx int, inputs [][]byte) []byte {
	return func(stageIdx int, inputs [][]byte) []byte {
		switch stageIdx {
		case 0:
			vals, _ := fp16.DecodeLE(inputs[0])
			enc := make([]uint16, len(vals))
			skip := make([]uint16, len(vals))
			for i, v := range vals {
				f := fp16.ToFloat64(v)
				enc[i] = fp16.FromFloat64(f * 2.0)
				skip[i] = fp16.FromFloat64(f + 1.0)
			}
			return append(fp16.EncodeLE(enc), fp16.EncodeLE(skip)...)
		case 1:
			vals, _ := fp16.DecodeLE(inputs[0])
			mid := make([]uint16, len(vals))
			for i, v := range vals {
				mid[i] = fp16.FromFloat64(fp16.ToFloat64(v) + 0.5)
			}
			return fp16.EncodeLE(mid)
		case 2:
			midV, _ := fp16.DecodeLE(inputs[0])
			skipV, _ := fp16.DecodeLE(inputs[1])
			y0 := make([]uint16, len(midV))
			y1 := make([]uint16, len(midV))
			for i := range midV {
				m := fp16.ToFloat64(midV[i])
				s := fp16.ToFloat64(skipV[i])
				y0[i] = fp16.FromFloat64(m + s)
				y1[i] = fp16.FromFloat64(m - s)
			}
			return append(fp16.EncodeLE(y0), fp16.EncodeLE(y1)...)
		default:
			panic("unexpected stage")
		}
	}
}

func TestRunChainCLIHappyPathCopyInPlaceExpectedAndJSON(t *testing.T) {
	chainPath, inPath, altInPath, exp0Path, exp1Path, want0, want1 := buildTestUNetChainFixture(t)
	tmp := t.TempDir()
	out0Path := filepath.Join(tmp, "out0.bin")
	out1Path := filepath.Join(tmp, "out1.bin")
	jsonPath := filepath.Join(tmp, "report.json")
	badExpPath := filepath.Join(tmp, "bad_exp.bin")
	badExp := make([]byte, len(want0))
	for i := range badExp {
		badExp[i] = want0[i] ^ 0x3f
	}
	_ = os.WriteFile(badExpPath, badExp, 0o644)

	// 1. Copy mode + --json + --json-out + --output-out + --expected (pass) + --alt-input + --warmup + --runs
	tr := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeUNetComputeFn())
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run-chain",
		"--chain", chainPath,
		"--input", inPath,
		"--alt-input", altInPath,
		"--output-out", out0Path,
		"--output-out", out1Path,
		"--expected", exp0Path,
		"--expected", exp1Path,
		"--warmup", "1",
		"--runs", "4",
		"--max-ulp", "0",
		"--json",
		"--json-out", jsonPath,
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain failed rc=%d stderr=%s", rc, stderr.String())
	}

	var rep ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse run-chain JSON: %v\nstdout=%s", err, stdout.String())
	}
	if rep.Mode != "copy" || rep.ABIVersion != ane.ABIV3 || rep.ChipFamily != ane.ChipH17 || rep.StageCount != 3 {
		t.Fatalf("unexpected ChainReport header: %+v", rep)
	}
	if rep.Warmup != 1 || rep.Runs != 4 || !rep.Repeatable || len(rep.LatenciesMS) != 4 || len(rep.StageReports) != 3 {
		t.Fatalf("unexpected ChainReport stats: %+v", rep)
	}
	if len(rep.Outputs) != 2 ||
		rep.Outputs[0].Comparison == nil || !rep.Outputs[0].Comparison.Passed ||
		rep.Outputs[1].Comparison == nil || !rep.Outputs[1].Comparison.Passed ||
		rep.Outputs[0].AltOutputSHA256 == "" || rep.Outputs[0].AltOutputSHA256 == rep.Outputs[0].OutputSHA256 ||
		rep.Outputs[1].AltOutputSHA256 == "" || rep.Outputs[1].AltOutputSHA256 == rep.Outputs[1].OutputSHA256 {
		t.Fatalf("unexpected ChainReport outputs: %+v", rep.Outputs)
	}
	if len(tr.openFDs) != 0 || tr.activeMmaps != 0 {
		t.Fatalf("resource leak: openFDs=%d activeMmaps=%d", len(tr.openFDs), tr.activeMmaps)
	}

	got0, err := os.ReadFile(out0Path)
	if err != nil || !bytes.Equal(got0, want0) {
		t.Fatalf("out0 mismatch err=%v", err)
	}
	got1, err := os.ReadFile(out1Path)
	if err != nil || !bytes.Equal(got1, want1) {
		t.Fatalf("out1 mismatch err=%v", err)
	}
	jsonFileBytes, err := os.ReadFile(jsonPath)
	if err != nil {
		t.Fatalf("read --json-out: %v", err)
	}
	var fileRep ane.ChainReport
	if err := json.Unmarshal(jsonFileBytes, &fileRep); err != nil || fileRep.StageCount != 3 {
		t.Fatalf("invalid --json-out content: err=%v rep=%+v", err, fileRep)
	}

	// 2. --in-place mode with human-readable stdout
	trIP := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeUNetComputeFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-chain",
		"--chain", chainPath,
		"--input", inPath,
		"--expected", exp0Path,
		"--expected", exp1Path,
		"--in-place",
		"--runs", "2",
		"--warmup", "1",
	}, trIP, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain --in-place failed rc=%d stderr=%s", rc, stderr.String())
	}
	text := stdout.String()
	for _, sub := range []string{
		"mode=in-place", "stages=3", "warmup=1",
		"stage[0] (s0_enc):", "stage[1] (s1_mid):", "stage[2] (s2_dec):",
		"output[0] (y0) [s2_dec:0]:", "output[1] (y1) [s2_dec:1]:",
		"reference[0]: passed=true", "reference[1]: passed=true",
	} {
		if !strings.Contains(text, sub) {
			t.Fatalf("human stdout missing %q:\n%s", sub, text)
		}
	}
	if len(trIP.openFDs) != 0 || trIP.activeMmaps != 0 {
		t.Fatalf("in-place leak: openFDs=%d activeMmaps=%d", len(trIP.openFDs), trIP.activeMmaps)
	}

	// 3. --expected mismatch returns exit code 1 and prints reference[0]: passed=false
	trFail := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, makeUNetComputeFn())
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-chain",
		"--chain", chainPath,
		"--input", inPath,
		"--expected", badExpPath,
		"--runs", "1",
	}, trFail, &stdout, &stderr)
	if rc != 1 {
		t.Fatalf("expected mismatch rc=%d, want 1", rc)
	}
	if !strings.Contains(stdout.String(), "reference[0]: passed=false") {
		t.Fatalf("expected passed=false in stdout:\n%s", stdout.String())
	}
	if len(trFail.openFDs) != 0 || trFail.activeMmaps != 0 {
		t.Fatalf("leak after expected failure: openFDs=%d activeMmaps=%d", len(trFail.openFDs), trFail.activeMmaps)
	}
}

func TestRunChainCLISkipUsageAndErrors(t *testing.T) {
	chainPath, inPath, _, _, _, _, _ := buildTestUNetChainFixture(t)

	// 1. Help usage mentions run-chain
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{"--help"}, ane.NewMockTransport(nil, nil), &stdout, &stderr)
	if rc != 0 || !strings.Contains(stdout.String(), "vane-runner run-chain") {
		t.Fatalf("--help missing run-chain usage (rc=%d): %s", rc, stdout.String())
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
			got := runCLI([]string{"run-chain", "--chain", chainPath, "--input", inPath}, tr, &out, &errBuf)
			if got != ane.ExitSkip {
				t.Fatalf("run-chain (%s) rc=%d, want %d (stderr=%s)", tc.name, got, ane.ExitSkip, errBuf.String())
			}
		})
	}

	// 3. CLI flag / file error cases -> exit code 1
	tmp := t.TempDir()
	badChain := filepath.Join(tmp, "bad.json")
	_ = os.WriteFile(badChain, []byte(`{"version":99}`), 0o644)

	errCases := []struct {
		name string
		args []string
	}{
		{"missing_chain", []string{"run-chain"}},
		{"nonexistent_chain", []string{"run-chain", "--chain", filepath.Join(tmp, "nope.json")}},
		{"bad_manifest", []string{"run-chain", "--chain", badChain}},
		{"bad_runs", []string{"run-chain", "--chain", chainPath, "--runs", "0"}},
		{"bad_warmup", []string{"run-chain", "--chain", chainPath, "--warmup", "-1"}},
		{"unexpected_positional", []string{"run-chain", "--chain", chainPath, "extra.bin"}},
		{"too_many_output_out", []string{"run-chain", "--chain", chainPath, "--output-out", "a", "--output-out", "b", "--output-out", "c"}},
		{"too_many_expected", []string{"run-chain", "--chain", chainPath, "--expected", "a", "--expected", "b", "--expected", "c"}},
		{"missing_input_file", []string{"run-chain", "--chain", chainPath, "--input", filepath.Join(tmp, "no_in.bin")}},
		{"missing_alt_input_file", []string{"run-chain", "--chain", chainPath, "--alt-input", filepath.Join(tmp, "no_alt.bin")}},
		{"missing_expected_file", []string{"run-chain", "--chain", chainPath, "--expected", filepath.Join(tmp, "no_exp.bin")}},
	}
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	for _, tc := range errCases {
		t.Run("err_"+tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			got := runCLI(tc.args, emptyTr, &out, &errBuf)
			if got != 1 {
				t.Fatalf("run-chain (%s) rc=%d, want 1 (stderr=%s)", tc.name, got, errBuf.String())
			}
		})
	}
}

func pbVarint(v uint64) []byte {
	var out []byte
	for {
		b := byte(v & 0x7f)
		v >>= 7
		if v == 0 {
			return append(out, b)
		}
		out = append(out, b|0x80)
	}
}

func pbBytesField(fieldNum uint64, data []byte) []byte {
	var out []byte
	out = append(out, pbVarint((fieldNum<<3)|2)...)
	out = append(out, pbVarint(uint64(len(data)))...)
	out = append(out, data...)
	return out
}

func pbVarintField(fieldNum, v uint64) []byte {
	var out []byte
	out = append(out, pbVarint(fieldNum<<3)...)
	out = append(out, pbVarint(v)...)
	return out
}

func makeMinimalOnnxReluModel(c, h, w int) []byte {
	mkShape := func() []byte {
		var dims []byte
		for _, d := range []int{1, c, h, w} {
			dims = append(dims, pbBytesField(1, pbVarintField(1, uint64(d)))...)
		}
		return dims
	}
	mkValInfo := func(name string) []byte {
		tensorType := append(pbVarintField(1, 10), pbBytesField(2, mkShape())...) // FLOAT16=10
		typeProto := pbBytesField(1, tensorType)
		return append(pbBytesField(1, []byte(name)), pbBytesField(2, typeProto)...)
	}
	node := append(pbBytesField(1, []byte("x")), pbBytesField(2, []byte("y"))...)
	node = append(node, pbBytesField(3, []byte("relu0"))...)
	node = append(node, pbBytesField(4, []byte("Relu"))...)

	var graph []byte
	graph = append(graph, pbBytesField(1, node)...)
	graph = append(graph, pbBytesField(2, []byte("relu_graph"))...)
	graph = append(graph, pbBytesField(11, mkValInfo("x"))...)
	graph = append(graph, pbBytesField(12, mkValInfo("y"))...)

	opset := pbVarintField(2, 17)
	var model []byte
	model = append(model, pbVarintField(1, 8)...) // ir_version = 8
	model = append(model, pbBytesField(8, opset)...)
	model = append(model, pbBytesField(7, graph)...)
	return model
}

func TestRunChainV2EndToEndCompileGraphAndOnnxWithMockTransport(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()

	// Build a 2-node Conv3x3(same)+ReLU graph spec (supports single-HWX, --partition 2, and --spatial-tile 2x2).
	wBytes := make([]byte, 2*4*4*9)
	for i := 0; i < len(wBytes)/2; i++ {
		binary.LittleEndian.PutUint16(wBytes[2*i:], fp16.FromFloat64(0.0625))
	}
	wPath := filepath.Join(tmp, "w.bin")
	if err := os.WriteFile(wPath, wBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	specJSON := `{
		"target": "h17",
		"inputs": [{"name": "x", "c": 4, "h": 16, "w": 16}],
		"nodes": [
			{"id": "c0", "op": "conv3x3", "mode": "dense", "cin": 4, "cout": 4, "stride": 1, "pad": "same", "weights": "w.bin", "inputs": ["x"]},
			{"id": "r0", "op": "lut", "act": "relu", "inputs": ["c0"]}
		],
		"outputs": ["r0"]
	}`
	specPath := filepath.Join(tmp, "graph.json")
	if err := os.WriteFile(specPath, []byte(specJSON), 0o644); err != nil {
		t.Fatal(err)
	}

	inT, _ := ref.NewTensor(1, 4, 16, 16)
	for i := range inT.Data {
		inT.Data[i] = fp16.FromFloat64(float64((i%7)+1) * 0.25)
	}
	fullRS := ref.AlignUp(16*2, 64)
	inBytes, err := ref.PackSurface(inT, 0, 0, fullRS, 0)
	if err != nil {
		t.Fatal(err)
	}
	inPath := filepath.Join(tmp, "x.bin")
	if err := os.WriteFile(inPath, inBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	copyThrough := func(_ int, inputs [][]byte) []byte {
		out := make([]byte, len(inputs[0]))
		copy(out, inputs[0])
		return out
	}

	// 1. Single-HWX compile-graph -> emits BOTH root program.hwx/manifest.json AND unified chain.json v2 (kind="dag", 1 stage)
	singleDir := filepath.Join(tmp, "out_single")
	runVane(t, vaneBin, "compile-graph", "--spec", specPath, "--out-dir", singleDir)
	for _, f := range []string{"program.hwx", "manifest.json", "chain.json"} {
		if _, err := os.Stat(filepath.Join(singleDir, f)); err != nil {
			t.Fatalf("single-HWX missing expected file %s: %v", f, err)
		}
	}
	trSingle := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, copyThrough)
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run-chain", "--chain", filepath.Join(singleDir, "chain.json"),
		"--input", inPath, "--json",
	}, trSingle, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain on single-HWX chain.json v2 failed rc=%d stderr=%s", rc, stderr.String())
	}
	var repSingle ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &repSingle); err != nil {
		t.Fatalf("parse single-HWX report: %v\nstdout=%s", err, stdout.String())
	}
	if repSingle.Kind != ane.ChainKindDAG || repSingle.Verification != ane.ChainVerificationSemantic || repSingle.StageCount != 1 {
		t.Fatalf("unexpected single-HWX ChainReport: %+v", repSingle)
	}

	// 2. Multi-stage --partition 2 compile-graph -> chain.json v2 (kind="dag", 2 stages) -> run-chain
	partDir := filepath.Join(tmp, "out_part2")
	runVane(t, vaneBin, "compile-graph", "--spec", specPath, "--partition", "2", "--out-dir", partDir)
	trPart := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, copyThrough)
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-chain", "--chain", filepath.Join(partDir, "chain.json"),
		"--input", inPath, "--json",
	}, trPart, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain on --partition 2 chain.json v2 failed rc=%d stderr=%s", rc, stderr.String())
	}
	var repPart ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &repPart); err != nil {
		t.Fatalf("parse partition report: %v\nstdout=%s", err, stdout.String())
	}
	if repPart.Kind != ane.ChainKindDAG || repPart.Verification != ane.ChainVerificationSemantic || repPart.StageCount != 2 {
		t.Fatalf("unexpected partition ChainReport: %+v", repPart)
	}

	// 3. 2D --spatial-tile 2x2 compile-graph -> chain.json v2 (kind="spatial_tile") -> run-chain (with & without --pipeline) AND run-tiled compat!
	tileDir := filepath.Join(tmp, "out_tile")
	runVane(t, vaneBin, "compile-graph", "--spec", specPath, "--spatial-tile", "2x2", "--out-dir", tileDir)
	tileChainPath := filepath.Join(tileDir, "chain.json")
	if _, err := os.Stat(tileChainPath); err != nil {
		t.Fatalf("spatial-tile missing chain.json: %v", err)
	}
	for _, pipeFlag := range []bool{false, true} {
		trTile := newCLIChainTransport(map[string]ane.MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
		}, copyThrough)
		args := []string{"run-chain", "--chain", tileChainPath, "--input", inPath, "--json"}
		if pipeFlag {
			args = append(args, "--pipeline")
		}
		stdout.Reset()
		stderr.Reset()
		rc = runCLI(args, trTile, &stdout, &stderr)
		if rc != 0 {
			t.Fatalf("run-chain on spatial-tile (pipeline=%v) failed rc=%d stderr=%s", pipeFlag, rc, stderr.String())
		}
		var repTile ane.ChainReport
		if err := json.Unmarshal(stdout.Bytes(), &repTile); err != nil {
			t.Fatalf("parse spatial-tile ChainReport: %v\nstdout=%s", err, stdout.String())
		}
		if repTile.Kind != ane.ChainKindSpatialTile || repTile.Verification != ane.ChainVerificationSemantic ||
			repTile.TileCount != 4 || repTile.Pipeline != pipeFlag {
			t.Fatalf("unexpected spatial-tile ChainReport (pipeline=%v): %+v", pipeFlag, repTile)
		}
	}
	// Verify backward-compatible run-tiled also accepts unified chain.json v2 spatial_tile!
	trCompat := newCLITiledTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(_ int, input []byte) []byte {
		out := make([]byte, len(input))
		copy(out, input)
		return out
	})
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{"run-tiled", "--manifest", tileChainPath, "--input", inPath, "--json"}, trCompat, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-tiled compat on chain.json v2 spatial_tile failed rc=%d stderr=%s", rc, stderr.String())
	}

	// 4. End-to-end compile-onnx -> chain.json v2 -> run-chain with mock transport
	onnxPath := filepath.Join(tmp, "relu.onnx")
	if err := os.WriteFile(onnxPath, makeMinimalOnnxReluModel(4, 16, 16), 0o644); err != nil {
		t.Fatal(err)
	}
	onnxDir := filepath.Join(tmp, "out_onnx")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", onnxPath, "--out-dir", onnxDir)
	trOnnx := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, copyThrough)
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-chain", "--chain", filepath.Join(onnxDir, "chain.json"),
		"--input", inPath, "--json",
	}, trOnnx, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain on compile-onnx chain.json v2 failed rc=%d stderr=%s", rc, stderr.String())
	}
	var repOnnx ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &repOnnx); err != nil {
		t.Fatalf("parse compile-onnx ChainReport: %v\nstdout=%s", err, stdout.String())
	}
	if repOnnx.Kind != ane.ChainKindDAG || repOnnx.Verification != ane.ChainVerificationSemantic || repOnnx.StageCount != 1 {
		t.Fatalf("unexpected compile-onnx ChainReport: %+v", repOnnx)
	}

	// 5. compile-onnx --quantize int8 stamps honest "verification": "semantic_post_ptq" (NOT "semantic")
	//    and vane-runner run-chain accepts "semantic_post_ptq" by default.
	onnxPtqDir := filepath.Join(tmp, "out_onnx_ptq")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", onnxPath, "--quantize", "int8", "--out-dir", onnxPtqDir)
	ptqChainRaw, err := os.ReadFile(filepath.Join(onnxPtqDir, "chain.json"))
	if err != nil {
		t.Fatalf("read ptq chain.json: %v", err)
	}
	var ptqChain struct {
		Verification string `json:"verification"`
	}
	if err := json.Unmarshal(ptqChainRaw, &ptqChain); err != nil {
		t.Fatalf("parse ptq chain.json: %v", err)
	}
	if ptqChain.Verification != ane.ChainVerificationSemanticPostPTQ {
		t.Fatalf("--quantize chain.json verification=%q, want %q", ptqChain.Verification, ane.ChainVerificationSemanticPostPTQ)
	}
	trPtq := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, copyThrough)
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run-chain", "--chain", filepath.Join(onnxPtqDir, "chain.json"),
		"--input", inPath, "--json",
	}, trPtq, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain on semantic_post_ptq chain failed rc=%d stderr=%s", rc, stderr.String())
	}
	var repPtq ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &repPtq); err != nil {
		t.Fatalf("parse ptq ChainReport: %v\nstdout=%s", err, stdout.String())
	}
	if repPtq.Verification != ane.ChainVerificationSemanticPostPTQ {
		t.Fatalf("ptq ChainReport verification=%q, want %q", repPtq.Verification, ane.ChainVerificationSemanticPostPTQ)
	}
}
