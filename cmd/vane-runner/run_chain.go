package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/aurora-silicon/vane/internal/ane"
)

func cmdRunChain(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("run-chain", flag.ContinueOnError)
	fs.SetOutput(stderr)
	chainPath := fs.String("chain", "", "Path to multi-stage chain manifest JSON")
	var inputPaths stringSliceFlag
	fs.Var(&inputPaths, "input", "Input binary file (repeatable in chain manifest inputs order)")
	var altInputPaths stringSliceFlag
	fs.Var(&altInputPaths, "alt-input", "Alternate input binary file used on odd runs when --runs >= 2 (repeatable)")
	var outputOutPaths stringSliceFlag
	fs.Var(&outputOutPaths, "output-out", "Write graph output bytes to this path (repeatable in chain manifest outputs order)")
	var expectedPaths stringSliceFlag
	fs.Var(&expectedPaths, "expected", "Expected output fp16 binary for reference comparison (repeatable in chain manifest outputs order)")
	runs := fs.Int("runs", 1, "Number of consecutive timed runs for repeatability verification")
	warmup := fs.Int("warmup", 0, "Number of unmeasured warmup runs before timed --runs (checked for determinism)")
	inPlace := fs.Bool("in-place", false, "Use mmap in-place execution mode (requires 16 KiB pages)")
	atol := fs.Float64("atol", 1e-3, "Absolute tolerance for reference comparison")
	rtol := fs.Float64("rtol", 1e-3, "Relative tolerance for reference comparison")
	maxULPVal := fs.Int("max-ulp", -1, "Maximum allowed fp16 ULP error (negative disables)")
	device := fs.String("device", "", "Explicit /dev/accel/accel* device path")
	asJSON := fs.Bool("json", false, "Emit JSON report to stdout")
	jsonOut := fs.String("json-out", "", "Write JSON report to this path")

	if err := fs.Parse(args); err != nil {
		return 1
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %v\n", fs.Args())
		return 1
	}
	if *chainPath == "" {
		fmt.Fprintln(stderr, "error: --chain PATH is required")
		return 1
	}
	if *runs < 1 {
		fmt.Fprintf(stderr, "error: --runs must be >= 1, got %d\n", *runs)
		return 1
	}
	if *warmup < 0 {
		fmt.Fprintf(stderr, "error: --warmup must be >= 0, got %d\n", *warmup)
		return 1
	}

	manifest, err := ane.LoadChainManifest(*chainPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: load chain manifest %q: %v\n", *chainPath, err)
		return 1
	}
	if len(outputOutPaths) > len(manifest.Outputs) {
		fmt.Fprintf(stderr, "error: provided %d --output-out paths, chain declares %d graph outputs\n", len(outputOutPaths), len(manifest.Outputs))
		return 1
	}
	if len(expectedPaths) > len(manifest.Outputs) {
		fmt.Fprintf(stderr, "error: provided %d --expected paths, chain declares %d graph outputs\n", len(expectedPaths), len(manifest.Outputs))
		return 1
	}

	var inputPayloads [][]byte
	for _, p := range inputPaths {
		b, err := os.ReadFile(p)
		if err != nil {
			fmt.Fprintf(stderr, "error: read input %q: %v\n", p, err)
			return 1
		}
		inputPayloads = append(inputPayloads, b)
	}

	var altInputPayloads [][]byte
	for _, p := range altInputPaths {
		b, err := os.ReadFile(p)
		if err != nil {
			fmt.Fprintf(stderr, "error: read alt-input %q: %v\n", p, err)
			return 1
		}
		altInputPayloads = append(altInputPayloads, b)
	}

	var expectedPayloads [][]byte
	for _, p := range expectedPaths {
		if p == "" {
			expectedPayloads = append(expectedPayloads, nil)
			continue
		}
		b, err := os.ReadFile(p)
		if err != nil {
			fmt.Fprintf(stderr, "error: read expected %q: %v\n", p, err)
			return 1
		}
		expectedPayloads = append(expectedPayloads, b)
	}

	var maxULP *int
	if *maxULPVal >= 0 {
		v := *maxULPVal
		maxULP = &v
	}

	outSlices, report, err := ane.ExecuteChain(tr, manifest, inputPayloads, ane.ChainExecOptions{
		Device:    *device,
		Runs:      *runs,
		Warmup:    *warmup,
		InPlace:   *inPlace,
		AltInputs: altInputPayloads,
		Expected:  expectedPayloads,
		Atol:      *atol,
		Rtol:      *rtol,
		MaxULP:    maxULP,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	for oi, outPath := range outputOutPaths {
		if outPath == "" {
			continue
		}
		if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
			fmt.Fprintf(stderr, "error: create output dir: %v\n", err)
			return 1
		}
		if err := os.WriteFile(outPath, outSlices[oi], 0o644); err != nil {
			fmt.Fprintf(stderr, "error: write output %q: %v\n", outPath, err)
			return 1
		}
	}

	if *jsonOut != "" {
		if err := os.MkdirAll(filepath.Dir(*jsonOut), 0o755); err != nil {
			fmt.Fprintf(stderr, "error: create json-out dir: %v\n", err)
			return 1
		}
		raw, err := json.MarshalIndent(report, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "error: marshal report: %v\n", err)
			return 1
		}
		if err := os.WriteFile(*jsonOut, append(raw, '\n'), 0o644); err != nil {
			fmt.Fprintf(stderr, "error: write json-out %q: %v\n", *jsonOut, err)
			return 1
		}
	}

	if *asJSON {
		raw, err := json.MarshalIndent(report, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "error: marshal report: %v\n", err)
			return 1
		}
		fmt.Fprintln(stdout, string(raw))
	} else {
		fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d mode=%s stages=%d runs=%d",
			report.Device, report.ABIVersion, report.ChipFamily, report.Mode, report.StageCount, report.Runs)
		if report.Warmup > 0 {
			fmt.Fprintf(stdout, " warmup=%d", report.Warmup)
		}
		fmt.Fprintf(stdout, " min_ms=%.3f median_ms=%.3f p95_ms=%.3f mean_ms=%.3f\n",
			report.MinMS, report.MedianMS, report.P95MS, report.MeanMS)
		for si, sr := range report.StageReports {
			fmt.Fprintf(stdout, "stage[%d] (%s): min_ms=%.3f median_ms=%.3f p95_ms=%.3f mean_ms=%.3f\n",
				si, sr.Name, sr.MinMS, sr.MedianMS, sr.P95MS, sr.MeanMS)
		}
		for oi, o := range report.Outputs {
			label := o.Name
			if label == "" {
				label = fmt.Sprintf("%s:%d", o.Stage, o.OutputIndex)
			}
			fmt.Fprintf(stdout, "output[%d] (%s) [%s:%d]: offset=%d size=%d sha256=%s",
				oi, label, o.Stage, o.OutputIndex, o.Offset, o.OutputSize, o.OutputSHA256)
			if o.AltOutputSHA256 != "" {
				fmt.Fprintf(stdout, " alt_sha256=%s", o.AltOutputSHA256)
			}
			fmt.Fprintln(stdout)
			if o.Comparison != nil {
				c := o.Comparison
				fmt.Fprintf(stdout, "reference[%d]: passed=%t max_abs=%.6g max_rel=%.6g rmse=%.6g max_ulp=%d exact=%d/%d\n",
					oi, c.Passed, c.MaxAbsErr, c.MaxRelErr, c.RMSE, c.MaxULPErr, c.ExactFP16Count, c.TotalElements)
			}
		}
	}

	for _, o := range report.Outputs {
		if o.Comparison != nil && !o.Comparison.Passed {
			return 1
		}
	}
	return 0
}
