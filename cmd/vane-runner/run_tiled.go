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

func cmdRunTiled(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("run-tiled", flag.ContinueOnError)
	fs.SetOutput(stderr)
	manifestPath := fs.String("manifest", "", "Path to 2D spatial tile manifest JSON")
	inputPath := fs.String("input", "", "Full-frame input fp16 binary file (defaults to zeros if omitted)")
	altInputPath := fs.String("alt-input", "", "Alternate full-frame input fp16 binary file used on odd runs when --runs >= 2")
	outputOut := fs.String("output-out", "", "Write stitched full-frame output bytes to this path")
	expectedPath := fs.String("expected", "", "Expected stitched full-frame output fp16 binary for reference comparison")
	runs := fs.Int("runs", 1, "Number of consecutive timed runs for repeatability verification")
	warmup := fs.Int("warmup", 0, "Number of unmeasured warmup runs before timed --runs (checked for determinism)")
	inPlace := fs.Bool("in-place", false, "Use mmap in-place execution mode (requires 16 KiB pages)")
	pipeline := fs.Bool("pipeline", false, "Overlap CPU tile extract/stitch with ANE execution via double-buffered program slots (when >= 2 tiles)")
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
	if *manifestPath == "" {
		fmt.Fprintln(stderr, "error: --manifest PATH is required")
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

	manifest, err := ane.LoadTileManifest(*manifestPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: load tile manifest %q: %v\n", *manifestPath, err)
		return 1
	}

	var inputBytes []byte
	if *inputPath != "" {
		inputBytes, err = os.ReadFile(*inputPath)
		if err != nil {
			fmt.Fprintf(stderr, "error: read input %q: %v\n", *inputPath, err)
			return 1
		}
	}

	var altInputBytes []byte
	if *altInputPath != "" {
		altInputBytes, err = os.ReadFile(*altInputPath)
		if err != nil {
			fmt.Fprintf(stderr, "error: read alt-input %q: %v\n", *altInputPath, err)
			return 1
		}
	}

	var expectedBytes []byte
	if *expectedPath != "" {
		expectedBytes, err = os.ReadFile(*expectedPath)
		if err != nil {
			fmt.Fprintf(stderr, "error: read expected %q: %v\n", *expectedPath, err)
			return 1
		}
	}

	var maxULP *int
	if *maxULPVal >= 0 {
		v := *maxULPVal
		maxULP = &v
	}

	outBytes, report, err := ane.ExecuteTiled(tr, manifest, inputBytes, ane.TiledExecOptions{
		Device:   *device,
		Runs:     *runs,
		Warmup:   *warmup,
		InPlace:  *inPlace,
		Pipeline: *pipeline,
		AltInput: altInputBytes,
		Expected: expectedBytes,
		Atol:     *atol,
		Rtol:     *rtol,
		MaxULP:   maxULP,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	if *outputOut != "" {
		if err := os.MkdirAll(filepath.Dir(*outputOut), 0o755); err != nil {
			fmt.Fprintf(stderr, "error: create output dir: %v\n", err)
			return 1
		}
		if err := os.WriteFile(*outputOut, outBytes, 0o644); err != nil {
			fmt.Fprintf(stderr, "error: write output %q: %v\n", *outputOut, err)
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
		fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d mode=%s border=%s programs=%d tiles=%d runs=%d",
			report.Device, report.ABIVersion, report.ChipFamily, report.Mode, report.BorderMode,
			report.ProgramCount, report.TileCount, report.Runs)
		if report.Pipeline {
			fmt.Fprintf(stdout, " pipeline=true")
		}
		if report.Warmup > 0 {
			fmt.Fprintf(stdout, " warmup=%d", report.Warmup)
		}
		fmt.Fprintf(stdout, " min_ms=%.3f median_ms=%.3f p95_ms=%.3f mean_ms=%.3f size=%d sha256=%s",
			report.MinMS, report.MedianMS, report.P95MS, report.MeanMS, report.OutputSize, report.OutputSHA256)
		if report.AltOutputSHA256 != "" {
			fmt.Fprintf(stdout, " alt_sha256=%s", report.AltOutputSHA256)
		}
		fmt.Fprintln(stdout)
		for ti, tr := range report.Tiles {
			fmt.Fprintf(stdout, "tile[%d] (%s) [prog=%s in=(%d,%d) crop=(%d,%d) out=(%d,%d,%dx%d)]: min_ms=%.3f median_ms=%.3f p95_ms=%.3f mean_ms=%.3f\n",
				ti, tr.Name, tr.Program, tr.InY0, tr.InX0, tr.CropY, tr.CropX, tr.OutY0, tr.OutX0, tr.OutH, tr.OutW,
				tr.MinMS, tr.MedianMS, tr.P95MS, tr.MeanMS)
		}
		if report.Comparison != nil {
			c := report.Comparison
			fmt.Fprintf(stdout, "reference: passed=%t max_abs=%.6g max_rel=%.6g rmse=%.6g max_ulp=%d exact=%d/%d\n",
				c.Passed, c.MaxAbsErr, c.MaxRelErr, c.RMSE, c.MaxULPErr, c.ExactFP16Count, c.TotalElements)
		}
	}

	if report.Comparison != nil && !report.Comparison.Passed {
		return 1
	}
	return 0
}
