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
	"github.com/aurora-silicon/vane/internal/ref"
)

type commonRunFlags struct {
	runs    int
	warmup  int
	inPlace bool
	atol    float64
	rtol    float64
	maxULP  int
	device  string
	asJSON  bool
	jsonOut string
}

func (f *commonRunFlags) register(fs *flag.FlagSet, withInPlace bool) {
	fs.IntVar(&f.runs, "runs", 1, "Number of consecutive timed runs for repeatability verification")
	fs.IntVar(&f.warmup, "warmup", 0, "Number of unmeasured warmup runs before timed --runs (checked for determinism)")
	if withInPlace {
		fs.BoolVar(&f.inPlace, "in-place", false, "Use mmap in-place execution mode (requires 16 KiB pages)")
	}
	fs.Float64Var(&f.atol, "atol", 1e-3, "Absolute tolerance for reference comparison")
	fs.Float64Var(&f.rtol, "rtol", 1e-3, "Relative tolerance for reference comparison")
	fs.IntVar(&f.maxULP, "max-ulp", -1, "Maximum allowed fp16 ULP error (negative disables)")
	fs.StringVar(&f.device, "device", "", "Explicit /dev/accel/accel* device path")
	fs.BoolVar(&f.asJSON, "json", false, "Emit JSON report to stdout")
	fs.StringVar(&f.jsonOut, "json-out", "", "Write JSON report to this path")
}

func (f *commonRunFlags) validate(fs *flag.FlagSet, stderr io.Writer) bool {
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %v\n", fs.Args())
		return false
	}
	if f.runs < 1 {
		fmt.Fprintf(stderr, "error: --runs must be >= 1, got %d\n", f.runs)
		return false
	}
	if f.warmup < 0 {
		fmt.Fprintf(stderr, "error: --warmup must be >= 0, got %d\n", f.warmup)
		return false
	}
	return true
}

func (f *commonRunFlags) maxULPPtr() *int {
	if f.maxULP < 0 {
		return nil
	}
	v := f.maxULP
	return &v
}

func readFileList(paths []string, kind string, allowEmpty bool) ([][]byte, error) {
	if len(paths) == 0 {
		return nil, nil
	}
	out := make([][]byte, 0, len(paths))
	for _, p := range paths {
		if allowEmpty && p == "" {
			out = append(out, nil)
			continue
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return nil, fmt.Errorf("read %s %q: %w", kind, p, err)
		}
		out = append(out, b)
	}
	return out, nil
}

func readOptionalFile(path, kind string) ([]byte, error) {
	if path == "" {
		return nil, nil
	}
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read %s %q: %w", kind, path, err)
	}
	return b, nil
}

func writeFileWithDir(path string, data []byte, kind string) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return fmt.Errorf("create %s dir: %w", kind, err)
	}
	if err := os.WriteFile(path, data, 0o644); err != nil {
		return fmt.Errorf("write %s %q: %w", kind, path, err)
	}
	return nil
}

func writeJSONReport(report any, jsonOut string, asJSON bool, stdout io.Writer) error {
	if jsonOut == "" && !asJSON {
		return nil
	}
	raw, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal report: %w", err)
	}
	if jsonOut != "" {
		buf := make([]byte, len(raw)+1)
		copy(buf, raw)
		buf[len(raw)] = '\n'
		if err := writeFileWithDir(jsonOut, buf, "json-out"); err != nil {
			return err
		}
	}
	if asJSON {
		fmt.Fprintln(stdout, string(raw))
	}
	return nil
}

func printRefComparison(w io.Writer, idx int, c *ref.ComparisonResult) {
	if c == nil {
		return
	}
	if idx >= 0 {
		fmt.Fprintf(w, "reference[%d]: passed=%t max_abs=%.6g max_rel=%.6g rmse=%.6g max_ulp=%d exact=%d/%d\n",
			idx, c.Passed, c.MaxAbsErr, c.MaxRelErr, c.RMSE, c.MaxULPErr, c.ExactFP16Count, c.TotalElements)
		return
	}
	fmt.Fprintf(w, "reference: passed=%t max_abs=%.6g max_rel=%.6g rmse=%.6g max_ulp=%d exact=%d/%d\n",
		c.Passed, c.MaxAbsErr, c.MaxRelErr, c.RMSE, c.MaxULPErr, c.ExactFP16Count, c.TotalElements)
}

func printSingleRunReport(w io.Writer, report ane.RunReport) {
	fmt.Fprintf(w, "device=%s abi=v%d chip=H%d mode=%s runs=%d",
		report.Device, report.ABIVersion, report.ChipFamily, report.Mode, report.Runs)
	if report.Warmup > 0 {
		fmt.Fprintf(w, " warmup=%d", report.Warmup)
	}
	fmt.Fprintf(w, " min_ms=%.3f median_ms=%.3f p95_ms=%.3f mean_ms=%.3f sha256=%s",
		report.MinMS, report.MedianMS, report.P95MS, report.MeanMS, report.OutputSHA256)
	if report.AltOutputSHA256 != "" {
		fmt.Fprintf(w, " alt_sha256=%s", report.AltOutputSHA256)
	}
	fmt.Fprintln(w)
	if len(report.Outputs) > 1 {
		for oi, o := range report.Outputs {
			fmt.Fprintf(w, "output[%d] (%s): offset=%d size=%d sha256=%s\n", oi, o.Name, o.Offset, o.OutputSize, o.OutputSHA256)
			printRefComparison(w, oi, o.Comparison)
		}
	} else {
		printRefComparison(w, -1, report.Comparison)
	}
}

func handleDeviceErr(stderr io.Writer, err error) int {
	if errors.Is(err, ane.ErrNoMatchingDevice) {
		fmt.Fprintf(stderr, "skip: %v\n", err)
		return ane.ExitSkip
	}
	fmt.Fprintf(stderr, "error: %v\n", err)
	return 1
}
