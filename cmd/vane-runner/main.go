// Command vane-runner is the minimal, fail-closed Linux accel/ane ABI v3 device
// runner for semantically verified Vane chains (`chain.json` v2) and strided
// FP16 surface comparison.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/ref"
)

type stringSliceFlag []string

func (s *stringSliceFlag) String() string {
	return strings.Join(*s, ",")
}

func (s *stringSliceFlag) Set(v string) error {
	*s = append(*s, v)
	return nil
}

func usage(w io.Writer) {
	fmt.Fprintln(w, "Usage:")
	fmt.Fprintln(w, "  vane-runner probe [--abi N] [--device PATH] [--json]")
	fmt.Fprintln(w, "  vane-runner run-chain --chain PATH [--input PATH]... [--alt-input PATH]... [--output-out PATH]...")
	fmt.Fprintln(w, "                        [--expected PATH]... [--runs N] [--warmup N] [--in-place] [--pipeline] [--atol F] [--rtol F]")
	fmt.Fprintln(w, "                        [--max-ulp N] [--device PATH] [--json] [--json-out PATH]")
	fmt.Fprintln(w, "  vane-runner compare-surface --manifest PATH --actual PATH --expected PATH [--atol F] [--rtol F] [--max-ulp N] [--json]")
}

func runCLI(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	if len(args) == 0 || args[0] == "-h" || args[0] == "--help" {
		usage(stdout)
		return 0
	}
	switch args[0] {
	case "probe":
		return cmdProbe(args[1:], tr, stdout, stderr)
	case "run-chain":
		return cmdRunChain(args[1:], tr, stdout, stderr)
	case "compare-surface":
		return cmdCompareSurface(args[1:], stdout, stderr)
	default:
		fmt.Fprintf(stderr, "error: unknown subcommand %q\n", args[0])
		usage(stderr)
		return 1
	}
}

func cmdProbe(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("probe", flag.ContinueOnError)
	fs.SetOutput(stderr)
	abiFilter := fs.Uint("abi", 0, "Filter by ANE ABI version (0 = all, or 1/2/3)")
	device := fs.String("device", "", "Explicit /dev/accel/accel* device path")
	asJSON := fs.Bool("json", false, "Emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 1
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %v\n", fs.Args())
		return 1
	}
	if *abiFilter > 3 {
		fmt.Fprintf(stderr, "error: --abi must be 0 (all) or 1..3, got %d\n", *abiFilter)
		return 1
	}

	devs, err := ane.ProbeDevicesFilter(tr, *device, uint32(*abiFilter))
	if err != nil {
		return handleDeviceErr(stderr, err)
	}
	if len(devs) == 0 {
		if *asJSON {
			fmt.Fprintln(stdout, "[]")
		}
		if *abiFilter != 0 {
			fmt.Fprintf(stderr, "skip: no matching accel/ane ABI v%d device found\n", *abiFilter)
		} else {
			fmt.Fprintln(stderr, "skip: no matching accel/ane device found")
		}
		return ane.ExitSkip
	}
	if *asJSON {
		enc, _ := json.MarshalIndent(devs, "", "  ")
		fmt.Fprintln(stdout, string(enc))
		return 0
	}
	for _, d := range devs {
		if d.SectionSize != 0 || d.BindSize != 0 || d.ExecIOSize != 0 {
			fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d caps_size=%d section_size=%d bind_size=%d exec_io_size=%d cap_flags=0x%x external_surfaces=%t\n",
				d.Path, d.ABIVersion, d.ChipFamily, d.Size, d.SectionSize, d.BindSize, d.ExecIOSize, d.CapFlags, d.HasExternalSurfaces)
		} else {
			fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d caps_size=%d cap_flags=0x%x external_surfaces=%t\n",
				d.Path, d.ABIVersion, d.ChipFamily, d.Size, d.CapFlags, d.HasExternalSurfaces)
		}
	}
	return 0
}

type manifestSurface struct {
	ShortName string `json:"short_name"`
	Direction string `json:"direction"`
	Shape     []int  `json:"shape"`
	Strides   []int  `json:"strides"`
	Span      int    `json:"span"`
}

type manifestDoc struct {
	Surfaces []manifestSurface `json:"surfaces"`
}

func cmdCompareSurface(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("compare-surface", flag.ContinueOnError)
	fs.SetOutput(stderr)
	manifestPath := fs.String("manifest", "", "Path to manifest.json emitted by vane")
	actualPath := fs.String("actual", "", "Path to actual output surface binary")
	expectedPath := fs.String("expected", "", "Path to expected output surface binary")
	atol := fs.Float64("atol", 1e-3, "Absolute tolerance")
	rtol := fs.Float64("rtol", 1e-3, "Relative tolerance")
	maxULPVal := fs.Int("max-ulp", -1, "Maximum allowed fp16 ULP error (negative disables)")
	asJSON := fs.Bool("json", false, "Emit JSON comparison metrics")

	if err := fs.Parse(args); err != nil {
		return 1
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %v\n", fs.Args())
		return 1
	}
	if *manifestPath == "" || *actualPath == "" || *expectedPath == "" {
		fmt.Fprintln(stderr, "error: --manifest, --actual, and --expected are all required")
		return 1
	}

	mBytes, err := os.ReadFile(*manifestPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: read manifest %q: %v\n", *manifestPath, err)
		return 1
	}
	var doc manifestDoc
	if err := json.Unmarshal(mBytes, &doc); err != nil {
		fmt.Fprintf(stderr, "error: parse manifest %q: %v\n", *manifestPath, err)
		return 1
	}

	var outSurf *manifestSurface
	for i := range doc.Surfaces {
		if doc.Surfaces[i].Direction == "output" {
			outSurf = &doc.Surfaces[i]
			break
		}
	}
	if outSurf == nil {
		fmt.Fprintln(stderr, "error: manifest contains no output surface")
		return 1
	}
	if len(outSurf.Shape) != 4 || len(outSurf.Strides) != 3 {
		fmt.Fprintf(stderr, "error: invalid output surface shape %v or strides %v\n", outSurf.Shape, outSurf.Strides)
		return 1
	}

	actBytes, err := os.ReadFile(*actualPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: read actual %q: %v\n", *actualPath, err)
		return 1
	}
	expBytes, err := os.ReadFile(*expectedPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: read expected %q: %v\n", *expectedPath, err)
		return 1
	}

	n, c, h, w := outSurf.Shape[0], outSurf.Shape[1], outSurf.Shape[2], outSurf.Shape[3]
	bs, ps, rs := outSurf.Strides[0], outSurf.Strides[1], outSurf.Strides[2]

	actTensor, err := ref.UnpackSurface(actBytes, n, c, h, w, bs, ps, rs)
	if err != nil {
		fmt.Fprintf(stderr, "error: unpack actual surface: %v\n", err)
		return 1
	}
	expTensor, err := ref.UnpackSurface(expBytes, n, c, h, w, bs, ps, rs)
	if err != nil {
		fmt.Fprintf(stderr, "error: unpack expected surface: %v\n", err)
		return 1
	}

	var maxULP *int
	if *maxULPVal >= 0 {
		v := *maxULPVal
		maxULP = &v
	}

	res, err := ref.CompareFP16(actTensor.Data, expTensor.Data, *atol, *rtol, maxULP)
	if err != nil {
		fmt.Fprintf(stderr, "error: compare failed: %v\n", err)
		return 1
	}

	if *asJSON {
		raw, err := json.MarshalIndent(res, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "error: marshal comparison: %v\n", err)
			return 1
		}
		fmt.Fprintln(stdout, string(raw))
	} else {
		fmt.Fprintf(stdout, "passed=%t max_abs=%.6g max_rel=%.6g rmse=%.6g max_ulp=%d exact=%d/%d nonfinite_mismatches=%d\n",
			res.Passed, res.MaxAbsErr, res.MaxRelErr, res.RMSE, res.MaxULPErr, res.ExactFP16Count, res.TotalElements, res.NonfiniteMismatches)
	}

	if !res.Passed {
		return 1
	}
	return 0
}

func main() {
	os.Exit(runCLI(os.Args[1:], ane.LinuxTransport{}, os.Stdout, os.Stderr))
}
