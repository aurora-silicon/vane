package main

import (
	"flag"
	"fmt"
	"io"

	"github.com/aurora-silicon/vane/internal/ane"
)

func cmdRunV2(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("run-v2", flag.ContinueOnError)
	fs.SetOutput(stderr)
	bundlePath := fs.String("bundle", "", "Path to ABI v2 JSON bundle manifest")
	var inputPaths stringSliceFlag
	fs.Var(&inputPaths, "input", "Input binary file (repeatable in bundle input IO order)")
	var altInputPaths stringSliceFlag
	fs.Var(&altInputPaths, "alt-input", "Alternate input binary file used on odd runs when --runs > 1 (repeatable)")
	outputOut := fs.String("output-out", "", "Write primary output buffer bytes to this path")
	expectedPath := fs.String("expected", "", "Expected output fp16 binary for direct byte comparison")
	priority := fs.Int("priority", 0, "Override bundle execution priority (2..7)")
	timeoutMS := fs.Int("timeout-ms", 0, "Override bundle completion timeout in ms (0..5000; 0 uses kernel default 5000)")
	var common commonRunFlags
	common.register(fs, false)

	if err := fs.Parse(args); err != nil {
		return 1
	}
	if !common.validate(fs, stderr) {
		return 1
	}
	if *bundlePath == "" {
		fmt.Fprintln(stderr, "error: --bundle PATH is required")
		return 1
	}

	visited := map[string]bool{}
	fs.Visit(func(f *flag.Flag) {
		visited[f.Name] = true
	})

	bundle, err := ane.LoadV2Bundle(*bundlePath)
	if err != nil {
		fmt.Fprintf(stderr, "error: load bundle %q: %v\n", *bundlePath, err)
		return 1
	}
	if visited["priority"] {
		if *priority < ane.MinPriorityV2 || *priority > ane.MaxPriorityV2 {
			fmt.Fprintf(stderr, "error: --priority %d out of range [%d, %d]\n", *priority, ane.MinPriorityV2, ane.MaxPriorityV2)
			return 1
		}
		bundle.Priority = uint32(*priority)
	}
	if visited["timeout-ms"] {
		if *timeoutMS < 0 || *timeoutMS > ane.MaxTimeoutMSV2 {
			fmt.Fprintf(stderr, "error: --timeout-ms %d out of range [0, %d]\n", *timeoutMS, ane.MaxTimeoutMSV2)
			return 1
		}
		bundle.TimeoutMS = uint32(*timeoutMS)
	}
	if err := ane.ValidateV2Bundle(bundle); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	inputPayloads, err := readFileList(inputPaths, "input", false)
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}
	altInputPayloads, err := readFileList(altInputPaths, "alt-input", false)
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}
	expectedBytes, err := readOptionalFile(*expectedPath, "expected")
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	fd, caps, err := ane.DiscoverDeviceABI(tr, common.device, ane.ABIV2, ane.ChipH14)
	if err != nil {
		return handleDeviceErr(stderr, err)
	}
	defer tr.Close(fd)

	outBytes, report, err := ane.ExecuteV2(tr, fd, caps, bundle, inputPayloads, ane.ExecOptions{
		Runs:      common.runs,
		Warmup:    common.warmup,
		AltInputs: altInputPayloads,
		Expected:  expectedBytes,
		Atol:      common.atol,
		Rtol:      common.rtol,
		MaxULP:    common.maxULPPtr(),
	})
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	if *outputOut != "" {
		if err := writeFileWithDir(*outputOut, outBytes, "output"); err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
	}

	if err := writeJSONReport(report, common.jsonOut, common.asJSON, stdout); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}
	if !common.asJSON {
		printSingleRunReport(stdout, report)
	}

	if report.Comparison != nil && !report.Comparison.Passed {
		return 1
	}
	return 0
}
