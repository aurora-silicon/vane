package main

import (
	"flag"
	"fmt"
	"io"

	"github.com/aurora-silicon/vane/internal/ane"
)

func cmdRunChain(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("run-chain", flag.ContinueOnError)
	fs.SetOutput(stderr)
	chainPath := fs.String("chain", "", "Path to unified v2 chain manifest JSON (kind=\"dag\" or kind=\"spatial_tile\")")
	pipeline := fs.Bool("pipeline", false, "Overlap CPU tile extract/stitch with ANE execution via double-buffered program slots (when kind is spatial_tile and >= 2 tiles)")
	var inputPaths stringSliceFlag
	fs.Var(&inputPaths, "input", "Input binary file (repeatable in chain manifest inputs order)")
	var altInputPaths stringSliceFlag
	fs.Var(&altInputPaths, "alt-input", "Alternate input binary file used on odd runs when --runs >= 2 (repeatable)")
	var outputOutPaths stringSliceFlag
	fs.Var(&outputOutPaths, "output-out", "Write graph output bytes to this path (repeatable in chain manifest outputs order)")
	var expectedPaths stringSliceFlag
	fs.Var(&expectedPaths, "expected", "Expected output fp16 binary for reference comparison (repeatable in chain manifest outputs order)")
	var common commonRunFlags
	common.register(fs, true)

	if err := fs.Parse(args); err != nil {
		return 1
	}
	if !common.validate(fs, stderr) {
		return 1
	}
	if *chainPath == "" {
		fmt.Fprintln(stderr, "error: --chain PATH is required")
		return 1
	}

	manifest, err := ane.LoadChainManifest(*chainPath)
	if err != nil {
		fmt.Fprintf(stderr, "error: load chain manifest %q: %v\n", *chainPath, err)
		return 1
	}
	if len(outputOutPaths) > manifest.OutputCount() {
		fmt.Fprintf(stderr, "error: provided %d --output-out paths, chain declares %d graph outputs\n", len(outputOutPaths), manifest.OutputCount())
		return 1
	}
	if len(expectedPaths) > manifest.OutputCount() {
		fmt.Fprintf(stderr, "error: provided %d --expected paths, chain declares %d graph outputs\n", len(expectedPaths), manifest.OutputCount())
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
	expectedPayloads, err := readFileList(expectedPaths, "expected", true)
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}

	outSlices, report, err := ane.ExecuteChain(tr, manifest, inputPayloads, ane.ChainExecOptions{
		Device:    common.device,
		Runs:      common.runs,
		Warmup:    common.warmup,
		InPlace:   common.inPlace,
		Pipeline:  *pipeline,
		AltInputs: altInputPayloads,
		Expected:  expectedPayloads,
		Atol:      common.atol,
		Rtol:      common.rtol,
		MaxULP:    common.maxULPPtr(),
	})
	if err != nil {
		return handleDeviceErr(stderr, err)
	}

	for oi, outPath := range outputOutPaths {
		if outPath == "" {
			continue
		}
		if err := writeFileWithDir(outPath, outSlices[oi], "output"); err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
	}

	if err := writeJSONReport(report, common.jsonOut, common.asJSON, stdout); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}
	if !common.asJSON {
		if report.Kind == ane.ChainKindSpatialTile {
			fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d kind=%s mode=%s border=%s programs=%d tiles=%d runs=%d",
				report.Device, report.ABIVersion, report.ChipFamily, report.Kind, report.Mode, report.BorderMode,
				report.ProgramCount, report.TileCount, report.Runs)
			if report.Pipeline {
				fmt.Fprintf(stdout, " pipeline=true")
			}
		} else {
			fmt.Fprintf(stdout, "device=%s abi=v%d chip=H%d mode=%s stages=%d runs=%d",
				report.Device, report.ABIVersion, report.ChipFamily, report.Mode, report.StageCount, report.Runs)
		}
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
			printRefComparison(stdout, oi, o.Comparison)
		}
	}

	for _, o := range report.Outputs {
		if o.Comparison != nil && !o.Comparison.Passed {
			return 1
		}
	}
	return 0
}
