// Command vane-parakeet is the zero-dependency pure-Go NVIDIA Parakeet-TDT
// FastConformer speech-to-text engine built on persistent Linux accel/ane ABI v3 PreparedChains.
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/pkg/parakeet"
)

func runCLI(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("vane-parakeet", flag.ContinueOnError)
	fs.SetOutput(stderr)

	modelPath := fs.String("model", "", "Path to Parakeet-TDT bundle directory containing manifest.json (or path to manifest.json)")
	wavPath := fs.String("wav", "", "Path to 16 kHz 16-bit PCM WAV input audio file")
	maxSymbols := fs.Int("max-symbols", 0, "Maximum emitted symbols per encoder frame on dur=0 (0 = manifest default)")
	asJSON := fs.Bool("json", false, "Emit structured JSON summary to stdout")
	stream := fs.Bool("stream", false, "Stream decoded UTF-8 tokens to stdout as they are generated")
	profile := fs.Bool("profile", false, "Print per-stage timing breakdown to stderr")
	verbose := fs.Bool("verbose", false, "Print model, residency, audio, token, and timing details to stderr")
	device := fs.String("device", "", "Explicit /dev/accel/accel* device path (empty auto-discovers)")
	inPlace := fs.Bool("in-place", true, "Use mmap in-place ANE surface execution")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 1
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %v\n", fs.Args())
		return 1
	}
	if *modelPath == "" {
		fmt.Fprintln(stderr, "error: -model is required")
		return 1
	}
	if *wavPath == "" {
		fmt.Fprintln(stderr, "error: -wav is required")
		return 1
	}
	if *maxSymbols < 0 {
		fmt.Fprintf(stderr, "error: -max-symbols must be >= 0, got %d\n", *maxSymbols)
		return 1
	}

	eng, err := parakeet.OpenParakeetEngine(tr, *modelPath, parakeet.EngineOptions{
		Device:  *device,
		InPlace: *inPlace,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: open parakeet engine: %v\n", err)
		return 1
	}
	defer eng.Close()

	var onToken func(id int32, chunk string)
	if *stream && !*asJSON {
		onToken = func(_ int32, chunk string) {
			if chunk != "" {
				_, _ = io.WriteString(stdout, chunk)
			}
		}
	}

	res, err := eng.TranscribeWAV(*wavPath, parakeet.TranscribeConfig{
		MaxSymbols: *maxSymbols,
	}, onToken)
	if err != nil {
		fmt.Fprintf(stderr, "error: transcribe: %v\n", err)
		return 1
	}

	if *asJSON {
		raw, err := json.MarshalIndent(res, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "error: marshal result: %v\n", err)
			return 1
		}
		fmt.Fprintln(stdout, string(raw))
		return 0
	}

	if *stream {
		if res.Text != "" && !strings.HasSuffix(res.Text, "\n") {
			fmt.Fprintln(stdout)
		}
	} else {
		fmt.Fprintln(stdout, res.Text)
	}

	if *verbose {
		m := eng.Manifest()
		fmt.Fprintf(stderr,
			"model=%s target=%s dtype=%s d_model=%d enc_layers=%d pred_hidden=%d joint_hidden=%d vocab=%d mode=%s audio_s=%.3f valid_mel=%d/%d valid_enc=%d/%d tokens=%d joint_steps=%d pred_steps=%d ids=%v\n",
			m.ModelName, m.Target, m.DType, m.DModel, m.EncoderLayers, m.PredHidden, m.JointHidden, m.VocabSize,
			res.ResidencyMode, res.AudioDurationS, res.ValidMelLen, res.TMel, res.ValidEncLen, res.TEnc,
			res.GeneratedCount, res.JointSteps, res.PredSteps, res.GeneratedTokens)
	}
	if *profile || *verbose {
		fmt.Fprintf(stderr,
			"mel_ms=%.2f encoder_stem_ms=%.2f encoder_ms=%.2f phase_swap_ms=%.2f decode_ms=%.2f (pred=%.2f joint=%.2f) decode_tok_s=%.2f total_ms=%.2f rtf=%.4f realtime=%.2fx bucket_rtf=%.4f bucket_speedup=%.2fx\n",
			res.MelMS, res.EncoderStemMS, res.EncoderMS, res.PhaseSwapMS,
			res.DecodeMS, res.PredStepMS, res.JointStepMS,
			res.DecodeTokS, res.TotalMS, res.RTF, res.RealtimeFactor,
			res.BucketRTF, res.BucketSpeedup)
	}
	return 0
}

func main() {
	os.Exit(runCLI(os.Args[1:], ane.LinuxTransport{}, os.Stdout, os.Stderr))
}
