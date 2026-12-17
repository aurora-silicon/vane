// Command vane-moonshine is the zero-dependency pure-Go Moonshine speech-to-text engine
// built on persistent Linux accel/ane ABI v3 PreparedChains.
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
	"github.com/aurora-silicon/vane/pkg/moonshine"
)

func runCLI(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("vane-moonshine", flag.ContinueOnError)
	fs.SetOutput(stderr)

	modelPath := fs.String("model", "", "Path to Moonshine bundle directory containing manifest.json (or path to manifest.json)")
	wavPath := fs.String("wav", "", "Path to 16 kHz 16-bit PCM WAV input audio file")
	maxTokens := fs.Int("max-tokens", 0, "Maximum number of generated tokens (0 = up to max_dec_len - 1)")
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
	if *maxTokens < 0 {
		fmt.Fprintf(stderr, "error: -max-tokens must be >= 0, got %d\n", *maxTokens)
		return 1
	}

	eng, err := moonshine.OpenMoonshineEngine(tr, *modelPath, moonshine.EngineOptions{
		Device:  *device,
		InPlace: *inPlace,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: open moonshine engine: %v\n", err)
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

	res, err := eng.TranscribeWAV(*wavPath, moonshine.TranscribeConfig{
		MaxTokens: *maxTokens,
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
			"model=%s target=%s dtype=%s d_model=%d enc_layers=%d dec_layers=%d mode=%s audio_s=%.3f valid_enc=%d/%d generated=%d stop=%s tokens=%v\n",
			m.ModelName, m.Target, m.DType, m.DModel, m.EncoderLayers, m.DecoderLayers,
			res.ResidencyMode, res.AudioDurationS, res.ValidEncLen, res.SEnc,
			res.GeneratedCount, res.StopReason, res.GeneratedTokens)
	}
	if *profile || *verbose {
		fmt.Fprintf(stderr,
			"frame_ms=%.2f encoder_stem_ms=%.2f encoder_ms=%.2f cross_kv_ms=%.2f phase_swap_ms=%.2f decode_ms=%.2f (layers=%.2f norm=%.2f lm_head=%.2f) decode_tok_s=%.2f total_ms=%.2f rtf=%.4f realtime=%.2fx\n",
			res.FrameMS, res.EncoderStemMS, res.EncoderMS, res.CrossKVMS, res.PhaseSwapMS,
			res.DecodeMS, res.DecodeLayersMS, res.FinalNormMS, res.LMHeadMS,
			res.DecodeTokS, res.TotalMS, res.RTF, res.RealtimeFactor)
	}
	return 0
}

func main() {
	os.Exit(runCLI(os.Args[1:], ane.LinuxTransport{}, os.Stdout, os.Stderr))
}
