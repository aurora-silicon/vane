// Command vane-whisper is the zero-dependency pure-Go Whisper speech-to-text engine
// built on persistent Linux accel/ane ABI v3 PreparedChains.
package main

import (
	"encoding/binary"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"strconv"
	"strings"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/pkg/whisper"
)

func parsePromptTokens(s string) ([]int32, error) {
	parts := strings.Split(s, ",")
	out := make([]int32, 0, len(parts))
	for i, part := range parts {
		trimmed := strings.TrimSpace(part)
		if trimmed == "" {
			return nil, fmt.Errorf("prompt token[%d] is empty", i)
		}
		v, err := strconv.ParseInt(trimmed, 10, 32)
		if err != nil {
			return nil, fmt.Errorf("invalid prompt token[%d] %q: %w", i, trimmed, err)
		}
		if v < 0 {
			return nil, fmt.Errorf("prompt token[%d] = %d must be non-negative", i, v)
		}
		out = append(out, int32(v))
	}
	if len(out) == 0 {
		return nil, errors.New("prompt tokens must be non-empty")
	}
	return out, nil
}

func writeFloat32LE(path string, vals []float32) error {
	buf := make([]byte, len(vals)*4)
	for i, v := range vals {
		binary.LittleEndian.PutUint32(buf[4*i:], math.Float32bits(v))
	}
	if err := os.WriteFile(path, buf, 0o644); err != nil {
		return fmt.Errorf("write float32 file %q: %w", path, err)
	}
	return nil
}

func readFloat32LE(path string) ([]float32, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read float32 file %q: %w", path, err)
	}
	if len(raw)%4 != 0 {
		return nil, fmt.Errorf("float32 file %q size %d is not a multiple of 4", path, len(raw))
	}
	out := make([]float32, len(raw)/4)
	for i := range out {
		out[i] = math.Float32frombits(binary.LittleEndian.Uint32(raw[4*i:]))
	}
	return out, nil
}

func runCLI(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("vane-whisper", flag.ContinueOnError)
	fs.SetOutput(stderr)

	modelDir := fs.String("model-dir", "", "Path to Whisper bundle directory containing whisper.json (or path to whisper.json)")
	wavPath := fs.String("wav", "", "Path to 16 kHz 16-bit PCM WAV input audio file")
	melInPath := fs.String("mel-f32", "", "Optional precomputed row-major float32 [num_mel_bins, 3000] log-Mel binary (skips WAV/Mel)")
	dumpMel := fs.String("dump-mel", "", "Optional output path to dump computed float32 [num_mel_bins, 3000] log-Mel spectrogram")
	dumpStep0Logits := fs.String("dump-step0-logits", "", "Optional output path to dump raw step-0 float32 logits before suppression")
	lang := fs.String("lang", "en", "Whisper language code (e.g., en, pl, de, fr, ja)")
	task := fs.String("task", "transcribe", "Whisper task: transcribe or translate")
	timestamps := fs.Bool("timestamps", false, "Emit timestamp tokens instead of <|notimestamps|>")
	promptTokensFlag := fs.String("prompt-tokens", "", "Optional comma-separated explicit decoder prompt token IDs")
	maxTokens := fs.Int("max-tokens", 224, "Maximum number of generated tokens (0 = up to max_target_positions)")
	noSuppress := fs.Bool("no-suppress", false, "Disable generation_config.json suppress_tokens / begin_suppress_tokens")
	inPlace := fs.Bool("in-place", true, "Use mmap in-place ANE surface execution")
	device := fs.String("device", "", "Explicit /dev/accel/accel* device path (empty auto-discovers)")
	asJSON := fs.Bool("json", false, "Emit structured JSON summary to stdout instead of streaming text")
	quiet := fs.Bool("quiet", false, "Suppress timing summary on stderr")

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
	if *modelDir == "" {
		fmt.Fprintln(stderr, "error: --model-dir is required")
		return 1
	}
	if *wavPath == "" && *melInPath == "" {
		fmt.Fprintln(stderr, "error: one of --wav or --mel-f32 is required")
		return 1
	}
	if *wavPath != "" && *melInPath != "" {
		fmt.Fprintln(stderr, "error: --wav and --mel-f32 are mutually exclusive")
		return 1
	}
	if *maxTokens < 0 {
		fmt.Fprintf(stderr, "error: --max-tokens must be >= 0, got %d\n", *maxTokens)
		return 1
	}

	var explicitPrompt []int32
	if *promptTokensFlag != "" {
		var err error
		explicitPrompt, err = parsePromptTokens(*promptTokensFlag)
		if err != nil {
			fmt.Fprintf(stderr, "error: --prompt-tokens: %v\n", err)
			return 1
		}
	}

	eng, err := whisper.OpenWhisperEngine(tr, *modelDir, whisper.EngineOptions{
		Device:  *device,
		InPlace: *inPlace,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: open whisper engine: %v\n", err)
		return 1
	}
	defer eng.Close()

	var (
		mel       []float32
		melDur    time.Duration
		audioDurS float64
	)
	if *wavPath != "" {
		tMel := time.Now()
		samples, err := whisper.ReadWAV16kMono(*wavPath)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		audioDurS = float64(len(samples)) / float64(whisper.WhisperSampleRate)
		mel, err = whisper.ComputeWhisperLogMel(samples, eng.Manifest().NumMelBins)
		if err != nil {
			fmt.Fprintf(stderr, "error: compute log-mel: %v\n", err)
			return 1
		}
		melDur = time.Since(tMel)
	} else {
		mel, err = readFloat32LE(*melInPath)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
	}

	if *dumpMel != "" {
		if err := writeFloat32LE(*dumpMel, mel); err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
	}

	var onToken func(id int32, chunk string)
	if !*asJSON {
		onToken = func(_ int32, chunk string) {
			if chunk != "" {
				io.WriteString(stdout, chunk)
			}
		}
	}

	res, err := eng.TranscribeMel(mel, whisper.TranscribeConfig{
		Lang:         *lang,
		Task:         *task,
		Timestamps:   *timestamps,
		MaxTokens:    *maxTokens,
		NoSuppress:   *noSuppress,
		PromptTokens: explicitPrompt,
	}, onToken)
	if err != nil {
		fmt.Fprintf(stderr, "error: transcribe: %v\n", err)
		return 1
	}

	if melDur > 0 {
		res.MelMS = float64(melDur.Nanoseconds()) / 1e6
		res.TotalMS += res.MelMS
		totalS := res.TotalMS / 1000.0
		if totalS > 0 {
			res.RTF = totalS / float64(whisper.WhisperChunkSecs)
			res.Speedup30s = float64(whisper.WhisperChunkSecs) / totalS
			if audioDurS > 0 {
				res.AudioDurationS = audioDurS
				res.AudioSpeedup = audioDurS / totalS
			}
		}
	}

	if *dumpStep0Logits != "" {
		if err := writeFloat32LE(*dumpStep0Logits, eng.Step0Logits()); err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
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

	if !*quiet {
		if res.Text != "" && !strings.HasSuffix(res.Text, "\n") {
			fmt.Fprintln(stderr)
		}
		fmt.Fprintf(stderr,
			"mel_ms=%.2f encoder_stem_ms=%.2f encoder_ms=%.2f cross_kv_ms=%.2f decode_ms=%.2f decode_tok_s=%.2f total_ms=%.2f rtf=%.4f speedup_30s=%.2fx\n",
			res.MelMS, res.EncoderStemMS, res.EncoderMS, res.CrossKVMS, res.DecodeMS,
			res.DecodeTokS, res.TotalMS, res.RTF, res.Speedup30s)
	}
	return 0
}

func main() {
	os.Exit(runCLI(os.Args[1:], ane.LinuxTransport{}, os.Stdout, os.Stderr))
}
