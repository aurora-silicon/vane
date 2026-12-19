// Command vane-llm is the zero-dependency pure-Go autoregressive LLM inference
// engine built on persistent Linux accel/ane ABI v3 PreparedChains.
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

	"github.com/aurora-silicon/vane/internal/ane"
)

func formatChatML(system, prompt string) string {
	var b strings.Builder
	if system != "" {
		b.WriteString("<|im_start|>system\n")
		b.WriteString(system)
		b.WriteString("<|im_end|>\n")
	}
	b.WriteString("<|im_start|>user\n")
	b.WriteString(prompt)
	b.WriteString("<|im_end|>\n<|im_start|>assistant\n")
	return b.String()
}

// qwen3EmptyThink is what the Qwen3 chat template appends after the assistant
// header when enable_thinking is false.
const qwen3EmptyThink = "<think>\n\n</think>\n\n"

// qwen3OpenThink is what Qwen3 Thinking-2507 chat templates always append after
// the assistant header; the model continues the reasoning and closes it itself.
const qwen3OpenThink = "<think>\n"

// checkThinkFlag rejects an explicit --think the manifest chat template cannot honor.
// It enforces the rule in the --think help text: "qwen3" takes --think or
// --think=false, "qwen3_thinking" always thinks and takes --think only.
func checkThinkFlag(template string, think bool) error {
	switch template {
	case "qwen3":
		return nil
	case "qwen3_thinking":
		if !think {
			return errors.New("--think=false is not supported by chat_template \"qwen3_thinking\" (always thinks, --think only)")
		}
		return nil
	default:
		return fmt.Errorf("--think needs chat_template \"qwen3\" (--think or --think=false) or \"qwen3_thinking\" (always thinks, --think only), got %q", template)
	}
}

// promptOpts carries the prompt-formatting CLI flags; *Set records whether the
// flag was passed explicitly.
type promptOpts struct {
	system   string
	chatSet  bool
	chat     bool
	thinkSet bool
	think    bool
}

// renderPrompt formats a single-turn text prompt for the manifest chat template.
// "chatml", "qwen3" and "qwen3_thinking" all use ChatML; "qwen3" also appends the
// empty think block when think is false, and "qwen3_thinking" always appends an open
// think block. --chatml overrides whether any chat formatting is applied.
func renderPrompt(template, prompt string, o promptOpts) (string, error) {
	if o.thinkSet {
		if err := checkThinkFlag(template, o.think); err != nil {
			return "", err
		}
	}
	if o.thinkSet && o.chatSet && !o.chat {
		return "", errors.New("--think cannot be used with --chatml=false")
	}
	useChat := template != ""
	if o.chatSet {
		useChat = o.chat
	}
	if !useChat {
		return prompt, nil
	}
	text := formatChatML(o.system, prompt)
	switch {
	case template == "qwen3" && !o.think:
		text += qwen3EmptyThink
	case template == "qwen3_thinking":
		text += qwen3OpenThink
	}
	return text, nil
}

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

func writeLogitsF32(path string, logits []float32) error {
	buf := make([]byte, len(logits)*4)
	for i, v := range logits {
		binary.LittleEndian.PutUint32(buf[4*i:], math.Float32bits(v))
	}
	if err := os.WriteFile(path, buf, 0o644); err != nil {
		return fmt.Errorf("write logits %q: %w", path, err)
	}
	return nil
}

func runCLI(args []string, tr ane.Transport, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("vane-llm", flag.ContinueOnError)
	fs.SetOutput(stderr)

	modelDir := fs.String("model-dir", "", "Path to model directory containing model.json (or path to model.json)")
	prompt := fs.String("prompt", "", "Input text prompt")
	promptTokensFlag := fs.String("prompt-tokens", "", "Comma-separated explicit prompt token IDs (skips tokenizer)")
	system := fs.String("system", "", "Optional system prompt (used with ChatML formatting)")
	chatML := fs.Bool("chatml", false, "Format prompt using ChatML template (defaults to model manifest chat_template)")
	think := fs.Bool("think", true, "Qwen3 thinking models: let the model reason in a <think> block first. chat_template \"qwen3\" takes --think or --think=false (false pre-fills an empty block); \"qwen3_thinking\" always thinks, --think only")
	maxTokens := fs.Int("max-tokens", 64, "Maximum number of tokens to generate")
	temp := fs.Float64("temp", 0.0, "Sampling temperature (<= 0 for greedy argmax)")
	topK := fs.Int("top-k", 40, "Top-k sampling cutoff (0 disables)")
	topP := fs.Float64("top-p", 0.95, "Nucleus (top-p) sampling threshold")
	seed := fs.Int64("seed", 42, "Deterministic PRNG seed for stochastic sampling")
	inPlace := fs.Bool("in-place", true, "Use mmap in-place ANE surface execution")
	streamDecode := fs.Bool("stream-decode", false, "Allow on-demand decode chunk streaming when decode chunks exceed ANE aperture or memory")
	device := fs.String("device", "", "Explicit /dev/accel/accel* device path (empty auto-discovers)")
	dumpLogits := fs.String("dump-logits", "", "Optional output path for final float32 little-endian logits")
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
	if *prompt == "" && *promptTokensFlag == "" {
		fmt.Fprintln(stderr, "error: one of --prompt or --prompt-tokens is required")
		return 1
	}
	if *prompt != "" && *promptTokensFlag != "" {
		fmt.Fprintln(stderr, "error: --prompt and --prompt-tokens are mutually exclusive")
		return 1
	}
	if *maxTokens < 0 {
		fmt.Fprintf(stderr, "error: --max-tokens must be >= 0, got %d\n", *maxTokens)
		return 1
	}

	chatMLSet := false
	thinkSet := false
	fs.Visit(func(f *flag.Flag) {
		switch f.Name {
		case "chatml":
			chatMLSet = true
		case "think":
			thinkSet = true
		}
	})

	// Reject --think misuse before OpenEngine touches the ANE device.
	if thinkSet {
		if *promptTokensFlag != "" {
			fmt.Fprintln(stderr, "error: --think cannot be used with --prompt-tokens")
			return 1
		}
		if chatMLSet && !*chatML {
			fmt.Fprintln(stderr, "error: --think cannot be used with --chatml=false")
			return 1
		}
		m, err := LoadModelManifest(*modelDir)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := checkThinkFlag(m.ChatTemplate, *think); err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
	}

	eng, err := OpenEngine(tr, *modelDir, EngineOptions{
		Device:       *device,
		InPlace:      *inPlace,
		StreamDecode: *streamDecode,
	})
	if err != nil {
		if errors.Is(err, ane.ErrNoMatchingDevice) {
			fmt.Fprintf(stderr, "skip: %v\n", err)
			return ane.ExitSkip
		}
		fmt.Fprintf(stderr, "error: open engine: %v\n", err)
		return 1
	}
	defer eng.Close()

	var promptIDs []int32
	if *promptTokensFlag != "" {
		promptIDs, err = parsePromptTokens(*promptTokensFlag)
		if err != nil {
			fmt.Fprintf(stderr, "error: --prompt-tokens: %v\n", err)
			return 1
		}
	} else {
		text, err := renderPrompt(eng.Manifest().ChatTemplate, *prompt, promptOpts{
			system:   *system,
			chatSet:  chatMLSet,
			chat:     *chatML,
			thinkSet: thinkSet,
			think:    *think,
		})
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		promptIDs = eng.Tokenizer().Encode(text)
		bos := eng.Manifest().BOSTokenID
		if bos >= 0 && (len(promptIDs) == 0 || promptIDs[0] != bos) {
			promptIDs = append([]int32{bos}, promptIDs...)
		}
		if len(promptIDs) == 0 {
			fmt.Fprintln(stderr, "error: encoded prompt produced 0 tokens")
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

	res, err := eng.Generate(promptIDs, GenerateConfig{
		MaxTokens: *maxTokens,
		Sample: SampleParams{
			Temp: *temp,
			TopK: *topK,
			TopP: *topP,
		},
		Seed: *seed,
	}, onToken)
	if err != nil {
		fmt.Fprintf(stderr, "error: generate: %v\n", err)
		return 1
	}

	if *dumpLogits != "" {
		if err := writeLogitsF32(*dumpLogits, eng.LastLogits()); err != nil {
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
		fmt.Fprintf(stderr, "prefill_tokens=%d prefill_ms=%.2f decode_tokens=%d decode_tok_s=%.2f decode_ms_per_tok=%.2f\n",
			res.PrefillTokens, res.PrefillMS, res.DecodeTokens, res.DecodeTokS, res.DecodeMSPerTok)
	}
	return 0
}

func main() {
	os.Exit(runCLI(os.Args[1:], ane.LinuxTransport{}, os.Stdout, os.Stderr))
}
