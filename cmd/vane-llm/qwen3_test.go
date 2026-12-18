package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/tokenizer"
)

const qwen3ManifestJSON = `{
	"version": 1,
	"arch": "qwen3",
	"hidden_size": 1024,
	"num_layers": 2,
	"num_heads": 16,
	"num_kv_heads": 8,
	"head_dim": 128,
	"vocab_size": 151936,
	"ctx_len": 512,
	"rope_theta": 1000000.0,
	"mask_value": -10000.0,
	"eos_token_ids": [151645, 151643],
	"chat_template": "qwen3",
	"embed_path": "embed.bin",
	"tokenizer_path": "tokenizer.json",
	"decode_chunks": [{"chain": "decode/chunk_00/chain.json", "layer_start": 0, "layer_count": 2}],
	"final_norm_chain": "final_norm/chain.json",
	"lm_head_chunks": [{"chain": "lm_head/chunk_00/chain.json", "vocab_start": 0, "vocab_count": 151936}]
}`

func TestQwen3ManifestAccepted(t *testing.T) {
	m, err := ParseModelManifest([]byte(qwen3ManifestJSON), "/models/qwen3")
	if err != nil {
		t.Fatalf("ParseModelManifest qwen3: %v", err)
	}
	if m.Arch != "qwen3" || m.ChatTemplate != "qwen3" {
		t.Fatalf("arch=%q chat_template=%q, want qwen3/qwen3", m.Arch, m.ChatTemplate)
	}
	for _, bad := range []string{`"arch": "qwen3_5"`, `"arch": "qwen3_next"`} {
		raw := strings.Replace(qwen3ManifestJSON, `"arch": "qwen3"`, bad, 1)
		if _, err := ParseModelManifest([]byte(raw), ""); err == nil {
			t.Fatalf("expected rejection for %s", bad)
		}
	}
	raw := strings.Replace(qwen3ManifestJSON, `"chat_template": "qwen3"`, `"chat_template": "qwen3-nothink"`, 1)
	if _, err := ParseModelManifest([]byte(raw), ""); err == nil {
		t.Fatalf("expected rejection for unknown chat_template")
	}
	raw = strings.Replace(qwen3ManifestJSON, `"chat_template": "qwen3"`, `"chat_template": "qwen3_thinking"`, 1)
	if m, err := ParseModelManifest([]byte(raw), ""); err != nil || m.ChatTemplate != "qwen3_thinking" {
		t.Fatalf("ParseModelManifest qwen3_thinking: m=%v err=%v", m, err)
	}
}

func TestRenderPromptTemplates(t *testing.T) {
	const user = "What is 2+2?"
	chatml := "<|im_start|>system\nBe concise.<|im_end|>\n<|im_start|>user\nWhat is 2+2?<|im_end|>\n<|im_start|>assistant\n"
	cases := []struct {
		name     string
		template string
		opts     promptOpts
		want     string
		wantErr  string
	}{
		{"qwen3_default_thinks", "qwen3", promptOpts{system: "Be concise.", think: true}, chatml, ""},
		{"qwen3_no_think", "qwen3", promptOpts{system: "Be concise.", thinkSet: true, think: false},
			chatml + "<think>\n\n</think>\n\n", ""},
		{"chatml_unchanged", "chatml", promptOpts{system: "Be concise.", think: true}, chatml, ""},
		{"raw_without_template", "", promptOpts{think: true}, user, ""},
		{"chatml_flag_forces_chat", "", promptOpts{system: "Be concise.", chatSet: true, chat: true, think: true}, chatml, ""},
		{"chatml_flag_disables_chat", "qwen3", promptOpts{chatSet: true, chat: false, think: true}, user, ""},
		{"think_flag_needs_qwen3", "chatml", promptOpts{thinkSet: true, think: false}, "", `chat_template "qwen3" (--think or --think=false) or "qwen3_thinking" (always thinks, --think only), got "chatml"`},
		{"think_flag_conflicts_with_chatml_false", "qwen3", promptOpts{chatSet: true, chat: false, thinkSet: true, think: false}, "",
			"--think cannot be used with --chatml=false"},
		{"thinking_prefills_open_think", "qwen3_thinking", promptOpts{system: "Be concise.", think: true}, chatml + "<think>\n", ""},
		{"thinking_accepts_explicit_think", "qwen3_thinking", promptOpts{system: "Be concise.", thinkSet: true, think: true},
			chatml + "<think>\n", ""},
		{"thinking_rejects_think_false", "qwen3_thinking", promptOpts{thinkSet: true, think: false}, "", "always thinks"},
		{"thinking_chatml_flag_disables_chat", "qwen3_thinking", promptOpts{chatSet: true, chat: false, think: true}, user, ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := renderPrompt(tc.template, user, tc.opts)
			if tc.wantErr != "" {
				if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
					t.Fatalf("renderPrompt err=%v, want containing %q", err, tc.wantErr)
				}
				return
			}
			if err != nil {
				t.Fatalf("renderPrompt: %v", err)
			}
			if got != tc.want {
				t.Fatalf("renderPrompt = %q, want %q", got, tc.want)
			}
		})
	}
}

// writeThinkCLIModel writes a decode-only 1-layer model whose lm_head always
// picks EOS (256), so runCLI only feeds the prompt and stops.
func writeThinkCLIModel(t *testing.T, chatTemplate string) string {
	t.Helper()
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 128
		P          = ctxLen - 1
	)
	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}
	xBytes := SurfSpan(D, 1, 1)
	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xBytes, SurfSpan(headDim/2, 1, 1), SurfRow(ctxLen),
		SurfSpan(numKVHeads, P, headDim), SurfSpan(numKVHeads, 1, headDim))
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))
	raw, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": 1, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "chat_template": chatTemplate,
		"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
		"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), raw, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}
	return modelDir
}

func newThinkCLITransport(t *testing.T) *trackingMockTransport {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
	)
	xBytes := SurfSpan(D, 1, 1)
	kvNew := SurfSpan(numKVHeads, 1, headDim)
	offV := AlignUp(AlignUp(xBytes, 64)+kvNew, 64)
	decOut := AlignUp(offV+kvNew, 64)
	return newTrackingMockTransport(func(stageIdx int, inputs [][]byte, _ int) []byte {
		switch stageIdx {
		case 0:
			out := make([]byte, decOut)
			copy(out[:xBytes], inputs[0][:xBytes])
			return out
		case 1:
			out := make([]byte, SurfSpan(vocabSize, 1, 1))
			for v := 0; v < vocabSize; v++ {
				val := float32(-1.0)
				if v == 256 {
					val = 9.0
				}
				binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
			}
			return out
		default:
			t.Fatalf("unexpected stageIdx %d", stageIdx)
			return nil
		}
	})
}

func TestRunCLIThinkFlag(t *testing.T) {
	const user = "Hi"
	chat := "<|im_start|>user\nHi<|im_end|>\n<|im_start|>assistant\n"
	cases := []struct {
		name     string
		template string
		args     []string
		want     string // prompt text the tokens must decode to
		wantErr  string
	}{
		{"think_default", "qwen3", nil, chat, ""},
		{"think_false_prefills_empty_block", "qwen3", []string{"--think=false"}, chat + qwen3EmptyThink, ""},
		{"think_on_chatml_model", "chatml", []string{"--think=false"}, "", `chat_template "qwen3" (--think or --think=false) or "qwen3_thinking" (always thinks, --think only), got "chatml"`},
		{"think_with_chatml_false", "qwen3", []string{"--think=false", "--chatml=false"}, "", "--think cannot be used with --chatml=false"},
		{"think_with_prompt_tokens", "qwen3", []string{"--think=false", "--prompt-tokens", "72,105"}, "", "--think cannot be used with --prompt-tokens"},
		{"thinking_default_prefills_open_think", "qwen3_thinking", nil, chat + "<think>\n", ""},
		{"thinking_rejects_think_false", "qwen3_thinking", []string{"--think=false"}, "", "always thinks"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			modelDir := writeThinkCLIModel(t, tc.template)
			tr := newThinkCLITransport(t)
			args := []string{"--model-dir", modelDir, "--max-tokens", "1", "--json"}
			hasTokens := false
			for _, a := range tc.args {
				if a == "--prompt-tokens" {
					hasTokens = true
				}
			}
			if !hasTokens {
				args = append(args, "--prompt", user)
			}
			args = append(args, tc.args...)
			var stdout, stderr bytes.Buffer
			rc := runCLI(args, tr, &stdout, &stderr)
			if tc.wantErr != "" {
				if rc == 0 || !strings.Contains(stderr.String(), tc.wantErr) {
					t.Fatalf("runCLI rc=%d stderr=%q, want failure containing %q", rc, stderr.String(), tc.wantErr)
				}
				if tr.openCount != 0 {
					t.Fatalf("--think rejection opened the ANE device %d time(s), want 0", tr.openCount)
				}
				tr.assertZeroLeaks(t)
				return
			}
			if rc != 0 {
				t.Fatalf("runCLI rc=%d stderr=%s", rc, stderr.String())
			}
			var res GenerateResult
			if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal CLI JSON: %v (raw=%s)", err, stdout.String())
			}
			tok, err := tokenizer.Load(filepath.Join(modelDir, "tokenizer.json"))
			if err != nil {
				t.Fatalf("load tokenizer: %v", err)
			}
			wantIDs := tok.Encode(tc.want)
			if len(res.PromptTokens) != len(wantIDs) {
				t.Fatalf("prompt tokens len=%d, want %d (%q)", len(res.PromptTokens), len(wantIDs), tc.want)
			}
			for i := range wantIDs {
				if res.PromptTokens[i] != wantIDs[i] {
					t.Fatalf("prompt token[%d]=%d, want %d (%q)", i, res.PromptTokens[i], wantIDs[i], tc.want)
				}
			}
			tr.assertZeroLeaks(t)
		})
	}
}
