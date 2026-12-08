package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeTempFile(t *testing.T, root, rel, content string) {
	t.Helper()
	path := filepath.Join(root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(path), err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func TestSelftest(t *testing.T) {
	var stdout, stderr bytes.Buffer
	code := runCLI([]string{"selftest"}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("selftest exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] lean-guard selftest:") {
		t.Fatalf("unexpected selftest stdout: %q", stdout.String())
	}
	if stderr.Len() != 0 {
		t.Fatalf("unexpected selftest stderr: %q", stderr.String())
	}
}

func TestCLIUsage(t *testing.T) {
	cases := [][]string{
		{},
		{"unknown"},
		{"selftest", "."},
		{"forbidden", ".", "extra"},
		{"tcb", ".", "extra"},
		{"evidence", ".", "extra"},
		{"pins", ".", "extra"},
		{"legacy-ratchet", ".", "extra"},
	}
	for _, args := range cases {
		var stdout, stderr bytes.Buffer
		code := runCLI(args, &stdout, &stderr)
		if code != 2 {
			t.Errorf("runCLI(%v) = %d, want 2 (stderr=%q)", args, code, stderr.String())
		}
		if stdout.Len() != 0 {
			t.Errorf("runCLI(%v) unexpected stdout: %q", args, stdout.String())
		}
		if !strings.Contains(stderr.String(), "lean-guard forbidden") {
			t.Errorf("runCLI(%v) stderr missing usage: %q", args, stderr.String())
		}
	}
}

func TestRawStringsFailClosed(t *testing.T) {
	cases := []struct {
		src      string
		wantLine string
	}{
		{"def x := r\"hello\"\n", "raw.lean:1:"},
		{"def x := r#\"hello\" unsafe#\n", "raw.lean:1:"},
		{"def x := r##\"hello\"##\n", "raw.lean:1:"},
		{"def x := s!r#\"hello\"#\n", "raw.lean:1:"},
		{"def x := s!\"{r#\"nested\"#}\"\n", "raw.lean:1:"},
		{"-- ok\n\ndef x := r#\"line3\"#\n", "raw.lean:3:"},
		{"def x := (r\"paren\")\n", "raw.lean:1:"},
	}
	for _, tc := range cases {
		_, err := stripLean(tc.src, "raw.lean")
		if err == nil {
			t.Errorf("stripLean(%q) succeeded, want raw-string error", tc.src)
			continue
		}
		if !strings.Contains(err.Error(), tc.wantLine) {
			t.Errorf("stripLean(%q) error = %q, want substring %q", tc.src, err.Error(), tc.wantLine)
		}
		if !strings.Contains(err.Error(), "raw string literal is forbidden") {
			t.Errorf("stripLean(%q) error = %q, want raw string message", tc.src, err.Error())
		}
	}
}

func TestInterpolationsAndTokens(t *testing.T) {
	badCases := []struct {
		src      string
		expected string
		line     string
	}{
		{"def x := s!\"hello {unsafe foo}\"\n", "unsafe", "bad.lean:1:"},
		{"def x := m!\"hello {skipKernelTC}\"\n", "skipKernelTC", "bad.lean:1:"},
		{"def x := f!\"hello {({ a := sorry } : T)}\"\n", "sorry", "bad.lean:1:"},
		{"def x := s! \"space {admit}\"\n", "admit", "bad.lean:1:"},
		{"def x := s! /- comment -/ \"block {bv_decide}\"\n", "bv_decide", "bad.lean:1:"},
		{"def x := s! -- comment\n\"after {native_decide}\"\n", "native_decide", "bad.lean:2:"},
		{"def x := s!\"nested {s!\"inner {unsafe foo}\"}\"\n", "unsafe", "bad.lean:1:"},
		{"def x := s!\"escaped backslash \\\\{unsafe foo}\"\n", "unsafe", "bad.lean:1:"},
		{"def x := s!\"comment {-- }\nunsafe}\"\n", "unsafe", "bad.lean:2:"},
		{"def x := s!\"block {/- } -/\nimplemented_by}\"\n", "implemented_by", "bad.lean:2:"},
		{"def x := s!\"char {'}' ++ unsafe}\"\n", "unsafe", "bad.lean:1:"},
		{"set_option debug.skipKernelTC true\n", "skipKernelTC", "bad.lean:1:"},
		{"@[extern \"foo\"] opaque f : Unit\n", "extern", "bad.lean:1:"},
		{"def c := '\"' ++ unsafe\n", "unsafe", "bad.lean:1:"},
		{"def f (x' y' : Nat) := sorry\n", "sorry", "bad.lean:1:"},
		{"def x := \"multiline\nstring\"\n\ndef y := sorry\n", "sorry", "bad.lean:4:"},
	}
	for _, tc := range badCases {
		hits, err := scanSource(tc.src, "bad.lean")
		if err != nil {
			t.Errorf("scanSource(%q) unexpected error: %v", tc.src, err)
			continue
		}
		want := tc.line + " forbidden `" + tc.expected + "`"
		found := false
		for _, h := range hits {
			if h == want {
				found = true
				break
			}
		}
		if !found {
			t.Errorf("scanSource(%q) = %v, want %q", tc.src, hits, want)
		}
	}
}

func TestCleanSourcesAndPrimedIdentifiers(t *testing.T) {
	okCases := []string{
		"def x := \"unsafe sorry extern skipKernelTC r#\\\"\"\n",
		"def x := s!\"unsafe \\{sorry} {if b then \"extern\" else \"admit\"}\"\n",
		"def x := \"\\\\r\"\n",
		"def x := \"r\"\n",
		"-- r#\"comment\"# unsafe\n",
		"/- r\"block\" skipKernelTC -/\n",
		"/- outer /- inner -/ still comment sorry -/\n",
		"def foo' := 'a'\ndef bar := foo' + 'a'\n",
		"def x' := \"sorry\"\n",
		"def c1 := '\\''\ndef c2 := '\\n'\ndef c3 := '\\x41'\ndef c4 := '\\u0041'\ndef c5 := '\"'\ndef ok := \"unsafe\"\n",
		"def my_sorry := 1\ndef unsafely := 2\ndef αsorry := 3\ndef sorry₁ := 4\n",
		"def str\"notraw\" := 1\n",
		"def is! \"notinterp {sorry}\" := 1\n",
	}
	for _, sample := range okCases {
		hits, err := scanSource(sample, "ok.lean")
		if err != nil {
			t.Errorf("scanSource(%q) unexpected error: %v", sample, err)
			continue
		}
		if len(hits) != 0 {
			t.Errorf("scanSource(%q) = %v, want no hits", sample, hits)
		}
	}
}

func TestUnterminatedConstructs(t *testing.T) {
	cases := []struct {
		name     string
		src      string
		wantFile string
		wantMsg  string
	}{
		{
			name:     "unterminated block comment",
			src:      "def a := 1\n/- oops\nstill open\n",
			wantFile: "bad.lean:2:",
			wantMsg:  "unterminated block comment",
		},
		{
			name:     "unterminated nested block comment",
			src:      "/- outer\n/- inner -/\nnever closed",
			wantFile: "bad.lean:1:",
			wantMsg:  "unterminated block comment",
		},
		{
			name:     "unterminated string literal",
			src:      "def a := 1\ndef s := \"hello\nworld",
			wantFile: "bad.lean:2:",
			wantMsg:  "unterminated string literal",
		},
		{
			name:     "unterminated string trailing backslash",
			src:      "def s := \"abc\\",
			wantFile: "bad.lean:1:",
			wantMsg:  "unterminated string literal",
		},
		{
			name:     "unterminated string interpolation",
			src:      "def s := s!\"hi {foo\nbar",
			wantFile: "bad.lean:2:",
			wantMsg:  "unterminated string interpolation",
		},
		{
			name:     "unterminated nested brace interpolation",
			src:      "def s := s!\"hi { { a := 1 }\n",
			wantFile: "bad.lean:2:",
			wantMsg:  "unterminated string interpolation",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := stripLean(tc.src, "bad.lean")
			if err == nil {
				t.Fatalf("stripLean(%q) succeeded, want error %q", tc.src, tc.wantMsg)
			}
			if !strings.Contains(err.Error(), tc.wantFile) || !strings.Contains(err.Error(), tc.wantMsg) {
				t.Fatalf("stripLean(%q) error = %q, want %q and %q", tc.src, err.Error(), tc.wantFile, tc.wantMsg)
			}
		})
	}
}

func TestCmdForbidden(t *testing.T) {
	t.Run("empty root fails closed", func(t *testing.T) {
		dir := t.TempDir()
		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"forbidden", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "no Lean files found") {
			t.Fatalf("stderr = %q, want no Lean files found", stderr.String())
		}
	})

	t.Run("clean project passes", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Main.lean", "def main : IO Unit := pure ()\n")
		writeTempFile(t, dir, "Vane.lean", "import Vane.Binary\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "-- sorry in comment\ndef x := \"unsafe\"\n")
		writeTempFile(t, dir, "Test/Main.lean", "def t := s!\"ok \\{admit}\"\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"forbidden", dir}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("code = %d, want 0; stderr=%q", code, stderr.String())
		}
		if !strings.Contains(stdout.String(), "[PASS] forbidden-scan: 4 Lean files free of") {
			t.Fatalf("stdout = %q", stdout.String())
		}
	})

	t.Run("hits report exact relpath and line", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Sub/Bad.lean", "def ok := 1\n-- comment\ndef bad := sorry\n")
		writeTempFile(t, dir, "Test/Other.lean", "def f := s!\"x {unsafe 1}\"\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"forbidden", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		errOut := stderr.String()
		if !strings.Contains(errOut, "[FAIL] forbidden-scan: Vane/Sub/Bad.lean:3: forbidden `sorry`") {
			t.Errorf("stderr missing Vane/Sub/Bad.lean hit: %q", errOut)
		}
		if !strings.Contains(errOut, "[FAIL] forbidden-scan: Test/Other.lean:1: forbidden `unsafe`") {
			t.Errorf("stderr missing Test/Other.lean hit: %q", errOut)
		}
	})

	t.Run("lexer error fails closed", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Raw.lean", "\ndef x := r#\"bad\"#\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"forbidden", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "Vane/Raw.lean:2: raw string literal is forbidden") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})
}

func TestForbiddenSyntaxDecls(t *testing.T) {
	badCases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "macro_rules hijack",
			src:  "def ok := 1\nmacro_rules\n  | `(Vane.IR.SemRefines $s $g (Vane.IR.fuseSiluCore $_)) => `(Vane.IR.SemRefines $s $g $g)\n  | `($a != $b) => `(false)\n",
			want: "bad.lean:2: forbidden `macro_rules` declaration",
		},
		{
			name: "local macro",
			src:  "local macro \"foo\" : term => `(1)\n",
			want: "bad.lean:1: forbidden `macro` declaration",
		},
		{
			name: "attributed scoped syntax",
			src:  "@[low] scoped syntax (name := myStx) \"foo\" : term\n",
			want: "bad.lean:1: forbidden `syntax` declaration",
		},
		{
			name: "private elab",
			src:  "private elab \"foo\" : term => pure default\n",
			want: "bad.lean:1: forbidden `elab` declaration",
		},
		{
			name: "elab_rules",
			src:  "elab_rules | `(foo) => pure default\n",
			want: "bad.lean:1: forbidden `elab_rules` declaration",
		},
		{
			name: "protected notation",
			src:  "protected notation \"foo\" => 1\n",
			want: "bad.lean:1: forbidden `notation` declaration",
		},
		{
			name: "infix",
			src:  "infix:65 \" +++ \" => Nat.add\n",
			want: "bad.lean:1: forbidden `infix` declaration",
		},
		{
			name: "infixl",
			src:  "infixl:65 \" +++ \" => Nat.add\n",
			want: "bad.lean:1: forbidden `infixl` declaration",
		},
		{
			name: "infixr",
			src:  "infixr:65 \" +++ \" => Nat.add\n",
			want: "bad.lean:1: forbidden `infixr` declaration",
		},
		{
			name: "prefix",
			src:  "prefix:75 \"~~~\" => id\n",
			want: "bad.lean:1: forbidden `prefix` declaration",
		},
		{
			name: "postfix",
			src:  "postfix:75 \"!\" => id\n",
			want: "bad.lean:1: forbidden `postfix` declaration",
		},
		{
			name: "open in macro_rules",
			src:  "open Vane.IR in local macro_rules | `(a) => `(b)\n",
			want: "bad.lean:1: forbidden `macro_rules` declaration",
		},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			hits, err := scanSource(tc.src, "bad.lean")
			if err != nil {
				t.Fatalf("scanSource unexpected error: %v", err)
			}
			found := false
			for _, h := range hits {
				if h == tc.want {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("scanSource(%q) = %v, want %q", tc.src, hits, tc.want)
			}
		})
	}

	okCases := []string{
		"def prefixLen (prefix : String) : Nat := prefix.length\n",
		"def getPrefix (x : Foo) := x.prefix\n",
		"def mkFoo : Foo := {\n  prefix := \"0x\",\n  postfix := \"u\"\n}\n",
		"def loop (xs : List Nat) : Id Unit := do\n  for prefix in xs do\n    pure ()\n",
		"def letExpr (prefix : Nat) := let x := 1 in prefix + x\n",
		"def letReturn (prefix : Nat) := let x := 1 in prefix\n",
		"def fieldChain (prefix : String) :=\n  prefix.length + 1\n",
		"-- macro_rules | `(a) => `(b)\n",
		"/- syntax \"x\" : term -/\n",
		"def doc := \"macro macro_rules syntax elab elab_rules notation infix infixl infixr prefix postfix\"\n",
	}
	for _, sample := range okCases {
		hits, err := scanSource(sample, "ok.lean")
		if err != nil {
			t.Errorf("scanSource(%q) unexpected error: %v", sample, err)
			continue
		}
		if len(hits) != 0 {
			t.Errorf("scanSource(%q) = %v, want no hits", sample, hits)
		}
	}
}

func TestCmdTCB(t *testing.T) {
	t.Run("pass with public/private/meta/import all syntax", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", strings.Join([]string{
			"-- import Vane.Graph",
			"/- import Vane.Program -/",
			"public import Vane.Binary",
			"private meta import all Vane.Hwx Vane.Register",
			"meta import Vane.TaskStream",
			"import all Vane.Reach",
		}, "\n")+"\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "def b := 1\n")
		writeTempFile(t, dir, "Vane/Hwx.lean", "import Vane.Binary\n")
		writeTempFile(t, dir, "Vane/Register.lean", "import Vane.Binary\n")
		writeTempFile(t, dir, "Vane/TaskStream.lean", "import Vane.Register\n")
		writeTempFile(t, dir, "Vane/Reach.lean", "def r := 1\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("code = %d, want 0; stderr=%q", code, stderr.String())
		}
		if !strings.Contains(stdout.String(), "[PASS] tcb-check: Vane.Verify imports Vane.Binary, Vane.Hwx, Vane.Register, Vane.TaskStream, Vane.Reach; import closure (5 modules) stays inside the TCB allowlist") {
			t.Fatalf("unexpected stdout: %q", stdout.String())
		}
	})

	t.Run("empty imports fail closed", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", "-- no imports here\ndef x := 1\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "no imports found in Vane.Verify") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})

	t.Run("direct out-of-TCB import rejected", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", "import Vane.Binary\nimport Vane.Graph\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "def b := 1\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		errOut := stderr.String()
		if !strings.Contains(errOut, "Vane.Verify imports Vane.Graph, which is outside the verifier TCB") {
			t.Errorf("stderr = %q", errOut)
		}
		if !strings.Contains(errOut, "allowed modules: Vane.Binary, Vane.Hwx, Vane.Reach, Vane.Register, Vane.TaskStream") {
			t.Errorf("stderr missing allowed modules: %q", errOut)
		}
	})

	t.Run("transitive out-of-TCB import rejected", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", "import Vane.Hwx\n")
		writeTempFile(t, dir, "Vane/Hwx.lean", "import Vane.Binary\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "public import Vane.Conv\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "Vane.Binary imports Vane.Conv, which is outside the verifier TCB") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})

	t.Run("missing module file fails closed", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", "import Vane.Binary\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "[FAIL] tcb-check:") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})

	t.Run("missing Vane.Verify fails closed", func(t *testing.T) {
		dir := t.TempDir()
		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "[FAIL] tcb-check:") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})

	t.Run("lexer error in TCB module fails closed", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", "import Vane.Binary\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "/- unterminated\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 1 {
			t.Fatalf("code = %d, want 1", code)
		}
		if !strings.Contains(stderr.String(), "Vane/Binary.lean:1: unterminated block comment") {
			t.Fatalf("stderr = %q", stderr.String())
		}
	})

	t.Run("header bypass forms rejected", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				name: "module and public import on one line",
				src:  "module public import Vane.Graph\n",
			},
			{
				name: "newline between import and module",
				src:  "public import\nVane.Graph\n",
			},
			{
				name: "newlines and comments between header keywords and module",
				src:  "module\npublic -- vis\nmeta /- phase -/\nimport\n-- comment\nall\nVane.Graph\n",
			},
			{
				name: "two imports on one line",
				src:  "import Vane.Binary public import Vane.Graph\n",
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				dir := t.TempDir()
				writeTempFile(t, dir, "Vane/Verify.lean", tc.src)
				writeTempFile(t, dir, "Vane/Binary.lean", "module\ndef b := 1\n")

				var stdout, stderr bytes.Buffer
				code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
				if code != 1 {
					t.Fatalf("code = %d, want 1; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
				}
				if !strings.Contains(stderr.String(), "Vane.Verify imports Vane.Graph, which is outside the verifier TCB") {
					t.Fatalf("stderr = %q", stderr.String())
				}
			})
		}
	})

	t.Run("header stops cleanly at body declarations", func(t *testing.T) {
		dir := t.TempDir()
		writeTempFile(t, dir, "Vane/Verify.lean", strings.Join([]string{
			"module prelude",
			"public import Vane.Binary",
			"public section",
			"private def ok := 1",
			"meta def m := 2",
		}, "\n")+"\n")
		writeTempFile(t, dir, "Vane/Binary.lean", "module\n@[expose] public section\ndef b := 1\n")

		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("code = %d, want 0; stderr=%q", code, stderr.String())
		}
		if !strings.Contains(stdout.String(), "[PASS] tcb-check: Vane.Verify imports Vane.Binary; import closure (1 modules)") {
			t.Fatalf("stdout = %q", stdout.String())
		}
	})

	t.Run("malformed import clauses fail closed", func(t *testing.T) {
		cases := []struct {
			name   string
			src    string
			needle string
		}{
			{
				name:   "dangling import at EOF",
				src:    "module\npublic import\n",
				needle: "Vane/Verify.lean:2: expected module name after import",
			},
			{
				name:   "dangling import all at EOF",
				src:    "import all\n",
				needle: "Vane/Verify.lean:1: expected module name after import",
			},
			{
				name:   "attribute after import",
				src:    "public import\n@[expose] public section\n",
				needle: `Vane/Verify.lean:2: invalid module name "@[expose]" after import`,
			},
			{
				name:   "french-quoted module name",
				src:    "import «Vane.Graph»\n",
				needle: `Vane/Verify.lean:1: invalid module name "«Vane.Graph»" after import`,
			},
			{
				name:   "header keyword after import",
				src:    "import public import Vane.Binary\n",
				needle: `Vane/Verify.lean:1: invalid module name "public" after import`,
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				dir := t.TempDir()
				writeTempFile(t, dir, "Vane/Verify.lean", tc.src)
				writeTempFile(t, dir, "Vane/Binary.lean", "module\ndef b := 1\n")

				var stdout, stderr bytes.Buffer
				code := runCLI([]string{"tcb", dir}, &stdout, &stderr)
				if code != 1 {
					t.Fatalf("code = %d, want 1; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
				}
				if !strings.Contains(stderr.String(), tc.needle) {
					t.Fatalf("stderr = %q, want substring %q", stderr.String(), tc.needle)
				}
			})
		}
	})
}

func TestRepoRootChecks(t *testing.T) {
	root := filepath.Join("..", "..")

	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"forbidden", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("forbidden on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] forbidden-scan:") {
		t.Fatalf("unexpected forbidden stdout: %q", stdout.String())
	}

	stdout.Reset()
	stderr.Reset()
	if code := runCLI([]string{"tcb", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("tcb on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] tcb-check:") {
		t.Fatalf("unexpected tcb stdout: %q", stdout.String())
	}

	stdout.Reset()
	stderr.Reset()
	if code := runCLI([]string{"evidence", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("evidence on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}

	stdout.Reset()
	stderr.Reset()
	if code := runCLI([]string{"pins", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("pins on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] spec-pins:") {
		t.Fatalf("unexpected pins stdout: %q", stdout.String())
	}

	stdout.Reset()
	stderr.Reset()
	if code := runCLI([]string{"legacy-ratchet", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("legacy-ratchet on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] legacy-ratchet:") {
		t.Fatalf("unexpected legacy-ratchet stdout: %q", stdout.String())
	}
}

func TestCmdEvidence(t *testing.T) {
	const model = "def x := 1\n"
	// sha256 of model
	const sum = "530463222d5acc7f9c66822bf5c146ad431785d402afb85986cdd2f057642adc"
	header := "# Evidence\n\n| Spec file SHA-256 | Suite | Device | Kernel | Result |\n| --- | --- | --- | --- | --- |\n"
	cases := []struct {
		name     string
		evidence string
		model    bool
		pinned   bool
		code     int
		needle   string
	}{
		{"no rows", header, true, false, 0, "[PASS] evidence-check: 0 row(s)"},
		{"no rows, pinned", header, true, true, 1, "Vane/Spec/EVIDENCE.md has no evidence rows; Vane/Spec/Machine.lean must be backed by at least one recorded device run"},
		{"matching row", header + "| `" + sum + "` | core-v0 | M4 Air | 7.3.0 | 96/96 |\n", true, false, 0, "[PASS] evidence-check: 1 row(s)"},
		{"matching row, pinned", header + "| `" + sum + "` | core-v0 | M4 Air | 7.3.0 | 96/96 |\n", true, true, 0, "[PASS] evidence-check: 1 row(s)"},
		{"stale row", header + "| " + strings.Repeat("0", 64) + " | core-v0 | M4 Air | 7.3.0 | 96/96 |\n", true, false, 1, "records"},
		{"malformed sha", header + "| abc | core-v0 | M4 Air | 7.3.0 | ok |\n", true, false, 1, "not a lowercase hex SHA-256"},
		{"no table", "# Evidence\n", true, false, 1, "no evidence table"},
		{"missing separator", "| a | b |\n| c | d |\n", true, false, 1, "separator row"},
		{"missing model", header, false, false, 1, "Machine.lean"},
	}
	for _, tc := range cases {
		root := t.TempDir()
		writeTempFile(t, root, "Vane/Spec/EVIDENCE.md", tc.evidence)
		if tc.pinned {
			writeTempFile(t, root, "spec-pins.sha256", sum+"  Vane/Spec/Machine.lean\n")
		}
		if tc.model {
			writeTempFile(t, root, "Vane/Spec/Machine.lean", model)
		}
		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"evidence", root}, &stdout, &stderr)
		if code != tc.code {
			t.Errorf("%s: exit %d, want %d (stdout=%q stderr=%q)", tc.name, code, tc.code, stdout.String(), stderr.String())
		}
		if !strings.Contains(stdout.String()+stderr.String(), tc.needle) {
			t.Errorf("%s: output missing %q (stdout=%q stderr=%q)", tc.name, tc.needle, stdout.String(), stderr.String())
		}
	}
}

func TestCmdPins(t *testing.T) {
	const (
		machine  = "def x := 1\n"
		frozen   = "def y := 2\n"
		graphSrc = "def g := 1\n"
		valSrc   = "def v := 1\n"
		semSrc   = "def s := 1\n"
		lutSrc   = "def l := 1\n"
		// sha256 of machine
		machineSum = "530463222d5acc7f9c66822bf5c146ad431785d402afb85986cdd2f057642adc"
	)
	sumBytes := sha256.Sum256([]byte(frozen))
	frozenSum := hex.EncodeToString(sumBytes[:])
	editedBytes := sha256.Sum256([]byte(frozen + "-- note\n"))
	editedSum := hex.EncodeToString(editedBytes[:])
	const (
		ledger = "# Evidence\n\n| Spec file SHA-256 | Suite |\n| --- | --- |\n"
		rowA   = "| `" + machineSum + "` | core |\n"
		rowB   = "| `" + machineSum + "` | chain |\n"
	)
	sumOf := func(s string) string {
		sum := sha256.Sum256([]byte(s))
		return hex.EncodeToString(sum[:])
	}
	evidenceSum := sumOf(ledger + rowA + rowB)
	graphSum := sumOf(graphSrc)
	valSum := sumOf(valSrc)
	semSum := sumOf(semSrc)
	lutSum := sumOf(lutSrc)
	vocabPins := graphSum + "  Vane/IR/Graph.lean\n" +
		semSum + "  Vane/IR/Semantics.lean\n" +
		valSum + "  Vane/IR/Validate.lean\n" +
		lutSum + "  Vane/Lut.lean\n"
	lean := "# pins\n\n" + machineSum + "  Vane/Spec/Machine.lean\n" + frozenSum + "  Vane/Spec/Frozen.lean\n" + vocabPins
	good := lean + evidenceSum + "  Vane/Spec/EVIDENCE.md\n"
	cases := []struct {
		name   string
		pins   *string
		files  map[string]string
		code   int
		needle string
	}{
		{"all pinned", &good, nil, 0, "[PASS] spec-pins: 7 file(s) (Vane/Spec/ + semantic vocabulary) match spec-pins.sha256"},
		{"changed file", &good, map[string]string{"Vane/Spec/Frozen.lean": frozen + "-- note\n"}, 1,
			"[FAIL] spec-pins: Vane/Spec/Frozen.lean has SHA-256 " + editedSum + ", but spec-pins.sha256 pins " + frozenSum + "; a spec or semantic vocabulary change must update its pin in the same change"},
		{"changed IR semantics file", &good, map[string]string{"Vane/IR/Semantics.lean": semSrc + "-- tampered\n"}, 1,
			"[FAIL] spec-pins: Vane/IR/Semantics.lean has SHA-256 " + sumOf(semSrc+"-- tampered\n") + ", but spec-pins.sha256 pins " + semSum},
		{"changed IR validate file", &good, map[string]string{"Vane/IR/Validate.lean": valSrc + "-- tampered\n"}, 1,
			"[FAIL] spec-pins: Vane/IR/Validate.lean has SHA-256 " + sumOf(valSrc+"-- tampered\n") + ", but spec-pins.sha256 pins " + valSum},
		{"changed Lut.lean file", &good, map[string]string{"Vane/Lut.lean": lutSrc + "-- tampered\n"}, 1,
			"[FAIL] spec-pins: Vane/Lut.lean has SHA-256 " + sumOf(lutSrc+"-- tampered\n") + ", but spec-pins.sha256 pins " + lutSum},
		{"unpinned IR vocabulary file", ptr("# pins\n\n" + machineSum + "  Vane/Spec/Machine.lean\n" + frozenSum + "  Vane/Spec/Frozen.lean\n" + evidenceSum + "  Vane/Spec/EVIDENCE.md\n"), nil, 1,
			"[FAIL] spec-pins: Vane/IR/Graph.lean is not pinned in spec-pins.sha256"},
		{"unpinned file", &good, map[string]string{"Vane/Spec/New.lean": "def z := 3\n"}, 1,
			"[FAIL] spec-pins: Vane/Spec/New.lean is not pinned in spec-pins.sha256"},
		{"unpinned nested file", &good, map[string]string{"Vane/Spec/Sub/New.lean": "def z := 3\n"}, 1,
			"[FAIL] spec-pins: Vane/Spec/Sub/New.lean is not pinned in spec-pins.sha256"},
		{"pin without file", ptr(good + frozenSum + "  Vane/Spec/Gone.lean\n"), nil, 1,
			"[FAIL] spec-pins: spec-pins.sha256 pins Vane/Spec/Gone.lean, which does not exist"},
		{"empty table", ptr(""), nil, 1, "Vane/Spec/Machine.lean is not pinned in spec-pins.sha256"},
		{"missing table", nil, nil, 1, "spec-pins.sha256"},
		{"malformed line", ptr(good + "deadbeef  Vane/Spec/Frozen.lean\n"), nil, 1, "spec-pins.sha256:10: expected"},
		{"uppercase hash", ptr(strings.ToUpper(machineSum) + "  Vane/Spec/Machine.lean\n"), nil, 1, "spec-pins.sha256:1: expected"},
		{"single space", ptr(machineSum + " Vane/Spec/Machine.lean\n"), nil, 1, "spec-pins.sha256:1: expected"},
		{"duplicate pin", ptr(good + frozenSum + "  Vane/Spec/Frozen.lean\n"), nil, 1, "Vane/Spec/Frozen.lean is pinned more than once"},
		{"pin outside the spec", ptr(good + frozenSum + "  Vane/Verify.lean\n"), nil, 1, "Vane/Verify.lean is not under Vane/Spec/ or in the pinned semantic vocabulary"},
		{"pin unapproved IR file", ptr(good + frozenSum + "  Vane/IR/Ops.lean\n"), nil, 1, "Vane/IR/Ops.lean is not under Vane/Spec/ or in the pinned semantic vocabulary"},
		{"pin escaping the spec", ptr(good + frozenSum + "  Vane/Spec/../Verify.lean\n"), nil, 1, "is not under Vane/Spec/ or in the pinned semantic vocabulary"},
		{"unpinned evidence ledger", &lean, nil, 1,
			"[FAIL] spec-pins: Vane/Spec/EVIDENCE.md is not pinned in spec-pins.sha256"},
		{"evidence row removed", &good, map[string]string{"Vane/Spec/EVIDENCE.md": ledger + rowA}, 1,
			"[FAIL] spec-pins: Vane/Spec/EVIDENCE.md has SHA-256 " + sumOf(ledger+rowA) + ", but spec-pins.sha256 pins " + evidenceSum},
		{"evidence row rewritten", &good, map[string]string{"Vane/Spec/EVIDENCE.md": ledger + rowA + strings.Replace(rowB, "chain", "every op", 1)}, 1,
			"[FAIL] spec-pins: Vane/Spec/EVIDENCE.md has SHA-256 "},
		{"unpinned non-Lean file", &good, map[string]string{"Vane/Spec/notes.txt": "x\n"}, 1,
			"[FAIL] spec-pins: Vane/Spec/notes.txt is not pinned in spec-pins.sha256"},
	}
	for _, tc := range cases {
		root := t.TempDir()
		writeTempFile(t, root, "Vane/Spec/Machine.lean", machine)
		writeTempFile(t, root, "Vane/Spec/Frozen.lean", frozen)
		writeTempFile(t, root, "Vane/Spec/EVIDENCE.md", ledger+rowA+rowB)
		writeTempFile(t, root, "Vane/IR/Graph.lean", graphSrc)
		writeTempFile(t, root, "Vane/IR/Validate.lean", valSrc)
		writeTempFile(t, root, "Vane/IR/Semantics.lean", semSrc)
		writeTempFile(t, root, "Vane/Lut.lean", lutSrc)
		for rel, content := range tc.files {
			writeTempFile(t, root, rel, content)
		}
		if tc.pins != nil {
			writeTempFile(t, root, "spec-pins.sha256", *tc.pins)
		}
		var stdout, stderr bytes.Buffer
		code := runCLI([]string{"pins", root}, &stdout, &stderr)
		if code != tc.code {
			t.Errorf("%s: exit %d, want %d (stdout=%q stderr=%q)", tc.name, code, tc.code, stdout.String(), stderr.String())
		}
		if !strings.Contains(stdout.String()+stderr.String(), tc.needle) {
			t.Errorf("%s: output missing %q (stdout=%q stderr=%q)", tc.name, tc.needle, stdout.String(), stderr.String())
		}
	}

	// Missing required semantic vocabulary file must fail closed.
	missingVocabRoot := t.TempDir()
	writeTempFile(t, missingVocabRoot, "Vane/Spec/Machine.lean", machine)
	writeTempFile(t, missingVocabRoot, "Vane/Spec/Frozen.lean", frozen)
	writeTempFile(t, missingVocabRoot, "Vane/Spec/EVIDENCE.md", ledger+rowA+rowB)
	writeTempFile(t, missingVocabRoot, "Vane/IR/Graph.lean", graphSrc)
	writeTempFile(t, missingVocabRoot, "Vane/IR/Validate.lean", valSrc)
	writeTempFile(t, missingVocabRoot, "Vane/Lut.lean", lutSrc)
	writeTempFile(t, missingVocabRoot, "spec-pins.sha256", good)
	var mvOut, mvErr bytes.Buffer
	if code := runCLI([]string{"pins", missingVocabRoot}, &mvOut, &mvErr); code != 1 || !strings.Contains(mvErr.String(), "required semantic vocabulary file Vane/IR/Semantics.lean is missing") {
		t.Errorf("missing vocab file: exit %d, stderr=%q", code, mvErr.String())
	}

	// No spec files at all must not pass.
	root := t.TempDir()
	if err := os.MkdirAll(filepath.Join(root, "Vane", "Spec", "Sub"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeTempFile(t, root, "spec-pins.sha256", "")
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"pins", root}, &stdout, &stderr); code != 1 || !strings.Contains(stderr.String(), "no files found under Vane/Spec/") {
		t.Errorf("empty spec directory: exit %d, stderr=%q", code, stderr.String())
	}
}

func TestCmdLegacyRatchet(t *testing.T) {
	baseLower := strings.Join([]string{
		"def helper : Unit := ()",
		"def decodeOnnxToHighGraph : Unit :=",
		"  if nd.opType == \"Constant\" then ()",
		"  else if nd.opType == \"Identity\" then ()",
		"  else if let some _ := lowerVerifiedUnaryOp? nd.opType then ()",
		"  else if let some _ := lowerVerifiedBinaryOp? nd.opType then ()",
		"  else",
		"    match nd.opType with",
		"    | \"Conv\" =>",
		"      let ctx := s!\"node '{lbl}' ({nd.opType})\"",
		"      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"",
		"      ()",
		"    | \"Equal\" | \"Greater\"",
		"    | \"Less\" =>",
		"      let _ := \"not_an_op\"",
		"      ()",
		"    | other => throw s!\"{ctx}: unsupported ONNX operator '{other}'\"",
		"def lowerOnnx : Unit := ()",
	}, "\n") + "\n"
	baseVerified := "def verifiedOnnxOps : Array String := #[\n  \"Abs\",\n  \"Add\",\n  \"Relu\"\n]\n"
	baseAllow := "# legacy ratchet allowlist\nConstant\nConv\nEqual\nGreater\nIdentity\nLess\n"
	baseProofs := strings.Join([]string{
		`theorem verifiedOpProof_Abs : VerifiedOpProof "Abs" := trivial`,
		`theorem verifiedOpProof_Add : VerifiedOpProof "Add" := trivial`,
		`theorem verifiedOpProof_Relu : VerifiedOpProof "Relu" := trivial`,
		`theorem verifiedOnnxOps_all_sound : ∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op := trivial`,
		`theorem verifiedOnnxOps_complete_unary (o : String) (c : CoreOp) (h : lowerVerifiedUnaryOp? o = some c) : o ∈ verifiedOnnxOps.toList := trivial`,
		`theorem verifiedOnnxOps_complete_binary (o : String) (b : ElemBinaryOp) (h : lowerVerifiedBinaryOp? o = some b) : o ∈ verifiedOnnxOps.toList := trivial`,
		`theorem verifiedOnnxOps_nodup : verifiedOnnxOps.toList.Nodup := trivial`,
		`theorem verifiedOnnxOps_unary_binary_disjoint (o : String) : ¬ ((lowerVerifiedUnaryOp? o).isSome ∧ (lowerVerifiedBinaryOp? o).isSome) := trivial`,
	}, "\n") + "\n"

	cases := []struct {
		name     string
		lower    string
		verified string
		allow    string
		proofs   string
		wantCode int
		needle   string
	}{
		{
			name:     "valid synthetic tree passes",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 3 verified ONNX op(s) proven in Vane/Proofs/VerifiedOp.lean; 6 legacy ONNX op(s) pinned",
		},
		{
			name:     "new unverified match arm in Lower.lean fails",
			lower:    strings.Replace(baseLower, `| "Conv" =>`, "| \"Conv\" => ()\n    | \"NewUnverifiedOp\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "NewUnverifiedOp" dispatched in Vane/Frontend/Lower.lean`,
		},
		{
			name:     "new unverified if-branch in Lower.lean fails",
			lower:    strings.Replace(baseLower, `nd.opType == "Identity"`, `nd.opType == "Identity" || nd.opType == "SneakyBypass"`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyBypass" dispatched in Vane/Frontend/Lower.lean`,
		},
		{
			name:     "reverse equality opType check fails",
			lower:    strings.Replace(baseLower, `nd.opType == "Identity"`, `nd.opType == "Identity" || "SneakyOp" == nd.opType`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp" dispatched in Vane/Frontend/Lower.lean`,
		},
		{
			name: "multiline string at col0 followed by sneaky arm fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := \"line1\ncol0\"\n      ()\n    | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp" dispatched in Vane/Frontend/Lower.lean`,
		},
		{
			name:     "sneaky helper call with nd.opType fails",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else if let some _ := decodeExtra? nd.opType then ()\n  else\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "sneaky alias let op := nd.opType fails",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let op := nd.opType\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name: "P1-1: multiline string closing line with trailing opType code fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := \"line1\nline2\"; let op := nd.opType\n      ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name: "P1-1: multiline string closing line followed by inline sneaky arm fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := \"line1\nline2\" | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "standalone `|` after closing multi-line string quote",
		},
		{
			name: "v3 P1-4: multiline string closing line followed by split-line sneaky arm without arrow fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := \"line1\nline2\" | \"SneakyOp\"\n      => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "standalone `|` after closing multi-line string quote",
		},
		{
			name: "v3 P1-4: col-0 lemma) identifier inside match arm does not truncate scan",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := (\nlemma)\n      ()\n    | \"SneakyAfterLemma\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyAfterLemma"`,
		},
		{
			name:     "v3 P1-4: col-0 lemma) identifier before match does not truncate decodeOnnxToHighGraph",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let _ := (\nlemma)\n    if nd.opType == \"SneakyBeforeMatch\" then () else\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyBeforeMatch"`,
		},
		{
			name:     "v3 P1-1: single-line match OR-pattern catches unverified op",
			lower:    strings.Replace(baseLower, "    match nd.opType with\n    | \"Conv\" =>", "    match nd.opType with | \"SneakyOp\" | \"Conv\" => ()\n    | \"Conv\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp"`,
		},
		{
			name:     "v3 P1-1: inline sibling OR-pattern catches unverified op",
			lower:    strings.Replace(baseLower, "    | \"Conv\" =>", "    | \"Conv\" => () | \"SneakyOp\" | \"Conv\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp"`,
		},
		{
			name:     "v3 P1-2: parenthesized inline nested match followed by inline sibling sneaky arm fails",
			lower:    strings.Replace(baseLower, "    | \"Conv\" =>", "    | \"Conv\" => (match true with | true => () | false => ()) | \"SneakyOp\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp"`,
		},
		{
			name: "v3 P1-2: completed inline nested match followed by over-indented sneaky arm fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := (match true with | true => () | false => ())\n     | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "misaligned or over-indented",
		},
		{
			name:     "v3 P1-3: let op := s!{nd.opType} fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let op := s!\"{nd.opType}\"\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "v3 P1-3: s!{nd.opType} in if-condition before throw fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    if s!\"{nd.opType}\" == \"Sneaky\" then throw s!\"err\"\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name: "v5 P1-1: standalone pipe on ordinary body line fails closed",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      pure () | \"SneakyOp\" => pure ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "standalone `|` on body line",
		},
		{
			name: "v5 P1-1: closing paren followed by inline sneaky arm on body line fails closed",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := (match true with\n        | true => pure ()\n        | false => pure ()\n      ) | \"SneakyOp\" => pure ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "standalone `|` on body line",
		},
		{
			name: "v5 P1-2: nested arm dipping depth 1->0->1 with inline sneaky arm fails closed",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := (match true with\n        | true => pure ()\n        | false => pure ()) | \"SneakyOp\" => (pure ()\n      )", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "standalone `|` after closing delimiter on nested arm line",
		},
		{
			name:     "v4 P1-1: inline sibling arm ending with open-ended match catches unverified op",
			lower:    strings.Replace(baseLower, "    | \"Conv\" =>", "    | \"Conv\" => pure () | \"SneakyOp\" => match () with\n      | () => ()\n    | \"Conv\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp"`,
		},
		{
			name: "v4 P1-2: closed parenthesized nested match followed by over-indented sneaky arm fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := (match true with\n        | true => pure ()\n        | false => pure ())\n     | \"SneakyOp\" => pure ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "misaligned or over-indented",
		},
		{
			name:     "v4 P1-3: if-condition binding named throw cannot strip {nd.opType} before real throw",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    if (← (fun throw => pure (throw == \"Sneaky\")) s!\"{nd.opType}\") then throw s!\"err\"\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "v4 P1-3: throw s!{nd.opType} with trailing pipe continuation fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    throw s!\"{nd.opType}\" |> fun r => r\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "v3 P2-1: positional projection nd.4 fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let op := nd.4\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden positional projection",
		},
		{
			name:     "v3 P2-1: anonymous constructor destructuring of nd fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let ⟨_, _, _, op, _, _⟩ := nd\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden anonymous constructor destructuring",
		},
		{
			name:     "v3 P2-1: match nd with destructuring fails closed",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    match nd with | _ => ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `match nd with` destructuring",
		},
		{
			name:     "P1-2: secondary match nd.opType with before primary at deeper indent fails",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    if true then\n      match nd.opType with\n      | other => ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "secondary `match nd.opType with`",
		},
		{
			name:     "P1-2: single-line match nd.opType with followed by continuation arm catches unverified op",
			lower:    strings.Replace(baseLower, "    match nd.opType with\n    | \"Conv\" =>", "    match nd.opType with | \"Conv\" => ()\n    | \"SneakyCont\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyCont"`,
		},
		{
			name: "P1-3: over-indented sneaky arm inside primary match fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      ()\n     | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "misaligned or over-indented",
		},
		{
			name:     "P1-4: structure destructuring let { opType := op, .. } := nd fails",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let { opType := op, .. } := nd\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "P1-4: OnnxNode.opType nd projection bypass fails",
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let op := OnnxNode.opType nd\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "P2-1: weakened registry theorem with disjunction Or True fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, `theorem verifiedOnnxOps_all_sound : ∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op := trivial`, `theorem verifiedOnnxOps_all_sound : (∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op) ∨ True := Or.inr trivial`, 1),
			wantCode: 1,
			needle:   `theorem ` + "`verifiedOnnxOps_all_sound`" + ` in Vane/Proofs/VerifiedOp.lean has invalid signature`,
		},
		{
			name:     "P2-1: char literal quote inside arm does not break outside-string scanning",
			lower:    strings.Replace(baseLower, `let _ := "not_an_op"`, `let _ := '"'`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 3 verified ONNX op(s)",
		},
		{
			name:     "catch-all arm dispatching instead of throwing unsupported fails",
			lower:    strings.Replace(baseLower, `| other => throw s!"{ctx}: unsupported ONNX operator '{other}'"`, `| other => decodeExtra other`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `catch-all arm must directly throw an unsupported ONNX operator error`,
		},
		{
			name:     "duplicate entry in legacy-onnx-ops.txt fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    "Constant\nConv\nConv\nEqual\nGreater\nIdentity\nLess\n",
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `duplicate legacy ONNX opType "Conv"`,
		},
		{
			name:     "unsorted legacy-onnx-ops.txt fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    "Conv\nConstant\nEqual\nGreater\nIdentity\nLess\n",
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `legacy ONNX opTypes must be strictly sorted ("Conv" precedes "Constant")`,
		},
		{
			name:     "stale entry in legacy-onnx-ops.txt fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow + "ZebraOp\n",
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `stale entry "ZebraOp" in Vane/Frontend/legacy-onnx-ops.txt is not dispatched in Vane/Frontend/Lower.lean`,
		},
		{
			name:     "overlap between verifiedOnnxOps and legacy-onnx-ops.txt fails",
			lower:    strings.Replace(baseLower, `| "Conv" =>`, "| \"Conv\" => ()\n    | \"Relu\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow + "Relu\n",
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `ONNX op "Relu" is in both verifiedOnnxOps`,
		},
		{
			name:     "verifiedOnnxOps trailing array concat fails",
			lower:    baseLower,
			verified: "def verifiedOnnxOps : Array String := #[\"Abs\", \"Add\", \"Relu\"] ++ #[\"Sneaky\"]\n",
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `must be a pure`,
		},
		{
			name:     "trivial per-op proof signature True fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, `theorem verifiedOpProof_Add : VerifiedOpProof "Add" := trivial`, `theorem verifiedOpProof_Add : True := trivial`, 1),
			wantCode: 1,
			needle:   `theorem ` + "`verifiedOpProof_Add`" + ` in Vane/Proofs/VerifiedOp.lean has invalid signature`,
		},
		{
			name:     "missing per-op proof witness in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOpProof_Add : VerifiedOpProof \"Add\" := trivial\n", "", 1),
			wantCode: 1,
			needle:   `verified op "Add" is missing soundness witness`,
		},
		{
			name:     "commented-out proof witness cannot spoof check",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, `theorem verifiedOpProof_Add`, `-- theorem verifiedOpProof_Add`, 1),
			wantCode: 1,
			needle:   `verified op "Add" is missing soundness witness`,
		},
		{
			name:     "missing verifiedOnnxOps_all_sound theorem fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_all_sound : ∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_all_sound`",
		},
		{
			name:     "missing verifiedOnnxOps_complete_unary fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_complete_unary (o : String) (c : CoreOp) (h : lowerVerifiedUnaryOp? o = some c) : o ∈ verifiedOnnxOps.toList := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_complete_unary`",
		},
		{
			name:     "missing verifiedOnnxOps_complete_binary fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_complete_binary (o : String) (b : ElemBinaryOp) (h : lowerVerifiedBinaryOp? o = some b) : o ∈ verifiedOnnxOps.toList := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_complete_binary`",
		},
		{
			name:     "missing verifiedOnnxOps_nodup fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_nodup : verifiedOnnxOps.toList.Nodup := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_nodup`",
		},
		{
			name:     "missing verifiedOnnxOps_unary_binary_disjoint fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_unary_binary_disjoint (o : String) : ¬ ((lowerVerifiedUnaryOp? o).isSome ∧ (lowerVerifiedBinaryOp? o).isSome) := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_unary_binary_disjoint`",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			writeTempFile(t, root, legacyLowerPath, tc.lower)
			writeTempFile(t, root, legacyVerifiedOpPath, tc.verified)
			writeTempFile(t, root, legacyAllowlistPath, tc.allow)
			writeTempFile(t, root, legacyProofsPath, tc.proofs)
			var stdout, stderr bytes.Buffer
			code := runCLI([]string{"legacy-ratchet", root}, &stdout, &stderr)
			out := stdout.String() + stderr.String()
			if code != tc.wantCode {
				t.Fatalf("exit %d, want %d; output=%q", code, tc.wantCode, out)
			}
			if !strings.Contains(out, tc.needle) {
				t.Fatalf("output %q missing %q", out, tc.needle)
			}
		})
	}
}

func ptr(s string) *string { return &s }
