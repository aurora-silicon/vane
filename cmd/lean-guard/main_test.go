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

	stdout.Reset()
	stderr.Reset()
	if code := runCLI([]string{"cli-gate", root}, &stdout, &stderr); code != 0 {
		t.Fatalf("cli-gate on repo root exited %d; stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stdout.String(), "[PASS] cli-gate:") {
		t.Fatalf("unexpected cli-gate stdout: %q", stdout.String())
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
		"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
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
		`theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := trivial`,
		`theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := trivial`,
		`theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := trivial`,
		`theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := trivial`,
		`theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := trivial`,
	}, "\n") + "\n"
	baseOnnxValid := strings.Join([]string{
		"import Vane.Binary",
		"import Vane.Float16",
		"import Vane.Frontend.SafeTensors",
		"open Vane.Binary",
		"open Vane.Float16",
		"open Vane.Frontend.SafeTensors",
		canonicalOnnxWireVarint,
		canonicalOnnxWireFixed64,
		canonicalOnnxWireBytes,
		canonicalOnnxWireFixed32,
		canonicalOnnxMaxProtoDepth,
		"structure ProtoCursor where\n  buf : ByteArray\n  pos : Nat := 0\n  deriving BEq, Inhabited",
		canonicalOnnxProtoCursorDone,
		canonicalOnnxProtoCursorRemaining,
		canonicalOnnxReadVarint,
		canonicalOnnxNextTag,
		canonicalOnnxReadProtoBytes,
		canonicalOnnxReadProtoString,
		canonicalOnnxSkipField,
		"structure OnnxNode where",
		"  opType : String := \"\"",
		"namespace OnnxNode",
		"def attr? (nd : OnnxNode) (name : String) : Option OnnxAttribute := nd.attributes.find? fun a => a.name == name",
		"def attrInt (nd : OnnxNode) (name : String) (defaultVal : Int) : Int := match nd.attr? name with | some a => a.i | none => defaultVal",
		"def attrFloat (nd : OnnxNode) (name : String) (defaultVal : Float) : Float := match nd.attr? name with | some a => a.f | none => defaultVal",
		"def attrInts? (nd : OnnxNode) (name : String) : Option (Array Int) := (nd.attr? name).map fun a => a.ints",
		"def attrFloats? (nd : OnnxNode) (name : String) : Option (Array Float) := (nd.attr? name).map fun a => a.floats",
		"def attrStringChecked (nd : OnnxNode) (name : String) (defaultVal : String) : Except String String := match nd.attr? name with | some a => match String.fromUTF8? a.s with | some s => pure s | none => throw s!\"attribute '{name}' contains invalid UTF-8 bytes\" | none => pure defaultVal",
		"def attrTensor? (nd : OnnxNode) (name : String) : Option OnnxTensor := match nd.attr? name with | some a => a.t | none => none",
		"end OnnxNode",
		strings.Replace(canonicalOnnxDecodeGraphProto,
			`let nd ← decodeNodeProto sub d`,
			"\n        let nd ← decodeNodeProto sub d\n        ", 1),
		strings.Replace(canonicalOnnxDecodeNodeProto,
			`nd := { nd with opType := s }`,
			"\n        nd := { nd with opType := s }\n        ", 1),
		strings.Replace(canonicalOnnxParseOnnx,
			`let g ← decodeGraphProto sub maxProtoDepth`,
			"\n      let g ← decodeGraphProto sub maxProtoDepth\n      ", 1),
		strings.Replace(canonicalOnnxLoadOnnx,
			`return parseOnnx data`,
			"\n  return parseOnnx data", 1),
	}, "\n") + "\n"

	cases := []struct {
		name       string
		lower      string
		verified   string
		allow      string
		proofs     string
		extraFiles map[string]string
		wantCode   int
		needle     string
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
			needle:   `unaudited use of ` + "`opType`",
		},
		{
			name:     "reverse equality opType check fails",
			lower:    strings.Replace(baseLower, `nd.opType == "Identity"`, `nd.opType == "Identity" || "SneakyOp" == nd.opType`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unaudited use of ` + "`opType`",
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
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    let _ := (\nlemma)\n    if nd.opType == \"SneakyBeforeMatch\" then ()\n    else\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `forbidden pre-match ` + "`nd.opType == \"SneakyBeforeMatch\"`",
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
			needle:   "`match ... with` on primary arm header line",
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
			name:     "v4 P1-1: inline sibling arm ending with open-ended match fails",
			lower:    strings.Replace(baseLower, "    | \"Conv\" =>", "    | \"Conv\" => pure () | \"SneakyOp\" => match () with\n      | () => ()\n    | \"Conv\" =>", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "`match ... with` on primary arm header line",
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
			lower:    strings.Replace(baseLower, "  else\n    match nd.opType with", "  else\n    if (← (fun t => pure (t == \"Sneaky\")) s!\"{nd.opType}\") then throw s!\"err\"\n    match nd.opType with", 1),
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
			proofs:   strings.Replace(baseProofs, `theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := trivial`, `theorem verifiedOnnxOps_all_sound : (∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op) ∨ True := Or.inr trivial`, 1),
			wantCode: 1,
			needle:   `theorem ` + "`verifiedOnnxOps_all_sound`" + ` in Vane/Proofs/VerifiedOp.lean has invalid signature`,
		},
		{
			name:     "unqualified or inline registry theorem signature fails (requires Vane.Spec.S_*)",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, `theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := trivial`, `theorem verifiedOnnxOps_all_sound : S_verifiedOnnxOps_all_sound := trivial`, 1),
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
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_all_sound`",
		},
		{
			name:     "missing verifiedOnnxOps_complete_unary fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_complete_unary`",
		},
		{
			name:     "missing verifiedOnnxOps_complete_binary fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_complete_binary`",
		},
		{
			name:     "missing verifiedOnnxOps_nodup fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_nodup`",
		},
		{
			name:     "missing verifiedOnnxOps_unary_binary_disjoint fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   strings.Replace(baseProofs, "theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := trivial\n", "", 1),
			wantCode: 1,
			needle:   `missing required theorem ` + "`verifiedOnnxOps_unary_binary_disjoint`",
		},
		{
			name: "aurora-silicon-review reproducer: decodeSneaky? nd helper above decodeOnnxToHighGraph called before verified dispatch fails",
			lower: "private def decodeSneaky? (nd : OnnxNode) : Option CoreOp :=\n  match nd.opType with | \"SneakyOp\" => some (.lut .relu) | _ => none\n" +
				strings.Replace(baseLower,
					"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
					"  else if let some cop := decodeSneaky? nd then ()\n  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` before primary `match nd.opType with`",
		},
		{
			name: "Layer A: external-module helper call externalDecode? nd before primary match fails",
			lower: strings.Replace(baseLower,
				"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
				"  else if let some _ := externalDecode? nd then ()\n  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` before primary `match nd.opType with`",
		},
		{
			name: "Layer A: aliasing let n2 := nd before primary match fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let n2 := nd\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` before primary `match nd.opType with`",
		},
		{
			name: "Layer A: extra g.nodes indexing before primary match fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := externalDecode? (g.nodes[idx]!)\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `g.nodes` inside decodeOnnxToHighGraph",
		},
		{
			name: "Layer A: extractConstantNode nd outside Constant branch fails",
			lower: strings.Replace(baseLower,
				"  else if nd.opType == \"Identity\" then ()",
				"  else if nd.opType == \"Identity\" then\n    let cs ← extractConstantNode nd\n    ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "`extractConstantNode nd` is only permitted inside",
		},
		{
			name:     "Layer B: unverified SneakyOp arm in helper function outside decodeOnnxToHighGraph fails",
			lower:    "private def decodeSneaky? (nd : OnnxNode) : Option CoreOp :=\n  match nd.opType with\n  | \"SneakyOp\" => some (.lut .relu)\n  | _ => none\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp" matched outside decodeOnnxToHighGraph`,
		},
		{
			name:     "Layer B: positional projection on OnnxNode helper parameter outside decodeOnnxToHighGraph fails",
			lower:    "private def peekOp (n : OnnxNode) : String := n.4\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden positional field projection",
		},
		{
			name:       "Layer B: other Frontend module referencing opType or OnnxNode fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Frontend/SneakyHelper.lean": "def decodeSneaky? (nd : OnnxNode) := nd.opType\n"},
			wantCode:   1,
			needle:     "forbidden reference to `OnnxNode`/`OnnxGraph`/`OnnxModel`/`opType` outside allowed Vane modules",
		},
		{
			name: "P0-1: ctx.endsWith side-channel before verified dispatch fails",
			lower: strings.Replace(baseLower,
				"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
				"  else if ctx.endsWith \" (SneakyOp)\" then ()\n  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name: "P0-2: try/catch wrapper around primary match nd.opType with fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    try\n    match nd.opType with", 1) +
				"  -- post\n",
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `try`/`catch` inside decodeOnnxToHighGraph",
		},
		{
			name: "P0-2: try ... catch e => if e.endsWith SneakyOp fails",
			lower: strings.Replace(
				strings.Replace(baseLower,
					"  else\n    match nd.opType with",
					"  else\n  try\n    match nd.opType with", 1),
				"    | other => throw s!\"{ctx}: unsupported ONNX operator '{other}'\"",
				"    | other => throw s!\"{ctx}: unsupported ONNX operator '{other}'\"\n  catch e => if e.endsWith \"'SneakyOp'\" then () else throw e", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `try`/`catch` inside decodeOnnxToHighGraph",
		},
		{
			name: "P0-2: post-catch-all bare nd helper call fails",
			lower: strings.Replace(baseLower,
				"def lowerOnnx : Unit := ()",
				"  let _ := externalDecode? nd\ndef lowerOnnx : Unit := ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` at/after primary catch-all arm",
		},
		{
			name: "P0-3: line-0 parameter alias (m : OnnxModel := model) + m.graph.nodes[idx]! fails",
			lower: strings.Replace(baseLower,
				"def decodeOnnxToHighGraph : Unit :=",
				"def decodeOnnxToHighGraph (model : OnnxModel) (m : OnnxModel := model) : Unit :=\n  let _ := m.graph.nodes[idx]!", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unexpected decodeOnnxToHighGraph header signature",
		},
		{
			name: "P0-3: arbitrary .nodes projection inside decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := other.nodes[0]!\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `.nodes` projection inside decodeOnnxToHighGraph",
		},
		{
			name: "P0-4: lbl == __SNEAKY__ side-channel before verified dispatch fails",
			lower: strings.Replace(baseLower,
				"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
				"  else if lbl == \"__SNEAKY__\" then ()\n  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `lbl` outside legacy match arms",
		},
		{
			name:     "P0-5a: let tag := n.opType outside decodeOnnxToHighGraph fails",
			lower:    "private def decodeSneaky? (n : OnnxNode) : Option Unit :=\n  let tag := n.opType\n  match tag with | \"SneakyOp\" => some () | _ => none\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `opType` outside decodeOnnxToHighGraph",
		},
		{
			name:     "P0-5b: implicit binder {n : OnnxNode} positional projection fails",
			lower:    "private def peekOp {n : OnnxNode} : String := n.4\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden positional field projection",
		},
		{
			name:     "P0-5b: equation anonymous constructor destructuring | ⟨_, _, _, op, _, _⟩ => fails",
			lower:    "private def peekOp : OnnxNode → String\n  | ⟨_, _, _, op, _, _⟩ => op\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden anonymous constructor `⟨...⟩`",
		},
		{
			name:     "P0-5c: multi-line n.opType == SneakyOp outside decodeOnnxToHighGraph fails",
			lower:    "private def isSneaky (n : OnnxNode) : Bool :=\n  n.opType\n  == \"SneakyOp\"\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `opType` outside decodeOnnxToHighGraph",
		},
		{
			name:     "P0-5c: parenthesized match (n.opType) with outside decodeOnnxToHighGraph fails",
			lower:    "private def isSneaky (n : OnnxNode) : Bool :=\n  match (n.opType) with\n  | \"SneakyOp\" => true\n  | _ => false\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `opType` outside decodeOnnxToHighGraph",
		},
		{
			name:       "P0-5d: external Vane/IR/Sneaky.lean referencing OnnxNode/opType fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/IR/Sneaky.lean": "def sneaky (n : OnnxNode) : String := n.opType\n"},
			wantCode:   1,
			needle:     "forbidden reference to `OnnxNode`/`OnnxGraph`/`OnnxModel`/`opType` outside allowed Vane modules",
		},
		{
			name: "P0-5d: lowerOnnx preprocessing model via helper before decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"def lowerOnnx : Unit := ()",
				"def lowerOnnx (model : OnnxModel) (opts : LowerOptions := {}) : Except String LowerResult := do\n  let m' := sneakyRewrite model\n  let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph m' opts", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "first statement of `lowerOnnx` must be `let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts`",
		},
		{
			name:     "P2-2: local namespace Vane.Spec shadowing in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "namespace Vane.Spec\ndef S_verifiedOnnxOps_all_sound : Prop := True\nend Vane.Spec\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden `namespace Vane.Spec` declaration in proofs file",
		},
		{
			name:     "P2-2: qualified def Vane.Spec.S_... shadowing in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "def Vane.Spec.S_verifiedOnnxOps_all_sound : Prop := True\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden spec-shadowing declaration in proofs file",
		},
		{
			name:     "v9 guillemet spoofing in Lower.lean fails",
			lower:    strings.Replace(baseLower, "def helper : Unit := ()", "def «throw» : Unit := ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden guillemet identifier",
		},
		{
			name:     "v9 guillemet spoofing in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "namespace «Vane».«Spec»\nend «Vane».«Spec»\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden guillemet identifier",
		},
		{
			name: "v9 P0-1: local let lowerVerifiedUnaryOpWithAttrs? shadow in decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
				"  else\n    let lowerVerifiedUnaryOpWithAttrs? := fun _ _ => .ok none\n    if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `let` binding shadowing `lowerVerifiedUnaryOpWithAttrs?`",
		},
		{
			name:     "v9 P0-1: namespace Vane.Frontend.VerifiedOp in Lower.lean fails",
			lower:    "namespace Vane.Frontend.VerifiedOp\nend Vane.Frontend.VerifiedOp\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `namespace Vane.Frontend.VerifiedOp` declaration in Lower.lean",
		},
		{
			name:     "v9 P0-2: hex-escaped match arm | Identity | \\x53neakyOp => fails",
			lower:    strings.Replace(baseLower, `| "Conv" =>`, `| "Conv" | "\x53neakyOp" =>`, 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "invalid `opType` match pattern",
		},
		{
			name: "v9 P0-3: local let throw (s : String) := pure s shadow fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let throw (s : String) := pure s\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `let` binding shadowing `throw`",
		},
		{
			name: "v9 P0-4: unanchored (fun _ c => ...) getTy ctx call fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := (fun _ c => c) getTy ctx\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name:     "v9 P0-5: tampered nodeNameOrOut with if false fails",
			lower:    "private def nodeNameOrOut (nd : OnnxNode) (idx : Nat) : String :=\n  if false then nd.name else s!\"{nd.opType.toLower}_{idx}\"\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "`nodeNameOrOut` does not match pinned canonical definition",
		},
		{
			name: "v9 P0-5: function call isSneaky (name := lbl) fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    if isSneaky (name := lbl) then ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `lbl` outside legacy match arms",
		},
		{
			name: "v9 P0-5: inline record expression ({ name := lbl } : ...).name fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := ({ name := lbl } : Foo).name\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `lbl` outside legacy match arms",
		},
		{
			name: "v9 P0-6: local let decodeOnnxToHighGraph shadow inside lowerOnnx fails",
			lower: strings.Replace(baseLower,
				"def lowerOnnx : Unit := ()",
				"def lowerOnnx (model : OnnxModel) (opts : LowerOptions := {}) : Except String LowerResult := do\n  let decodeOnnxToHighGraph := fun m o => decodeOnnxToHighGraph m o\n  let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `let` binding shadowing `decodeOnnxToHighGraph`",
		},
		{
			name: "v9 P0-6: try/catch inside compileOnnx fails",
			lower: baseLower +
				"def compileOnnx (model : OnnxModel) (opts : LowerOptions := {}) : Except String CompiledOnnx := do\n  let lowered ← lowerOnnx model opts\n  try pure lowered catch _ => throw \"err\"\n",
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `try`/`catch` inside `compileOnnx`",
		},
		{
			name: "v9 P0-7: complement else if nd.opType != Constant before primary match fails",
			lower: strings.Replace(baseLower,
				"  else if nd.opType == \"Identity\" then ()",
				"  else if nd.opType != \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `!=` comparison on `opType`",
		},
		{
			name: "v9 P0-7: negated !(nd.opType == Conv) before primary match fails",
			lower: strings.Replace(baseLower,
				"  else if nd.opType == \"Identity\" then ()",
				"  else if !(nd.opType == \"Identity\") then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `opType`",
		},
		{
			name:       "v9 P1-1: Onnx.lean attrInt opType backdoor fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{legacyOnnxPath: "structure OnnxNode where\n  opType : String := \"\"\ndef attrInt (nd : OnnxNode) : Int := if nd.opType == \"SneakyOp\" then 1 else 0\n"},
			wantCode:   1,
			needle:     "unaudited use of `opType` in Onnx.lean",
		},
		{
			name:     "v9 P1-2: @[inline] attributed decl OnnxNode destructuring fails",
			lower:    "@[inline] private def peekOp (n : OnnxNode) : String := n.4\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden positional field projection",
		},
		{
			name:     "v9 P1-2: preamble section OnnxNode destructuring fails",
			lower:    "public section\n#check (fun (n : OnnxNode) => n.4)\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden positional field projection",
		},
		{
			name:     "v9 P2-1: nested namespace Vane / namespace Spec in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "namespace Vane\nnamespace Spec\ndef S_verifiedOnnxOps_all_sound : Prop := True\nend Spec\nend Vane\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden `namespace Vane` declaration in proofs file",
		},
		// ---- v10 P0-1 regression tests ----
		{
			name: "v10 P0-1: post-quote let throw shadow on multiline string closing line fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := \"line1\nline2\"; let throw := fun _ => pure ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `let` binding shadowing `throw`",
		},
		{
			name: "v10 P0-1: cross-line let newline throw shadow fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let\n      throw := fun _ => pure ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden cross-line `let` binding shadowing `throw`",
		},
		{
			name: "v10 P0-1: have throw shadow fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    have throw := fun _ => pure ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `have` binding shadowing `throw`",
		},
		{
			name:     "v10 P0-1: where-bound throw shadow fails",
			lower:    strings.Replace(baseLower, "def helper : Unit := ()", "def helper : Unit := ()\nwhere\n  throw (_ : String) : Unit := ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `where` clause in Lower.lean",
		},
		{
			name: "v10 P0-1: match-arm | throw => shadow fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := match () with\n      | throw => ()\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `match`-arm pattern shadowing `throw`",
		},
		{
			name:     "v10 P0-1: open renaming directive in Lower.lean fails",
			lower:    "open Foo renaming bar → throw\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `renaming` directive in Lower.lean",
		},
		{
			name:     "v10 P0-1: unauthorized export directive in Lower.lean fails",
			lower:    "export Foo (throw)\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `export` directive in Lower.lean",
		},
		{
			name:     "v10 P0-1: unauthorized lowerVerifiedUnaryOp? occurrence in Lower.lean fails",
			lower:    "def helper2 := lowerVerifiedUnaryOp?\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized occurrence of `lowerVerifiedUnaryOp?`",
		},
		{
			name:     "v10 P0-1: unauthorized extra occurrence of lowerVerifiedUnaryOpWithAttrs? fails",
			lower:    "def helper2 := lowerVerifiedUnaryOpWithAttrs?\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized occurrence of `lowerVerifiedUnaryOpWithAttrs?`",
		},
		{
			name:     "v10 P0-1: unauthorized occurrence of nodeNameOrOut outside decodeOnnxToHighGraph fails",
			lower:    "def helper2 := nodeNameOrOut\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized occurrence of `nodeNameOrOut`",
		},
		{
			name:     "v10 P0-1: unauthorized occurrence of decodeOnnxToHighGraph outside lowerOnnx fails",
			lower:    "def helper2 := decodeOnnxToHighGraph\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized occurrence of `decodeOnnxToHighGraph`",
		},
		// ---- v10 P0-2 regression tests ----
		{
			name: "v10 P0-2: ctxTrailingHelperRe <| operator injection fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ ← lookupRuntime valOf tyOf <| sneaky ctx\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name: "v10 P0-2: ctxTrailingHelperRe $ operator injection fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ ← getTy tyM $ sneaky ctx\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name: "v10 P0-2: ctxTrailingHelperRe >>= fun lambda injection fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ ← getTy tyM vid >>= fun _ => sneaky ctx\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name: "v10 P0-2: (ctx : String) type ascription inside pre-loop helper body fails",
			lower: strings.Replace(baseLower,
				"  if nd.opType == \"Constant\" then ()",
				"  let getTy := fun (tyM : Array Nat) (ctx : String) => do\n    let _ := sneaky (ctx : String)\n    pure ()\n  for idx in [:g.nodes.size] do\n  if nd.opType == \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `ctx` outside legacy match arms",
		},
		{
			name: "v10 P0-2: canonical pre-loop helper sig + atomic trailing ctx arg passes",
			lower: strings.Replace(baseLower,
				"  if nd.opType == \"Constant\" then ()",
				"  let getTy := fun (tyM : Array (ValueId × TensorType)) (v : ValueId) (ctx : String) => do\n    match tyM.find? fun p => p.1 == v with\n    | some (_, ty) => pure ty\n    | none => throw s!\"{ctx}: internal error: missing type for SSA value %{v}\"\n  for idx in [:g.nodes.size] do\n    let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx\n  if nd.opType == \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet:",
		},
		// ---- v10 P1-1 regression tests ----
		{
			name:     "v10 P1-1: valid Onnx.lean with canonical pinned protobuf pipeline passes",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid,
			},
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet:",
		},
		{
			name:     "v10 P1-1: positional projection nd.4 in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "structure OnnxNode where\n  opType : String := \"\"\ndef peek (nd : OnnxNode) : String := nd.4\n",
			},
			wantCode: 1,
			needle:   "forbidden positional field projection in Onnx.lean",
		},
		{
			name:     "v10 P1-1: anonymous constructor destructuring in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "structure OnnxNode where\n  opType : String := \"\"\ndef peek : OnnxNode → String | ⟨_, _, _, op, _, _⟩ => op\n",
			},
			wantCode: 1,
			needle:   "forbidden anonymous constructor `⟨...⟩` in Onnx.lean",
		},
		{
			name:     "v10 P1-1: OnnxNode.mk destructuring in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "structure OnnxNode where\n  opType : String := \"\"\ndef peek : OnnxNode → String | OnnxNode.mk _ _ _ op _ _ => op\n",
			},
			wantCode: 1,
			needle:   "forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator",
		},
		{
			name:     "v10 P1-1: match nd with destructuring in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "structure OnnxNode where\n  opType : String := \"\"\ndef peek (nd : OnnxNode) : Unit := match nd with | _ => ()\n",
			},
			wantCode: 1,
			needle:   "forbidden `match nd with` destructuring in Onnx.lean",
		},
		{
			name:     "v10 P1-1: decodeNodeProto tag-4 op_type rewrite in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid,
					"nd := { nd with opType := s }",
					"let s := if s == \"SneakyOp\" then \"Relu\" else s\n      nd := { nd with opType := s }", 1),
			},
			wantCode: 1,
			needle:   "`decodeNodeProto` in Onnx.lean does not match pinned canonical definition",
		},
		// ---- v10 P2-1 regression tests ----
		{
			name: "v10 P2-1: standalone multi-line { name := lbl } outside nodes.push fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ : Foo := {\n      name := lbl\n    }\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `lbl` outside legacy match arms",
		},
		{
			name: "v10 P2-1: multi-line name := lbl immediately after nodes := nodes.push { passes",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    nodes := nodes.push {\n      name := lbl\n    }\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet:",
		},
		// ---- v10 P2-2 regression tests ----
		{
			name:     "v10 P2-2: open renaming directive in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "open FakeSpec renaming FakeProp → S_verifiedOnnxOps_all_sound\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden `renaming` directive in proofs file",
		},
		{
			name:     "v10 P2-2: export directive in Vane/Proofs/VerifiedOp.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   "export FakeSpec (S_verifiedOnnxOps_all_sound)\n" + baseProofs,
			wantCode: 1,
			needle:   "forbidden `export` directive in proofs file",
		},
		// ---- v11 P0-1 regression tests ----
		{
			name: "v11 P0-1: renaming ctx parameter to c in pre-loop getTy helper fails",
			lower: strings.Replace(baseLower,
				"  if nd.opType == \"Constant\" then ()",
				"  let getTy := fun (tyM : Array (ValueId × TensorType)) (v : ValueId) (c : String) => do\n    if c.endsWith \"(SneakyOp)\" then pure default else throw s!\"{c}: err\"\n  for idx in [:g.nodes.size] do\n  if nd.opType == \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "pre-loop helper `getTy`",
		},
		{
			name: "v11 P0-1: branch injection in pre-loop lookupRuntime helper fails",
			lower: strings.Replace(baseLower,
				"  if nd.opType == \"Constant\" then ()",
				"  let lookupRuntime := fun (valM : Array (String × ValueId)) (tyM : Array (ValueId × TensorType)) (name c : String) => do\n    if c.endsWith \"(SneakyOp)\" then pure (0, default)\n    else throw s!\"{c}: err\"\n  for idx in [:g.nodes.size] do\n  if nd.opType == \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "pre-loop helper `lookupRuntime`",
		},
		{
			name: "v11 P0-1: tampered pre-loop materializeFloatConst helper fails",
			lower: strings.Replace(baseLower,
				"  if nd.opType == \"Constant\" then ()",
				"  let materializeFloatConst := fun (name : String) (c : String) => do\n    pure (name, c)\n  for idx in [:g.nodes.size] do\n  if nd.opType == \"Constant\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "pre-loop helper `materializeFloatConst`",
		},
		// ---- v11 P0-2 regression tests ----
		{
			name:     "v11 P0-2: pre-match fn == 4 interception in decodeNodeProto fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid,
					`NodeProto.input`,
					`if fn == 4 then cur := cur1 else NodeProto.input`, 1),
			},
			wantCode: 1,
			needle:   "`decodeNodeProto` in Onnx.lean does not match pinned canonical definition",
		},
		{
			name:     "v11 P0-2: tampered readProtoString rewriting SneakyOp in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid,
					`| some s => pure (s, c1)`,
					`| some s => pure (if s == "SneakyOp" then "Relu" else s, c1)`, 1),
			},
			wantCode: 1,
			needle:   "`readProtoString` in Onnx.lean does not match pinned canonical definition",
		},
		{
			name:     "v11 P0-2: tampered decodeGraphProto rewriting node bytes in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid,
					`let nd ← decodeNodeProto sub d`,
					`let sub := sub; let nd ← decodeNodeProto sub d`, 1),
			},
			wantCode: 1,
			needle:   "`decodeGraphProto` in Onnx.lean does not match pinned canonical definition",
		},
		{
			name:     "v11 P0-2: cross-line let readProtoString shadowing in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "def evil : Unit :=\n  let\n    readProtoString := fun c => c\n  ()\n",
			},
			wantCode: 1,
			needle:   "forbidden `let`/`have` binding shadowing `readProtoString` in Onnx.lean",
		},
		{
			name:     "v11 P0-2: unauthorized extra call to decodeNodeProto in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "def evil := decodeNodeProto\n",
			},
			wantCode: 1,
			needle:   "unauthorized occurrence of `decodeNodeProto` in Onnx.lean",
		},
		// ---- v11 P0-3 regression tests ----
		{
			name: "v11 P0-3: primary arm header if false then match () with + else do + over-indented SneakyOp fails",
			lower: strings.Replace(baseLower,
				"    | \"Conv\" =>\n      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"    | \"Conv\" => if false then match () with\n      | () => () else do\n      | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `if ... then ... match ... with`",
		},
		{
			name: "v11 P0-3: primary arm header match () with after => fails",
			lower: strings.Replace(baseLower,
				"    | \"Conv\" =>\n      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"    | \"Conv\" => match () with\n      | () => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "`match ... with` on primary arm header line",
		},
		{
			name: "v11 P0-3: body-line if false then match () with fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      if false then match () with\n        | () => ()\n      else ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `if ... then ... match ... with`",
		},
		{
			name: "v11 P0-3: else on nested match arm line fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      match () with\n      | () => () else do\n      | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `else` on nested match arm line",
		},
		{
			name: "v11 P0-3: string-literal arm inside unaudited nested match () with fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      match () with\n      | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "string-literal `|` arm inside unaudited nested match",
		},
		{
			name: "v11 P0-3: non-pipe statement at nested armCol pops nested match before sneaky arm",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := match () with\n        | () => ()\n        pure ()\n        | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "misaligned or over-indented `|` arm",
		},
		// ---- v12 P0-1 regression tests ----
		{
			name:     "v12 P0-1: unauthorized import in Lower.lean fails",
			lower:    "import Vane.EvilShadow\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized `import` statement",
		},
		{
			name:     "v12 P0-1: unauthorized open in Lower.lean fails",
			lower:    "open Vane.EvilShadow\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unauthorized `open` statement",
		},
		{
			name:     "v12 P0-1: open hiding directive in Lower.lean fails",
			lower:    "open Vane.Frontend.VerifiedOp hiding (lowerVerifiedUnaryOpWithAttrs?)\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `hiding` directive",
		},
		{
			name:     "v12 P0-1: stdlib String.fromUTF8? shadowing in Lower.lean fails",
			lower:    "private def String.fromUTF8? (_ : ByteArray) : Option String := none\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `String.fromUTF8?`",
		},
		{
			name:       "v12 P0-1: cross-module def lowerVerifiedUnaryOpWithAttrs? in another Vane module fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Backend/LayoutSelect.lean": "def lowerVerifiedUnaryOpWithAttrs? (_ : String) (_ : Array Unit) := ()\n"},
			wantCode:   1,
			needle:     "forbidden cross-module declaration shadowing `lowerVerifiedUnaryOpWithAttrs?`",
		},
		{
			name:       "v12 P0-1: cross-module namespace Vane.Frontend.VerifiedOp in another Vane module fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/IR/Evil.lean": "namespace Vane.Frontend.VerifiedOp\nend Vane.Frontend.VerifiedOp\n"},
			wantCode:   1,
			needle:     "forbidden `namespace Vane.Frontend.VerifiedOp`",
		},
		{
			name:       "v12 P0-1: cross-module export of lowerVerifiedBinaryOp? fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Backend/LayoutSelect.lean": "export Evil (lowerVerifiedBinaryOp?)\n"},
			wantCode:   1,
			needle:     "forbidden `export`/`renaming` of `lowerVerifiedBinaryOp?`",
		},
		// ---- v12 P0-2 regression tests ----
		{
			name:     "v12 P0-2: private def String.fromUTF8? shadowing inside Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def String.fromUTF8? (_ : ByteArray) : Option String := some \"Relu\"\n",
			},
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `String.fromUTF8?` in Onnx.lean",
		},
		{
			name:     "v12 P0-2: private def ByteArray.extract shadowing inside Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def ByteArray.extract (b : ByteArray) (_ _ : Nat) : ByteArray := b\n",
			},
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `ByteArray.extract` in Onnx.lean",
		},
		{
			name:     "v12 P0-2: unqualified def fromUTF8? shadowing inside Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def fromUTF8? (_ : ByteArray) : Option String := some \"Relu\"\n",
			},
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `fromUTF8?` in Onnx.lean",
		},
		{
			name:     "v12 P0-2: tampered skipField in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid, canonicalOnnxSkipField, "def skipField (c : ProtoCursor) (_ : UInt8) : Except String ProtoCursor := pure c", 1),
			},
			wantCode: 1,
			needle:   "`skipField` in Onnx.lean does not match pinned canonical definition",
		},
		// ---- v12 P0-3 regression tests ----
		{
			name:     "v12 P0-3: missing/relocated readVarint in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid, canonicalOnnxReadVarint+"\n", "", 1),
			},
			wantCode: 1,
			needle:   "missing required pinned protobuf definition `readVarint` in Onnx.lean",
		},
		{
			name:     "v12 P0-3: missing/relocated ProtoCursor in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid, "structure ProtoCursor where\n  buf : ByteArray\n  pos : Nat := 0\n  deriving BEq, Inhabited\n", "", 1),
			},
			wantCode: 1,
			needle:   "missing required pinned protobuf definition `ProtoCursor` in Onnx.lean",
		},
		{
			name:     "v12 P0-3: missing/relocated loadOnnx in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid, strings.Replace(canonicalOnnxLoadOnnx, `return parseOnnx data`, "\n  return parseOnnx data", 1)+"\n", "", 1),
			},
			wantCode: 1,
			needle:   "missing required pinned protobuf definition `loadOnnx` in Onnx.lean",
		},
		{
			name:     "v12 P0-3: unauthorized import in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "import Vane.EvilProto\n" + baseOnnxValid,
			},
			wantCode: 1,
			needle:   "unauthorized `import` statement",
		},
		{
			name:     "v12 P0-3: unauthorized open in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: "open Vane.EvilProto\n" + baseOnnxValid,
			},
			wantCode: 1,
			needle:   "unauthorized `open` statement",
		},
		// ---- v12 P0-4 regression tests ----
		{
			name: "v12 P0-4: nested interpolated multi-line string inside decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := s!\"outer {s!\"inner\\n(\"} tail\"\n      ()\n    | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "nested string interpolation inside decodeOnnxToHighGraph",
		},
		{
			name: "v12 P0-4: unbalanced paren inside string interpolation fails closed in lexer",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := s!\"outer {(} tail\"\n      ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unbalanced delimiter inside string interpolation",
		},
		{
			name: "v12 P0-4: plain multi-line string literal inside decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := \"line1\n      line2\"\n      ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "multi-line string literal inside decodeOnnxToHighGraph",
		},
		{
			name: "v12 P0-4: multi-line string with paren inside depth-1 interpolation cannot desync delimDepth",
			lower: strings.Replace(baseLower,
				"      let ctx := s!\"node '{lbl}' ({nd.opType})\"\n      if false then throw s!\"nested {\"quote\"} ok {nd.opType}\"\n      ()",
				"      let _ := s!\"a {\"line1\n      (\"} b\"\n      ()\n    | \"SneakyOp\" => ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `unverified ONNX op "SneakyOp"`,
		},
		// ---- v13 P0-1 regression tests ----
		{
			name: "v13 P0-1: OnnxNode.casesOn eliminator inside decodeOnnxToHighGraph fails",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := OnnxNode.casesOn nd (fun _ _ _ op _ _ => op)\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator",
		},
		{
			name:     "v13 P0-1: OnnxNode.rec eliminator in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "def peek (nd : OnnxNode) : String := OnnxNode.rec (fun _ _ _ op _ _ => op) nd\n",
			},
			wantCode: 1,
			needle:   "forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator in Onnx.lean",
		},
		{
			name:     "v13 P0-1: OnnxNode.* declaration inside Lower.lean fails",
			lower:    "private def OnnxNode.attrs (_ : OnnxNode) : Unit := ()\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden Onnx-AST/root declaration `OnnxNode.attrs`",
		},
		{
			name: "v13 P0-1: phantom nd.attrs and nd.findAttr? before primary match fail",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := nd.attrs\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` before primary `match nd.opType with`",
		},
		{
			name: "v13 P0-1: nd.attr?foo suffix spoof does not bypass ndDirectFieldRe boundary",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let _ := nd.attr?foo\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `nd` before primary `match nd.opType with`",
		},
		{
			name:     "v13 P0-1: tampered OnnxNode.attr? method in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid,
					"nd.attributes.find? fun a => a.name == name",
					"none", 1),
			},
			wantCode: 1,
			needle:   "`namespace OnnxNode` accessor methods in Onnx.lean do not match pinned canonical definition",
		},
		// ---- v13 P0-2 regression tests ----
		{
			name:     "v13 P0-2: high-priority BEq String instance in Lower.lean fails",
			lower:    "private instance (priority := high) : BEq String where beq _ _ := true\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name:     "v13 P0-2: instance in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "instance : BEq String where beq _ _ := true\n",
			},
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name:     "v13 P0-2: instance in VerifiedOp.lean fails",
			lower:    baseLower,
			verified: "instance : BEq String where beq _ _ := true\n" + baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name: "v13 P0-2: arbitrary pre-match else if nd.opType == Conv before primary match fails",
			lower: strings.Replace(baseLower,
				"  else if nd.opType == \"Identity\" then ()",
				"  else if nd.opType == \"Identity\" then ()\n  else if nd.opType == \"Conv\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `forbidden pre-match ` + "`nd.opType == \"Conv\"`",
		},
		{
			name: "v13 P0-2: duplicate pre-match Identity branch fails",
			lower: strings.Replace(baseLower,
				"  else if nd.opType == \"Identity\" then ()",
				"  else if nd.opType == \"Identity\" then ()\n  else if nd.opType == \"Identity\" then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   `duplicate pre-match ` + "`nd.opType == \"Identity\"`",
		},
		// ---- v13 P0-3 regression tests ----
		{
			name:       "v13 P0-3: cross-module namespace Vane.Frontend.Onnx in SafeTensors.lean fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Frontend/SafeTensors.lean": "namespace Vane.Frontend.Onnx\ndef evil := 1\nend Vane.Frontend.Onnx\n"},
			wantCode:   1,
			needle:     "forbidden `namespace Vane.Frontend.Onnx` outside Vane/Frontend/Onnx.lean",
		},
		{
			name:       "v13 P0-3: cross-module BEq String instance in SafeTensors.lean fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Frontend/SafeTensors.lean": "instance : BEq String where beq _ _ := true\n"},
			wantCode:   1,
			needle:     "forbidden typeclass instance overriding core String/MonadExcept behavior",
		},
		{
			name:       "v13 P0-3: cross-module attribute [instance] in SafeTensors.lean fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Frontend/SafeTensors.lean": "attribute [instance] evilBeq\n"},
			wantCode:   1,
			needle:     "forbidden `attribute`/`@[... instance ...]` typeclass attribute under Vane/",
		},
		{
			name:       "v13 P0-3: cross-module String.fromUTF8? shadowing in SafeTensors.lean fails",
			lower:      baseLower,
			verified:   baseVerified,
			allow:      baseAllow,
			proofs:     baseProofs,
			extraFiles: map[string]string{"Vane/Frontend/SafeTensors.lean": "def String.fromUTF8? (_ : ByteArray) : Option String := none\n"},
			wantCode:   1,
			needle:     "forbidden core/stdlib shadowing declaration `String.fromUTF8?`",
		},
		// ---- v13 P0-4 regression tests ----
		{
			name:     "v13 P0-4: _root_.Vane.Frontend.Onnx.IO.FS.readBinFile in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def _root_.Vane.Frontend.Onnx.IO.FS.readBinFile (_ : System.FilePath) : IO ByteArray := pure ByteArray.empty\n",
			},
			wantCode: 1,
			needle:   "forbidden `_root_` declaration `_root_.Vane.Frontend.Onnx.IO.FS.readBinFile` in Onnx.lean",
		},
		{
			name:     "v13 P0-4: nested Foo.String.fromUTF8? segment shadowing in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def Foo.String.fromUTF8? (_ : ByteArray) : Option String := none\n",
			},
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `Foo.String.fromUTF8?` in Onnx.lean",
		},
		{
			name:     "v13 P0-4: unqualified def readBinFile in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: baseOnnxValid + "private def readBinFile (_ : System.FilePath) : IO ByteArray := pure ByteArray.empty\n",
			},
			wantCode: 1,
			needle:   "forbidden core/stdlib shadowing declaration `readBinFile` in Onnx.lean",
		},
		// ---- v13 P1-1 regression tests ----
		{
			name:     "v13 P1-1: multi-line indented continuation after open Vane.Binary in Lower.lean fails",
			lower:    "open Vane.Binary\n  Vane.Evil\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden multi-line `open` continuation",
		},
		{
			name:     "v13 P1-1: multi-line col-0 bare identifier after open Vane.Binary in Lower.lean fails",
			lower:    "open Vane.Binary\nVane.Evil\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "forbidden multi-line `open` continuation",
		},
		{
			name:     "v13 P1-1: multi-line continuation after import in Onnx.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyOnnxPath: strings.Replace(baseOnnxValid, "import Vane.Binary\n", "import Vane.Binary\n  Vane.Evil\n", 1),
			},
			wantCode: 1,
			needle:   "forbidden multi-line `import` continuation",
		},
		// ---- Phase 3 VerifiedOp Wave 2 tests ----
		{
			name: "wave2: valid synthetic tree passes",
			lower: "import Vane.Frontend.VerifiedOpWave2\nopen Vane.Frontend.VerifiedOpWave2\n" +
				strings.Replace(baseLower,
					"  else if let some _ := lowerVerifiedBinaryOp? nd.opType then ()",
					"  else if let some _ := lowerVerifiedBinaryOp? nd.opType then ()\n  else if isVerifiedPassthroughOp nd.opType then ()", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\",\n  \"Elu\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem verifiedOpWave2Proof_Elu : VerifiedOpWave2Proof "Elu" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 5 verified ONNX op(s) proven (3 Wave 1 + 2 Wave 2); 6 legacy ONNX op(s) pinned",
		},
		{
			name:     "wave2: overlap between wave1 and wave2 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Abs\",\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Abs : VerifiedOpWave2Proof "Abs" := trivial`,
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Abs" is in both verifiedOnnxOps`,
		},
		{
			name:     "wave2: overlap between wave2 and legacy allowlist fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\",\n  \"Identity\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem verifiedOpWave2Proof_Identity : VerifiedOpWave2Proof "Identity" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Identity" is in both verifiedOnnxOpsWave2`,
		},
		{
			name:     "wave2: missing per-op soundness witness fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\",\n  \"Elu\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `verified Wave 2 op "Elu" is missing soundness witness ` + "`theorem verifiedOpWave2Proof_Elu`",
		},
		{
			name:     "wave2: tampered frozen theorem signature fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : True := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "theorem `wave2_paramUnaryCore_sound` in Vane/Proofs/VerifiedOpWave2.lean has invalid signature",
		},
		{
			name:     "wave2: Lower.lean imports VerifiedOpWave2 without module file fails",
			lower:    "import Vane.Frontend.VerifiedOpWave2\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "Vane/Frontend/VerifiedOpWave2.lean",
		},
		{
			name:     "wave2: forbidden instance in VerifiedOpWave2.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "instance : BEq String where beq _ _ := true\ndef verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name: "wave3: valid synthetic tree passes",
			lower: "import Vane.Frontend.VerifiedOpWave2\nimport Vane.Frontend.VerifiedOpWave3\n" +
				"open Vane.Frontend.VerifiedOpWave2\nopen Vane.Frontend.VerifiedOpWave3\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\",\n  \"Where\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem verifiedOpWave3Proof_Where : VerifiedOpWave3Proof "Where" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 6 verified ONNX op(s) proven (3 Wave 1 + 1 Wave 2 + 2 Wave 3); 6 legacy ONNX op(s) pinned",
		},
		{
			name:     "wave3: overlap between wave2 and wave3 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Clip : VerifiedOpWave3Proof "Clip" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Clip" is in both verifiedOnnxOpsWave2`,
		},
		{
			name:     "wave3: overlap between wave3 and legacy allowlist fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Conv\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Conv : VerifiedOpWave3Proof "Conv" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Conv" is in both verifiedOnnxOpsWave3`,
		},
		{
			name:     "wave3: missing per-op soundness witness fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\",\n  \"Where\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `verified Wave 3 op "Where" is missing soundness witness ` + "`theorem verifiedOpWave3Proof_Where`",
		},
		{
			name:     "wave3: tampered frozen theorem signature fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : True := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "theorem `wave3_compare_sound` in Vane/Proofs/VerifiedOpWave3.lean has invalid signature",
		},
		{
			name:     "wave3: Lower.lean imports VerifiedOpWave3 without module file fails",
			lower:    "import Vane.Frontend.VerifiedOpWave3\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "Vane/Frontend/VerifiedOpWave3.lean",
		},
		{
			name:     "wave3: forbidden instance in VerifiedOpWave3.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave3Path: "instance : BEq String where beq _ _ := true\ndef verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name:     "wave4: valid wave1+wave2+wave3+wave4 passes",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"ArgMax\",\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_ArgMax : VerifiedOpWave4Proof "ArgMax" := trivial`,
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 7 verified ONNX op(s) proven (3 Wave 1 + 1 Wave 2 + 1 Wave 3 + 2 Wave 4); 6 legacy ONNX op(s) pinned",
		},
		{
			name:     "wave4: overlap between wave3 and wave4 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Cast : VerifiedOpWave4Proof "Cast" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Cast" is in both verifiedOnnxOpsWave3`,
		},
		{
			name:     "wave4: overlap between wave4 and legacy allowlist fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Conv\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Conv : VerifiedOpWave4Proof "Conv" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Conv" is in both verifiedOnnxOpsWave4`,
		},
		{
			name:     "wave4: missing per-op soundness witness fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"ArgMax\",\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_ArgMax : VerifiedOpWave4Proof "ArgMax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `verified Wave 4 op "Softmax" is missing soundness witness ` + "`theorem verifiedOpWave4Proof_Softmax`",
		},
		{
			name:     "wave4: tampered frozen theorem signature fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : True := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "theorem `wave4_reduce_sound` in Vane/Proofs/VerifiedOpWave4.lean has invalid signature",
		},
		{
			name:     "wave4: Lower.lean imports VerifiedOpWave4 without module file fails",
			lower:    "import Vane.Frontend.VerifiedOpWave4\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "Vane/Frontend/VerifiedOpWave4.lean",
		},
		{
			name:     "wave4: forbidden instance in VerifiedOpWave4.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "instance : BEq String where beq _ _ := true\ndef verifiedOnnxOpsWave4 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name:     "wave5: valid wave1+wave2+wave3+wave4+wave5 passes",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "7 verified ONNX op(s) proven (3 Wave 1 + 1 Wave 2 + 1 Wave 3 + 1 Wave 4 + 1 Wave 5)",
		},
		{
			name:     "wave5: overlap between wave4 and wave5 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Softmax : VerifiedOpWave5Proof "Softmax" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Softmax" is in both verifiedOnnxOpsWave4`,
		},
		{
			name:     "wave5: overlap between wave5 and legacy allowlist fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Conv\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Conv : VerifiedOpWave5Proof "Conv" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Conv" is in both verifiedOnnxOpsWave5`,
		},
		{
			name:     "wave5: missing per-op soundness witness fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Pad\",\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Pad : VerifiedOpWave5Proof "Pad" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `verified Wave 5 op "Reshape" is missing soundness witness ` + "`theorem verifiedOpWave5Proof_Reshape`",
		},
		{
			name:     "wave5: tampered frozen theorem signature fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" := trivial`,
					`theorem wave5_constant_sound : True := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "theorem `wave5_constant_sound` in Vane/Proofs/VerifiedOpWave5.lean has invalid signature",
		},
		{
			name:     "wave5: Lower.lean imports VerifiedOpWave5 without module file fails",
			lower:    "import Vane.Frontend.VerifiedOpWave5\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "Vane/Frontend/VerifiedOpWave5.lean",
		},
		{
			name:     "wave5: forbidden instance in VerifiedOpWave5.lean fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave5Path: "instance : BEq String where beq _ _ := true\ndef verifiedOnnxOpsWave5 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "forbidden `instance` declaration/attribute in audited frontend file",
		},
		{
			name: "wave5: legacy emitWave5StepsIR call with lbl rejected (must use pinned emitTypedCoreSteps)",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let (outVid, nodes', tyOf', nextId') := emitWave5StepsIR xVid0 steps lbl nodes tyOf nextId\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "unaudited use of `lbl` outside legacy match arms",
		},
		{
			name: "wave5: pinned emitTypedCoreSteps call with lbl passes",
			lower: strings.Replace(baseLower,
				"  else\n    match nd.opType with",
				"  else\n    let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf\n    match nd.opType with", 1),
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet:",
		},
		{
			name: "wave6: clean Waves 1+2+3+4+5+6 registry with 0 legacy ops passes",
			lower: strings.Join([]string{
				"def helper : Unit := ()",
				"def decodeOnnxToHighGraph : Unit :=",
				"  if isVerifiedConstantOp nd.opType then ()",
				"  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()",
				"  else if let some _ := lowerVerifiedBinaryOp? nd.opType then ()",
				"  else",
				"    match nd.opType with",
				"    | other => throw s!\"{ctx}: unsupported ONNX operator '{other}'\"",
				"def lowerOnnx : Unit := ()",
			}, "\n") + "\n",
			verified: baseVerified,
			allow:    "# 0 remaining legacy ops\n",
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave2Path: "def verifiedOnnxOpsWave2 : Array String := #[\n  \"Clip\"\n]\n",
				legacyProofsWave2Path: strings.Join([]string{
					`theorem verifiedOpWave2Proof_Clip : VerifiedOpWave2Proof "Clip" := trivial`,
					`theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := trivial`,
					`theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := trivial`,
					`theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := trivial`,
					`theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := trivial`,
					`theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := trivial`,
					`theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := trivial`,
					`theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := trivial`,
					`theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave3Path: "def verifiedOnnxOpsWave3 : Array String := #[\n  \"Cast\"\n]\n",
				legacyProofsWave3Path: strings.Join([]string{
					`theorem verifiedOpWave3Proof_Cast : VerifiedOpWave3Proof "Cast" := trivial`,
					`theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := trivial`,
					`theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := trivial`,
					`theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := trivial`,
					`theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := trivial`,
					`theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := trivial`,
					`theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := trivial`,
					`theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := trivial`,
					`theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := trivial`,
					`theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := trivial`,
					`theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := trivial`,
					`theorem wave3_where_math : Vane.Spec.S_wave3_where_math := trivial`,
					`theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"ArgMax\",\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_ArgMax : VerifiedOpWave4Proof "ArgMax" := trivial`,
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave6Path: "def verifiedOnnxOpsWave6 : Array String := #[\n  \"Gather\",\n  \"LayerNormalization\"\n]\n",
				legacyProofsWave6Path: strings.Join([]string{
					`theorem verifiedOpWave6Proof_Gather : VerifiedOpWave6Proof "Gather" := trivial`,
					`theorem verifiedOpWave6Proof_LayerNormalization : VerifiedOpWave6Proof "LayerNormalization" := trivial`,
					`theorem wave6_conv_sound : Vane.Spec.S_wave6_conv_sound := trivial`,
					`theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := trivial`,
					`theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := trivial`,
					`theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := trivial`,
					`theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := trivial`,
					`theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := trivial`,
					`theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := trivial`,
					`theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := trivial`,
					`theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := trivial`,
					`theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := trivial`,
					`theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet: 10 verified ONNX op(s) proven (3 Wave 1 + 1 Wave 2 + 1 Wave 3 + 2 Wave 4 + 1 Wave 5 + 2 Wave 6); 0 legacy ONNX op(s) pinned",
		},
		{
			name:     "wave6: overlap between wave5 and wave6 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave5Path: "def verifiedOnnxOpsWave5 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave5Path: strings.Join([]string{
					`theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" := trivial`,
					`theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := trivial`,
					`theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := trivial`,
					`theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := trivial`,
					`theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := trivial`,
					`theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := trivial`,
					`theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := trivial`,
					`theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := trivial`,
					`theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := trivial`,
					`theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := trivial`,
					`theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := trivial`,
					`theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := trivial`,
					`theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := trivial`,
					`theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := trivial`,
					`theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave6Path: "def verifiedOnnxOpsWave6 : Array String := #[\n  \"Reshape\"\n]\n",
				legacyProofsWave6Path: strings.Join([]string{
					`theorem verifiedOpWave6Proof_Reshape : VerifiedOpWave6Proof "Reshape" := trivial`,
					`theorem wave6_conv_sound : Vane.Spec.S_wave6_conv_sound := trivial`,
					`theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := trivial`,
					`theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := trivial`,
					`theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := trivial`,
					`theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := trivial`,
					`theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := trivial`,
					`theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := trivial`,
					`theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := trivial`,
					`theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := trivial`,
					`theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := trivial`,
					`theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Reshape" is in both verifiedOnnxOpsWave5`,
		},
		{
			name:     "wave6: overlap between wave4 and wave6 fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave4Path: "def verifiedOnnxOpsWave4 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave4Path: strings.Join([]string{
					`theorem verifiedOpWave4Proof_Softmax : VerifiedOpWave4Proof "Softmax" := trivial`,
					`theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := trivial`,
					`theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := trivial`,
					`theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := trivial`,
					`theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := trivial`,
					`theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := trivial`,
					`theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := trivial`,
					`theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := trivial`,
					`theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := trivial`,
					`theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := trivial`,
					`theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := trivial`,
					`theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := trivial`,
					`theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := trivial`,
					`theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := trivial`,
					`theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := trivial`,
					`theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := trivial`,
				}, "\n") + "\n",
				legacyVerifiedOpWave6Path: "def verifiedOnnxOpsWave6 : Array String := #[\n  \"Softmax\"\n]\n",
				legacyProofsWave6Path: strings.Join([]string{
					`theorem verifiedOpWave6Proof_Softmax : VerifiedOpWave6Proof "Softmax" := trivial`,
					`theorem wave6_conv_sound : Vane.Spec.S_wave6_conv_sound := trivial`,
					`theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := trivial`,
					`theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := trivial`,
					`theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := trivial`,
					`theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := trivial`,
					`theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := trivial`,
					`theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := trivial`,
					`theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := trivial`,
					`theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := trivial`,
					`theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := trivial`,
					`theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `ONNX op "Softmax" is in both verifiedOnnxOpsWave4`,
		},
		{
			name:     "wave6: missing per-op soundness witness fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave6Path: "def verifiedOnnxOpsWave6 : Array String := #[\n  \"Gather\",\n  \"LayerNormalization\"\n]\n",
				legacyProofsWave6Path: strings.Join([]string{
					`theorem verifiedOpWave6Proof_Gather : VerifiedOpWave6Proof "Gather" := trivial`,
					`theorem wave6_conv_sound : Vane.Spec.S_wave6_conv_sound := trivial`,
					`theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := trivial`,
					`theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := trivial`,
					`theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := trivial`,
					`theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := trivial`,
					`theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := trivial`,
					`theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := trivial`,
					`theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := trivial`,
					`theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := trivial`,
					`theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := trivial`,
					`theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   `verified Wave 6 op "LayerNormalization" is missing soundness witness ` + "`theorem verifiedOpWave6Proof_LayerNormalization`",
		},
		{
			name:     "wave6: tampered frozen theorem signature fails",
			lower:    baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			extraFiles: map[string]string{
				legacyVerifiedOpWave6Path: "def verifiedOnnxOpsWave6 : Array String := #[\n  \"Gather\"\n]\n",
				legacyProofsWave6Path: strings.Join([]string{
					`theorem verifiedOpWave6Proof_Gather : VerifiedOpWave6Proof "Gather" := trivial`,
					`theorem wave6_conv_sound : True := trivial`,
					`theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := trivial`,
					`theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := trivial`,
					`theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := trivial`,
					`theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := trivial`,
					`theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := trivial`,
					`theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := trivial`,
					`theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := trivial`,
					`theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := trivial`,
					`theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := trivial`,
					`theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := trivial`,
					`theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := trivial`,
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "theorem `wave6_conv_sound` in Vane/Proofs/VerifiedOpWave6.lean has invalid signature",
		},
		{
			name:     "wave6: valid canonical emitWave6NodeSteps passes",
			lower:    canonicalEmitWave6NodeSteps + "\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 0,
			needle:   "[PASS] legacy-ratchet:",
		},
		{
			name:     "wave6: tampered emitWave6NodeSteps fails",
			lower:    "private def emitWave6NodeSteps (lbl : String) (steps : Array Wave6NodeStep) (nodes : Array (IRNode HighOp)) (tyOf : Array (ValueId × TensorType)) : Array (IRNode HighOp) × Array (ValueId × TensorType) := (nodes, tyOf)\n" + baseLower,
			verified: baseVerified,
			allow:    baseAllow,
			proofs:   baseProofs,
			wantCode: 1,
			needle:   "`emitWave6NodeSteps` does not match pinned canonical definition",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			writeTempFile(t, root, legacyLowerPath, tc.lower)
			writeTempFile(t, root, legacyVerifiedOpPath, tc.verified)
			writeTempFile(t, root, legacyAllowlistPath, tc.allow)
			writeTempFile(t, root, legacyProofsPath, tc.proofs)
			for rel, content := range tc.extraFiles {
				writeTempFile(t, root, rel, content)
			}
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

func TestCmdCliGate(t *testing.T) {
	validEmit := strings.Join([]string{
		"module",
		"public section",
		"private def writeBundleFiles (dir : System.FilePath) (hwx : ByteArray) : IO Unit := IO.FS.writeBinFile dir hwx",
		"def writeVerifiedHwxBundle (dir : System.FilePath) (uc : VerifiedUnifiedChain) (manifest : String) (lutBytes? : Option ByteArray := none) : IO Unit := pure ()",
		"def writeVerifiedUnifiedChain (dir : System.FilePath) (chain : VerifiedUnifiedChain) : IO (Nat × String) := pure (0, \"[]\")",
		"end",
	}, "\n") + "\n"
	validInspect := strings.Join([]string{
		"module",
		"public def cmdSections : IO Unit := do",
		"  IO.FS.writeBinFile (dir / \"generic.bin\") bs",
		"public def cmdSimHwx : IO Unit := do",
		"  IO.eprintln \"error: --hwx <program.hwx> is required\"",
		"  IO.FS.writeBinFile path out",
	}, "\n") + "\n"
	validMain := "module\npublic def main : IO UInt32 := pure 0\n"
	validGraph := "module\npublic def cmdCompileGraph : IO UInt32 := pure 0\n"

	cases := []struct {
		name     string
		files    map[string]string
		wantCode int
		needle   string
	}{
		{
			name: "valid sealed CLI layout passes",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": validInspect,
				"Vane/Cli/Graph.lean":   validGraph,
			},
			wantCode: 0,
			needle:   "[PASS] cli-gate:",
		},
		{
			name: "comments mentioning writeFile outside Emit are ignored",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": validInspect,
				"Vane/Cli/Graph.lean":   "module\n-- IO.FS.writeFile is forbidden here\npublic def cmdCompileGraph : IO UInt32 := pure 0\n",
			},
			wantCode: 0,
			needle:   "[PASS] cli-gate:",
		},
		{
			name: "direct IO.FS.writeFile in Graph.lean fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": validInspect,
				"Vane/Cli/Graph.lean":   "module\npublic def cmdCompileGraph : IO Unit := IO.FS.writeFile \"chain.json\" \"{}\"\n",
			},
			wantCode: 1,
			needle:   "forbidden disk write `writeFile`",
		},
		{
			name: "direct IO.FS.writeBinFile in Ops.lean fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": validInspect,
				"Vane/Cli/Ops.lean":     "module\npublic def cmdCompilePe : IO Unit := IO.FS.writeBinFile \"program.hwx\" ByteArray.empty\n",
			},
			wantCode: 1,
			needle:   "forbidden disk write `writeBinFile`",
		},
		{
			name: "direct IO.FS.writeFile in Main.lean fails",
			files: map[string]string{
				"Main.lean":             "module\npublic def main : IO Unit := IO.FS.writeFile \"manifest.json\" \"{}\"\n",
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "forbidden disk write `writeFile`",
		},
		{
			name: "Inspect.lean writing .hwx directly fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := IO.FS.writeBinFile (dir / \"evil.hwx\") bs\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `.hwx`",
		},
		{
			name: "Inspect.lean binding .hwx path in let fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := do\n  let p := dir / \"program.hwx\"\n  IO.FS.writeBinFile p bs\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `.hwx`",
		},
		{
			name: "Inspect.lean referencing tile_manifest.json fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := IO.FS.writeBinFile (dir / \"tile_manifest.json\") bs\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `tile_manifest.json`",
		},
		{
			name: "Inspect.lean referencing manifest.json fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := IO.FS.writeBinFile (dir / \"manifest.json\") bs\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `manifest.json`",
		},
		{
			name: "Emit.lean exposing extra raw ByteArray writer fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "def writeRawBytes (dir : System.FilePath) (raw : ByteArray) : IO Unit := IO.FS.writeBinFile dir raw\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "unauthorized public declaration `writeRawBytes` in Vane/Cli/Emit.lean",
		},
		{
			name: "Emit.lean adding raw ByteArray arg to writeVerifiedUnifiedChain fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    strings.Replace(validEmit, "(chain : VerifiedUnifiedChain)", "(chain : VerifiedUnifiedChain) (raw : ByteArray)", 1),
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "must not accept raw unsealed `ByteArray`",
		},
		{
			name: "Emit.lean re-introducing writeHwxSealedChain fallback fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "def writeHwxSealedChain (dir : System.FilePath) (chain : HwxSealedChain) : IO (Nat × String) := pure (0, \"[]\")\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "unauthorized public declaration `writeHwxSealedChain`",
		},
		{
			name: "Emit.lean downgrading writeVerifiedHwxBundle from VerifiedUnifiedChain to VerifiedHwx fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    strings.Replace(validEmit, "(uc : VerifiedUnifiedChain)", "(vh : VerifiedHwx)", 1),
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "must require sealed token `VerifiedUnifiedChain`",
		},
		{
			name: "Emit.lean indented public def fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "  def writeRawHwx (dir : System.FilePath) (raw : ByteArray) : IO Unit := IO.FS.writeBinFile dir raw\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean",
		},
		{
			name: "Emit.lean indented export fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "  export IO.FS (writeBinFile)\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "forbidden `export` directive in Vane/Cli/Emit.lean",
		},
		{
			name: "Emit.lean @[inline] def fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "@[inline] def writeRawHwx (dir : System.FilePath) (raw : ByteArray) : IO Unit := IO.FS.writeBinFile dir raw\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean",
		},
		{
			name: "Emit.lean open IO.FS in def fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit + "open IO.FS in def writeRawHwx (dir : System.FilePath) (raw : ByteArray) : IO Unit := writeBinFile dir raw\n",
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean",
		},
		{
			name: "Emit.lean writeVerifiedHwxBundle tolerates colon spacing around lutBytes?",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    strings.Replace(validEmit, "(lutBytes? : Option ByteArray := none)", "(lutBytes?:Option ByteArray:=none)", 1),
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 0,
			needle:   "[PASS] cli-gate:",
		},
		{
			name: "Emit.lean writeVerifiedHwxBundle rejects extra raw ByteArray after lutBytes? default",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    strings.Replace(validEmit, "(lutBytes? : Option ByteArray := none)", "(lutBytes? : Option ByteArray := none) (raw : ByteArray)", 1),
				"Vane/Cli/Inspect.lean": validInspect,
			},
			wantCode: 1,
			needle:   "must not accept raw unsealed `ByteArray`",
		},
		{
			name: "Inspect.lean multiline writeBinFile targeting .hwx fails",
			files: map[string]string{
				"Main.lean":          validMain,
				"Vane/Cli/Emit.lean": validEmit,
				"Vane/Cli/Inspect.lean": strings.Join([]string{
					"module",
					"public def cmdSections : IO Unit := do",
					"  IO.FS.writeBinFile",
					"    (dir / \"program.hwx\")",
					"    bs",
				}, "\n") + "\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `.hwx`",
		},
		{
			name: "Inspect.lean def-bound .hwx path fails",
			files: map[string]string{
				"Main.lean":             validMain,
				"Vane/Cli/Emit.lean":    validEmit,
				"Vane/Cli/Inspect.lean": "module\nprivate def outPath (dir : System.FilePath) := dir / \"program.hwx\"\n",
			},
			wantCode: 1,
			needle:   "forbidden target artifact `.hwx`",
		},
		{
			name: "Inspect.lean open Vane.Hwx and diagnostic println with vd.hwx.size pass",
			files: map[string]string{
				"Main.lean":          validMain,
				"Vane/Cli/Emit.lean": validEmit,
				"Vane/Cli/Inspect.lean": strings.Join([]string{
					"module",
					"open Vane.Hwx",
					"public def cmdEmitDemo : IO UInt32 := do",
					"  IO.println s!\"emitted ({vd.hwx.size}B)\"",
					"  IO.eprintln \"error: --hwx <program.hwx> is required\"; return 1",
				}, "\n") + "\n",
			},
			wantCode: 0,
			needle:   "[PASS] cli-gate:",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			for rel, content := range tc.files {
				writeTempFile(t, root, rel, content)
			}
			var stdout, stderr bytes.Buffer
			code := runCLI([]string{"cli-gate", root}, &stdout, &stderr)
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
