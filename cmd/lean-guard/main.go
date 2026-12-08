// Command lean-guard provides source-level guards for the Lean 4 codebase:
//
//	lean-guard forbidden [ROOT]       reject proof and trust shortcuts in Lean sources
//	lean-guard tcb [ROOT]             keep Vane/Verify.lean's import closure inside the TCB
//	lean-guard evidence [ROOT]        keep Vane/Spec/EVIDENCE.md rows pinned to Vane/Spec/Machine.lean
//	lean-guard pins [ROOT]            keep Vane/Spec/* and pinned IR semantic vocabulary files at spec-pins.sha256
//	lean-guard legacy-ratchet [ROOT]  lock Vane/Frontend/Lower.lean against unverified ONNX op growth
//	lean-guard cli-gate [ROOT]        enforce sanctioned sealed disk emission in Vane/Cli/ and Main.lean
//	lean-guard selftest               run built-in lexer and scanner self-tests
//
// The forbidden and tcb checks inspect code only: comments (-- ..., nested /- ... -/) and the
// literal text of strings and characters are blanked out first, while {...}
// interpolation expressions inside s!"..." / m!"..." / f!"..." remain scanned
// as code and raw string literals (r", r#", ...) fail closed.
package main

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

const usageText = `Source-level guards for the Lean code, run by ` + "`nix flake check`" + `.

  lean-guard forbidden [ROOT]       reject proof and trust shortcuts in Lean sources
  lean-guard tcb [ROOT]             keep Vane/Verify.lean's import closure inside the TCB
  lean-guard evidence [ROOT]        keep Vane/Spec/EVIDENCE.md rows pinned to Vane/Spec/Machine.lean
  lean-guard pins [ROOT]            keep Vane/Spec/* and pinned IR semantic vocabulary files at spec-pins.sha256
  lean-guard legacy-ratchet [ROOT]  lock Vane/Frontend/Lower.lean against unverified ONNX op growth
  lean-guard cli-gate [ROOT]        enforce sanctioned sealed disk emission in Vane/Cli/ and Main.lean
  lean-guard selftest               run built-in lexer and scanner self-tests

The forbidden and tcb commands look at code only: comments (` + "`-- ...`" + `, nested ` + "`/- ... -/`" + `) and the
literal text of strings and characters are blanked out first, while ` + "`{...}`" + `
interpolation expressions inside ` + "`s!\"...\"`" + ` / ` + "`m!\"...\"`" + ` / ` + "`f!\"...\"`" + ` remain scanned
as code and raw string literals (` + "`r\"`" + `, ` + "`r#\"`" + `, ...) fail closed.
`

var forbiddenTokens = []string{
	"sorry",
	"admit",
	"native_decide",
	"implemented_by",
	"bv_decide",
	"unsafe",
	"skipKernelTC",
	"extern",
}

var forbiddenSyntaxDeclSet = map[string]bool{
	"macro":       true,
	"macro_rules": true,
	"syntax":      true,
	"elab":        true,
	"elab_rules":  true,
	"notation":    true,
	"infix":       true,
	"infixl":      true,
	"infixr":      true,
	"prefix":      true,
	"postfix":     true,
}

var declModifierSet = map[string]bool{
	"local":         true,
	"scoped":        true,
	"private":       true,
	"protected":     true,
	"public":        true,
	"meta":          true,
	"noncomputable": true,
}

const tcbRoot = "Vane.Verify"

var tcbAllowlist = map[string]bool{
	"Vane.Binary":     true,
	"Vane.TaskStream": true,
	"Vane.Hwx":        true,
	"Vane.Register":   true,
	"Vane.Reach":      true,
}

func lineOf(runes []rune, pos int) int {
	line := 1
	for i := 0; i < pos && i < len(runes); i++ {
		if runes[i] == '\n' {
			line++
		}
	}
	return line
}

func isWordChar(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) || unicode.IsNumber(r) || r == '_'
}

func isWordIdentChar(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) || unicode.IsNumber(r) || r == '_' || r == '\''
}

func isIdentChar(r rune) bool {
	return (r >= 'a' && r <= 'z') ||
		(r >= 'A' && r <= 'Z') ||
		(r >= '0' && r <= '9') ||
		r == '_' || r == '\'' || r == '!' || r == '?' || r == '.'
}

func isHexDigit(r rune) bool {
	return (r >= '0' && r <= '9') || (r >= 'a' && r <= 'f') || (r >= 'A' && r <= 'F')
}

func hasPrefixAt(runes []rune, i int, a, b rune) bool {
	return i+1 < len(runes) && runes[i] == a && runes[i+1] == b
}

func isRawStringOpener(runes []rune, i int) bool {
	if runes[i] != 'r' {
		return false
	}
	if i > 0 && isWordIdentChar(runes[i-1]) {
		return false
	}
	j := i + 1
	for j < len(runes) && runes[j] == '#' {
		j++
	}
	return j < len(runes) && runes[j] == '"'
}

func isInterpPrefix(runes []rune, i int) bool {
	n := len(runes)
	if i+1 >= n || (runes[i] != 's' && runes[i] != 'm' && runes[i] != 'f') || runes[i+1] != '!' {
		return false
	}
	if i > 0 && isWordIdentChar(runes[i-1]) {
		return false
	}
	if i+2 >= n {
		return false
	}
	nxt := runes[i+2]
	return nxt == '"' ||
		unicode.IsSpace(nxt) ||
		hasPrefixAt(runes, i+2, '/', '-') ||
		hasPrefixAt(runes, i+2, '-', '-')
}

// matchCharLit matches a Lean character literal starting at a single quote:
// regular char ('x'), simple escape ('\n'), hex escape ('\x41'), or unicode escape ('\u0041').
func matchCharLit(runes []rune, i int) (int, bool) {
	n := len(runes)
	if i >= n || runes[i] != '\'' {
		return 0, false
	}
	if i+1 < n && runes[i+1] == '\\' {
		if i+5 < n && runes[i+2] == 'x' && isHexDigit(runes[i+3]) && isHexDigit(runes[i+4]) && runes[i+5] == '\'' {
			return i + 6, true
		}
		if i+7 < n && runes[i+2] == 'u' &&
			isHexDigit(runes[i+3]) && isHexDigit(runes[i+4]) &&
			isHexDigit(runes[i+5]) && isHexDigit(runes[i+6]) &&
			runes[i+7] == '\'' {
			return i + 8, true
		}
		if i+3 < n && runes[i+2] != '\n' && runes[i+3] == '\'' {
			return i + 4, true
		}
		return 0, false
	}
	if i+2 < n && runes[i+1] != '\\' && runes[i+1] != '\'' && runes[i+1] != '\n' && runes[i+2] == '\'' {
		return i + 3, true
	}
	return 0, false
}

func scanString(runes []rune, i int, out *[]rune, filename string, interpolated bool) (int, error) {
	n := len(runes)
	start := i
	i++ // consume opening '"'
	*out = append(*out, '"')
	for i < n {
		c := runes[i]
		if c == '"' {
			*out = append(*out, '"')
			return i + 1, nil
		}
		if c == '\\' {
			if i+1 >= n {
				return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
			}
			if runes[i+1] == '\n' {
				*out = append(*out, '\n')
			}
			i += 2
		} else if interpolated && c == '{' {
			*out = append(*out, '"', ' ', '{', ' ')
			var err error
			i, err = scanCode(runes, i+1, out, filename, true)
			if err != nil {
				return 0, err
			}
			*out = append(*out, ' ', '}', ' ', '"')
		} else {
			if c == '\n' {
				*out = append(*out, '\n')
			}
			i++
		}
	}
	return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
}

func scanCode(runes []rune, i int, out *[]rune, filename string, stopOnRbrace bool) (int, error) {
	n := len(runes)
	braceDepth := 0
	pendingInterp := false
	for i < n {
		c := runes[i]
		if stopOnRbrace {
			if c == '{' {
				braceDepth++
				pendingInterp = false
				*out = append(*out, c)
				i++
				continue
			}
			if c == '}' {
				if braceDepth == 0 {
					return i + 1, nil
				}
				braceDepth--
				pendingInterp = false
				*out = append(*out, c)
				i++
				continue
			}
		}

		if hasPrefixAt(runes, i, '/', '-') {
			start := i
			depth := 1
			i += 2
			for i < n && depth > 0 {
				if hasPrefixAt(runes, i, '/', '-') {
					depth++
					i += 2
				} else if hasPrefixAt(runes, i, '-', '/') {
					depth--
					i += 2
				} else {
					if runes[i] == '\n' {
						*out = append(*out, '\n')
					}
					i++
				}
			}
			if depth > 0 {
				return 0, fmt.Errorf("%s:%d: unterminated block comment", filename, lineOf(runes, start))
			}
			*out = append(*out, ' ')
		} else if hasPrefixAt(runes, i, '-', '-') {
			for i < n && runes[i] != '\n' {
				i++
			}
		} else if unicode.IsSpace(c) {
			*out = append(*out, c)
			i++
		} else if isRawStringOpener(runes, i) {
			return 0, fmt.Errorf("%s:%d: raw string literal is forbidden by lean-guard", filename, lineOf(runes, i))
		} else if isInterpPrefix(runes, i) {
			*out = append(*out, runes[i], runes[i+1])
			i += 2
			pendingInterp = true
		} else if c == '"' {
			var err error
			i, err = scanString(runes, i, out, filename, pendingInterp)
			if err != nil {
				return 0, err
			}
			pendingInterp = false
		} else if c == '\'' && (len(*out) == 0 || !isIdentChar((*out)[len(*out)-1])) {
			pendingInterp = false
			if nextIdx, ok := matchCharLit(runes, i); ok {
				i = nextIdx
				*out = append(*out, '\'', ' ', '\'')
			} else {
				*out = append(*out, c)
				i++
			}
		} else {
			pendingInterp = false
			*out = append(*out, c)
			i++
		}
	}

	if stopOnRbrace {
		return 0, fmt.Errorf("%s:%d: unterminated string interpolation", filename, lineOf(runes, n))
	}
	return i, nil
}

// stripLean blanks out comments and string/char literal text while scanning
// {...} interpolations as code and rejecting raw string literals fail-closed.
func stripLean(src, filename string) (string, error) {
	runes := []rune(src)
	out := make([]rune, 0, len(runes))
	if _, err := scanCode(runes, 0, &out, filename, false); err != nil {
		return "", err
	}
	return string(out), nil
}

func containsWord(line, word string) bool {
	offset := 0
	for {
		idx := strings.Index(line[offset:], word)
		if idx < 0 {
			return false
		}
		start := offset + idx
		end := start + len(word)
		leftOK := true
		if start > 0 {
			prev, _ := utf8.DecodeLastRuneInString(line[:start])
			leftOK = !isWordChar(prev)
		}
		rightOK := true
		if end < len(line) {
			next, _ := utf8.DecodeRuneInString(line[end:])
			rightOK = !isWordChar(next)
		}
		if leftOK && rightOK {
			return true
		}
		offset = start + 1
	}
}

type lineTokKind int

const (
	tokWord lineTokKind = iota
	tokAttr
	tokOp
	tokPunct
)

type lineTok struct {
	kind lineTokKind
	text string
}

func tokenizeLine(line string) []lineTok {
	runes := []rune(line)
	n := len(runes)
	var toks []lineTok
	i := 0
	for i < n {
		r := runes[i]
		if unicode.IsSpace(r) {
			i++
			continue
		}
		if r == '@' && i+1 < n && runes[i+1] == '[' {
			start := i
			i += 2
			depth := 1
			for i < n && depth > 0 {
				if runes[i] == '[' {
					depth++
				} else if runes[i] == ']' {
					depth--
				}
				i++
			}
			toks = append(toks, lineTok{kind: tokAttr, text: string(runes[start:i])})
			continue
		}
		if isWordChar(r) {
			start := i
			i++
			for i < n && isWordIdentChar(runes[i]) {
				i++
			}
			toks = append(toks, lineTok{kind: tokWord, text: string(runes[start:i])})
			continue
		}
		if i+1 < n && ((r == ':' && runes[i+1] == '=') || (r == '=' && runes[i+1] == '>')) {
			toks = append(toks, lineTok{kind: tokOp, text: string(runes[i : i+2])})
			i += 2
			continue
		}
		toks = append(toks, lineTok{kind: tokPunct, text: string(r)})
		i++
	}
	return toks
}

// scanSyntaxDeclsOnLine detects Lean syntax/macro/elab/notation declarations on a single
// comment- and string-stripped line while avoiding false positives on identifiers (e.g.
// prefixLen), field projections (prefix.length / foo.prefix), struct field assignments
// (prefix := ...), and expression-level `for ... in` / `let ... in`.
func scanSyntaxDeclsOnLine(line string) []string {
	toks := tokenizeLine(line)
	var hits []string
	atCmdStart := true
	afterIn := false
	delimDepth := 0
	seenAssign := false
	lineHead := ""
	for i := 0; i < len(toks); i++ {
		t := toks[i]
		if t.kind == tokPunct {
			switch t.text {
			case "(", "{", "[":
				delimDepth++
				atCmdStart = false
				afterIn = false
			case ")", "}", "]":
				if delimDepth > 0 {
					delimDepth--
				}
				atCmdStart = false
				afterIn = false
			case ";":
				if delimDepth == 0 {
					atCmdStart = true
					afterIn = false
					seenAssign = false
				}
			default:
				atCmdStart = false
				afterIn = false
			}
			continue
		}
		if t.kind == tokAttr {
			continue
		}
		if t.kind == tokOp {
			if delimDepth == 0 && t.text == ":=" {
				seenAssign = true
			}
			atCmdStart = false
			afterIn = false
			continue
		}
		if lineHead == "" {
			lineHead = t.text
		}
		if atCmdStart && delimDepth == 0 {
			if declModifierSet[t.text] {
				continue
			}
			if forbiddenSyntaxDeclSet[t.text] {
				hasNext := i+1 < len(toks)
				if hasNext && toks[i+1].kind == tokOp && toks[i+1].text == ":=" {
					atCmdStart = false
					afterIn = false
					continue
				}
				if hasNext && toks[i+1].kind == tokPunct && toks[i+1].text == "." {
					atCmdStart = false
					afterIn = false
					continue
				}
				if afterIn && !hasNext && t.text != "macro_rules" && t.text != "elab_rules" {
					atCmdStart = false
					afterIn = false
					continue
				}
				hits = append(hits, t.text)
				atCmdStart = false
				afterIn = false
				continue
			}
			atCmdStart = false
			afterIn = false
		}
		if delimDepth == 0 && !seenAssign && t.text == "in" && lineHead != "for" && lineHead != "let" {
			atCmdStart = true
			afterIn = true
		}
	}
	return hits
}

func scanSource(src, filename string) ([]string, error) {
	code, err := stripLean(src, filename)
	if err != nil {
		return nil, err
	}
	var hits []string
	lines := strings.Split(code, "\n")
	for i, line := range lines {
		lineno := i + 1
		for _, tok := range forbiddenTokens {
			if containsWord(line, tok) {
				hits = append(hits, fmt.Sprintf("%s:%d: forbidden `%s`", filename, lineno, tok))
			}
		}
		for _, decl := range scanSyntaxDeclsOnLine(line) {
			hits = append(hits, fmt.Sprintf("%s:%d: forbidden `%s` declaration", filename, lineno, decl))
		}
	}
	return hits, nil
}

func isRegularFile(path string) bool {
	info, err := os.Stat(path)
	return err == nil && info.Mode().IsRegular()
}

func leanFiles(root string) ([]string, error) {
	var files []string
	for _, top := range []string{"Main.lean", "Vane.lean"} {
		p := filepath.Join(root, top)
		if isRegularFile(p) {
			files = append(files, p)
		}
	}
	for _, dirName := range []string{"Vane", "Test"} {
		dirPath := filepath.Join(root, dirName)
		if _, err := os.Stat(dirPath); err != nil {
			if errors.Is(err, os.ErrNotExist) {
				continue
			}
			return nil, err
		}
		var dirFiles []string
		err := filepath.WalkDir(dirPath, func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if !d.IsDir() && strings.HasSuffix(d.Name(), ".lean") && isRegularFile(path) {
				dirFiles = append(dirFiles, path)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
		sort.Slice(dirFiles, func(i, j int) bool {
			return filepath.ToSlash(dirFiles[i]) < filepath.ToSlash(dirFiles[j])
		})
		files = append(files, dirFiles...)
	}
	return files, nil
}

func readUTF8File(path, rel string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	if !utf8.Valid(data) {
		return "", fmt.Errorf("%s: invalid UTF-8", rel)
	}
	return string(data), nil
}

func cmdForbidden(root string, stdout, stderr io.Writer) int {
	files, err := leanFiles(root)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] forbidden-scan: %v\n", err)
		return 1
	}
	var hits []string
	scanned := 0
	for _, f := range files {
		rel, err := filepath.Rel(root, f)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] forbidden-scan: %v\n", err)
			return 1
		}
		relPosix := filepath.ToSlash(rel)
		scanned++
		src, err := readUTF8File(f, relPosix)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] forbidden-scan: %v\n", err)
			return 1
		}
		fileHits, err := scanSource(src, relPosix)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] forbidden-scan: %v\n", err)
			return 1
		}
		hits = append(hits, fileHits...)
	}
	if scanned == 0 {
		fmt.Fprintln(stderr, "[FAIL] forbidden-scan: no Lean files found")
		return 1
	}
	for _, h := range hits {
		fmt.Fprintf(stderr, "[FAIL] forbidden-scan: %s\n", h)
	}
	if len(hits) > 0 {
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] forbidden-scan: %d Lean files free of %s and syntax/macro/elab/notation declarations\n", scanned, strings.Join(forbiddenTokens, ", "))
	return 0
}

type headerTok struct {
	text string
	line int
}

func scanHeaderTokens(code string) []headerTok {
	var toks []headerTok
	line := 1
	i := 0
	for i < len(code) {
		r, size := utf8.DecodeRuneInString(code[i:])
		if unicode.IsSpace(r) {
			if r == '\n' {
				line++
			}
			i += size
			continue
		}
		tokLine := line
		start := i
		for i < len(code) {
			r2, size2 := utf8.DecodeRuneInString(code[i:])
			if unicode.IsSpace(r2) {
				break
			}
			i += size2
		}
		toks = append(toks, headerTok{text: code[start:i], line: tokLine})
	}
	return toks
}

func isHeaderKeyword(tok string) bool {
	switch tok {
	case "public", "private", "meta", "import":
		return true
	default:
		return false
	}
}

func isValidModuleName(tok string) bool {
	if tok == "" || isHeaderKeyword(tok) {
		return false
	}
	for _, seg := range strings.Split(tok, ".") {
		if seg == "" {
			return false
		}
		for idx, r := range seg {
			if idx == 0 {
				if !unicode.IsLetter(r) && r != '_' {
					return false
				}
			} else if !isWordIdentChar(r) {
				return false
			}
		}
	}
	return true
}

// parseHeaderImports extracts imported module names from a comment- and string-stripped
// Lean 4 module header:
//
//	[module] [prelude] ([public | private] [meta] import [all] <mod1> [<mod2>...])*
//
// It fails closed on malformed import clauses (missing or invalid module names).
func parseHeaderImports(code, rel string) ([]string, error) {
	toks := scanHeaderTokens(code)
	i := 0
	if i < len(toks) && toks[i].text == "module" {
		i++
	}
	if i < len(toks) && toks[i].text == "prelude" {
		i++
	}

	var mods []string
	for i < len(toks) {
		importIdx := -1
		switch toks[i].text {
		case "import":
			importIdx = i
		case "meta":
			if i+1 < len(toks) && toks[i+1].text == "import" {
				importIdx = i + 1
			}
		case "public", "private":
			if i+1 < len(toks) && toks[i+1].text == "import" {
				importIdx = i + 1
			} else if i+2 < len(toks) && toks[i+1].text == "meta" && toks[i+2].text == "import" {
				importIdx = i + 2
			}
		}
		if importIdx < 0 {
			break
		}

		importLine := toks[importIdx].line
		i = importIdx + 1
		if i < len(toks) && toks[i].text == "all" {
			i++
		}
		if i >= len(toks) {
			return nil, fmt.Errorf("%s:%d: expected module name after import", rel, importLine)
		}
		if !isValidModuleName(toks[i].text) {
			return nil, fmt.Errorf("%s:%d: invalid module name %q after import", rel, toks[i].line, toks[i].text)
		}
		modLine := toks[i].line
		mods = append(mods, toks[i].text)
		i++

		for i < len(toks) && toks[i].line == modLine && !isHeaderKeyword(toks[i].text) {
			if !isValidModuleName(toks[i].text) {
				return nil, fmt.Errorf("%s:%d: invalid module name %q in import", rel, toks[i].line, toks[i].text)
			}
			mods = append(mods, toks[i].text)
			i++
		}
	}
	return mods, nil
}

func importsOf(root, module string) ([]string, error) {
	rel := strings.ReplaceAll(module, ".", "/") + ".lean"
	path := filepath.Join(root, filepath.FromSlash(rel))
	src, err := readUTF8File(path, rel)
	if err != nil {
		return nil, err
	}
	code, err := stripLean(src, rel)
	if err != nil {
		return nil, err
	}
	return parseHeaderImports(code, rel)
}

func allowedModulesSorted() []string {
	allowed := make([]string, 0, len(tcbAllowlist))
	for m := range tcbAllowlist {
		allowed = append(allowed, m)
	}
	sort.Strings(allowed)
	return allowed
}

func cmdTCB(root string, stdout, stderr io.Writer) int {
	direct, err := importsOf(root, tcbRoot)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] tcb-check: %v\n", err)
		return 1
	}
	if len(direct) == 0 {
		fmt.Fprintf(stderr, "[FAIL] tcb-check: no imports found in %s; refusing to pass an empty check\n", tcbRoot)
		return 1
	}

	type edge struct {
		parent string
		mod    string
	}
	var errs []string
	seen := make(map[string]bool)
	stack := make([]edge, 0, len(direct))
	for _, m := range direct {
		stack = append(stack, edge{parent: tcbRoot, mod: m})
	}
	for len(stack) > 0 {
		e := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if seen[e.mod] {
			continue
		}
		seen[e.mod] = true
		if !tcbAllowlist[e.mod] {
			errs = append(errs, fmt.Sprintf("%s imports %s, which is outside the verifier TCB", e.parent, e.mod))
			continue
		}
		subImports, err := importsOf(root, e.mod)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] tcb-check: %v\n", err)
			return 1
		}
		for _, m := range subImports {
			stack = append(stack, edge{parent: e.mod, mod: m})
		}
	}

	sort.Strings(errs)
	for _, e := range errs {
		fmt.Fprintf(stderr, "[FAIL] tcb-check: %s\n", e)
	}
	if len(errs) > 0 {
		fmt.Fprintf(stderr, "[FAIL] tcb-check: allowed modules: %s\n", strings.Join(allowedModulesSorted(), ", "))
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] tcb-check: %s imports %s; import closure (%d modules) stays inside the TCB allowlist\n",
		tcbRoot, strings.Join(direct, ", "), len(seen))
	return 0
}

const (
	evidencePath  = "Vane/Spec/EVIDENCE.md"
	evidenceModel = "Vane/Spec/Machine.lean"
)

var sha256HexRe = regexp.MustCompile(`^[0-9a-f]{64}$`)

// evidenceRows returns the first cell of every data row of the first Markdown table in src.
func evidenceRows(src string) ([]string, error) {
	var rows []string
	state := 0 // 0: before header, 1: expecting separator, 2: in rows, 3: after table
	for i, line := range strings.Split(src, "\n") {
		line = strings.TrimSpace(strings.TrimSuffix(line, "\r"))
		isRow := strings.HasPrefix(line, "|")
		switch state {
		case 0:
			if isRow {
				state = 1
			}
		case 1:
			if !isRow || strings.Trim(line, "|-: ") != "" {
				return nil, fmt.Errorf("%s:%d: table header must be followed by a separator row", evidencePath, i+1)
			}
			state = 2
		case 2:
			if !isRow {
				state = 3
				continue
			}
			cells := strings.Split(strings.Trim(line, "|"), "|")
			rows = append(rows, strings.Trim(strings.TrimSpace(cells[0]), "`"))
		}
	}
	if state < 2 {
		return nil, fmt.Errorf("%s: no evidence table found", evidencePath)
	}
	return rows, nil
}

func cmdEvidence(root string, stdout, stderr io.Writer) int {
	src, err := readUTF8File(filepath.Join(root, filepath.FromSlash(evidencePath)), evidencePath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] evidence-check: %v\n", err)
		return 1
	}
	model, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(evidenceModel)))
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] evidence-check: %v\n", err)
		return 1
	}
	sum := sha256.Sum256(model)
	want := hex.EncodeToString(sum[:])
	rows, err := evidenceRows(src)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] evidence-check: %v\n", err)
		return 1
	}
	if len(rows) == 0 {
		// Once the spec files are pinned, an empty ledger would leave the model without any
		// device run behind it, so it is a failure rather than a vacuous pass.
		pinned, err := pinTableExists(root)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] evidence-check: %v\n", err)
			return 1
		}
		if pinned {
			fmt.Fprintf(stderr, "[FAIL] evidence-check: %s has no evidence rows; %s must be backed by at least one recorded device run\n", evidencePath, evidenceModel)
			return 1
		}
	}
	bad := 0
	for i, got := range rows {
		if !sha256HexRe.MatchString(got) {
			fmt.Fprintf(stderr, "[FAIL] evidence-check: row %d: %q is not a lowercase hex SHA-256\n", i+1, got)
			bad++
		} else if got != want {
			fmt.Fprintf(stderr, "[FAIL] evidence-check: row %d records %s, but %s is now %s\n", i+1, got, evidenceModel, want)
			bad++
		}
	}
	if bad > 0 {
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] evidence-check: %d row(s) in %s match %s (sha256 %s)\n", len(rows), evidencePath, evidenceModel, want)
	return 0
}

const (
	pinTablePath = "spec-pins.sha256"
	specDir      = "Vane/Spec"
)

// pinnedVocabFiles lists the IR semantic vocabulary and LUT specification files referenced by
// frozen theorems that must be SHA-256 pinned in spec-pins.sha256 alongside every file under Vane/Spec/.
var pinnedVocabFiles = []string{
	"Vane/IR/Graph.lean",
	"Vane/IR/Semantics.lean",
	"Vane/IR/Validate.lean",
	"Vane/Lut.lean",
}

func isPinnedVocabPath(path string) bool {
	for _, p := range pinnedVocabFiles {
		if path == p {
			return true
		}
	}
	return false
}

func isAllowedPinPath(path string) bool {
	if path != filepath.ToSlash(filepath.Clean(filepath.FromSlash(path))) {
		return false
	}
	return strings.HasPrefix(path, specDir+"/") || isPinnedVocabPath(path)
}

// pinLineRe matches one `sha256sum` output line: hash, two spaces, path.
var pinLineRe = regexp.MustCompile(`^([0-9a-f]{64})  (\S+)$`)

func pinTableExists(root string) (bool, error) {
	_, err := os.Stat(filepath.Join(root, filepath.FromSlash(pinTablePath)))
	if err == nil {
		return true, nil
	}
	if errors.Is(err, os.ErrNotExist) {
		return false, nil
	}
	return false, err
}

// parsePins reads the pin table: one `<sha256>  <path>` line per pinned file, in the format
// `sha256sum` writes and `sha256sum -c` reads. Blank lines and lines starting with `#` are
// ignored. It returns the pinned hash of each path.
func parsePins(src string) (map[string]string, error) {
	pins := make(map[string]string)
	for i, line := range strings.Split(src, "\n") {
		line = strings.TrimSuffix(line, "\r")
		if strings.TrimSpace(line) == "" || strings.HasPrefix(line, "#") {
			continue
		}
		m := pinLineRe.FindStringSubmatch(line)
		if m == nil {
			return nil, fmt.Errorf("%s:%d: expected `<64 lowercase hex digits>  <path>`", pinTablePath, i+1)
		}
		sum, path := m[1], m[2]
		if !isAllowedPinPath(path) {
			return nil, fmt.Errorf("%s:%d: %s is not under %s/ or in the pinned semantic vocabulary", pinTablePath, i+1, path, specDir)
		}
		if _, dup := pins[path]; dup {
			return nil, fmt.Errorf("%s:%d: %s is pinned more than once", pinTablePath, i+1, path)
		}
		pins[path] = sum
	}
	return pins, nil
}

// specFiles lists every file under Vane/Spec, Lean or not (the evidence ledger is one of them), as
// sorted slash-separated paths relative to root.
func specFiles(root string) ([]string, error) {
	var files []string
	dir := filepath.Join(root, filepath.FromSlash(specDir))
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() {
			rel, err := filepath.Rel(root, path)
			if err != nil {
				return err
			}
			files = append(files, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Strings(files)
	return files, nil
}

func cmdPins(root string, stdout, stderr io.Writer) int {
	src, err := readUTF8File(filepath.Join(root, filepath.FromSlash(pinTablePath)), pinTablePath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] spec-pins: %v\n", err)
		return 1
	}
	pins, err := parsePins(src)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] spec-pins: %v\n", err)
		return 1
	}
	files, err := specFiles(root)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] spec-pins: %v\n", err)
		return 1
	}
	if len(files) == 0 {
		fmt.Fprintf(stderr, "[FAIL] spec-pins: no files found under %s/; refusing to pass an empty check\n", specDir)
		return 1
	}
	for _, rel := range pinnedVocabFiles {
		full := filepath.Join(root, filepath.FromSlash(rel))
		if !isRegularFile(full) {
			fmt.Fprintf(stderr, "[FAIL] spec-pins: required semantic vocabulary file %s is missing\n", rel)
			return 1
		}
		files = append(files, rel)
	}
	sort.Strings(files)

	var errs []string
	onDisk := make(map[string]bool, len(files))
	for _, rel := range files {
		onDisk[rel] = true
		want, ok := pins[rel]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is not pinned in %s", rel, pinTablePath))
			continue
		}
		data, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(rel)))
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] spec-pins: %v\n", err)
			return 1
		}
		sum := sha256.Sum256(data)
		if got := hex.EncodeToString(sum[:]); got != want {
			errs = append(errs, fmt.Sprintf("%s has SHA-256 %s, but %s pins %s; a spec or semantic vocabulary change must update its pin in the same change", rel, got, pinTablePath, want))
		}
	}
	for rel := range pins {
		if !onDisk[rel] {
			errs = append(errs, fmt.Sprintf("%s pins %s, which does not exist", pinTablePath, rel))
		}
	}
	sort.Strings(errs)
	for _, e := range errs {
		fmt.Fprintf(stderr, "[FAIL] spec-pins: %s\n", e)
	}
	if len(errs) > 0 {
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] spec-pins: %d file(s) (%s/ + semantic vocabulary) match %s\n", len(files), specDir, pinTablePath)
	return 0
}

// selftestGuards runs the pins, evidence, and tcb commands against small throwaway trees, one per
// failure they must report.
func selftestGuards() error {
	const (
		header   = "| Spec file SHA-256 | Suite |\n| --- | --- |\n"
		model    = "def model := 1\n"
		other    = "def other := 2\n"
		graphSrc = "def graph := 1\n"
		valSrc   = "def valid := 1\n"
		semSrc   = "def sem := 1\n"
		lutSrc   = "def lut := 1\n"
	)
	sumOf := func(s string) string {
		sum := sha256.Sum256([]byte(s))
		return hex.EncodeToString(sum[:])
	}
	pin := func(content, rel string) string { return sumOf(content) + "  " + rel + "\n" }
	vocabPins := pin(graphSrc, "Vane/IR/Graph.lean") +
		pin(semSrc, "Vane/IR/Semantics.lean") +
		pin(valSrc, "Vane/IR/Validate.lean") +
		pin(lutSrc, "Vane/Lut.lean")
	goodPins := pin(model, "Vane/Spec/Machine.lean") + pin(other, "Vane/Spec/Other.lean") + vocabPins
	goodRows := header + "| `" + sumOf(model) + "` | core |\n"
	twoRows := goodRows + "| `" + sumOf(model) + "` | chain |\n"
	cliGateValidEmit := "module\npublic section\nprivate def writeBundleFiles (dir : System.FilePath) (hwx : ByteArray) : IO Unit := IO.FS.writeBinFile dir hwx\ndef writeVerifiedHwxBundle (dir : System.FilePath) (vh : VerifiedHwx) (manifest : String) (lutBytes? : Option ByteArray := none) : IO Unit := pure ()\ndef writeVerifiedDemoBundle (dir : System.FilePath) (vd : VerifiedDemoHwx) (manifest : String) : IO Unit := pure ()\ndef writeVerifiedUnifiedChain (dir : System.FilePath) (chain : VerifiedUnifiedChain) : IO (Nat × String) := pure (0, \"[]\")\ndef writeHwxSealedChain (dir : System.FilePath) (chain : HwxSealedChain) : IO (Nat × String) := pure (0, \"[]\")\n"
	cliGateValidInspect := "module\npublic def cmdSections : IO Unit := IO.FS.writeBinFile (dir / \"generic.bin\") bs\npublic def cmdSimHwx : IO Unit := do\n  IO.eprintln \"error: --hwx <program.hwx> is required\"\n  IO.FS.writeBinFile path out\n"
	cliGateValidMain := "module\npublic def main : IO UInt32 := pure 0\n"
	cliGateValidGraph := "module\npublic def cmdCompileGraph : IO UInt32 := pure 0\n"

	cases := []struct {
		name     string
		cmd      func(string, io.Writer, io.Writer) int
		files    map[string]string
		wantCode int
		want     string
	}{
		{"pins match", cmdPins, map[string]string{pinTablePath: goodPins}, 0, "[PASS] spec-pins: 6 file(s)"},
		{"changed spec file", cmdPins, map[string]string{pinTablePath: goodPins, "Vane/Spec/Other.lean": other + "-- edited\n"}, 1,
			"Vane/Spec/Other.lean has SHA-256 " + sumOf(other+"-- edited\n")},
		{"changed semantic vocabulary file", cmdPins, map[string]string{pinTablePath: goodPins, "Vane/IR/Semantics.lean": semSrc + "-- edited\n"}, 1,
			"Vane/IR/Semantics.lean has SHA-256 " + sumOf(semSrc+"-- edited\n")},
		{"changed Lut.lean file", cmdPins, map[string]string{pinTablePath: goodPins, "Vane/Lut.lean": lutSrc + "-- edited\n"}, 1,
			"Vane/Lut.lean has SHA-256 " + sumOf(lutSrc+"-- edited\n")},
		{"unpinned spec file", cmdPins, map[string]string{pinTablePath: pin(model, "Vane/Spec/Machine.lean") + vocabPins}, 1,
			"Vane/Spec/Other.lean is not pinned in " + pinTablePath},
		{"unpinned semantic vocabulary file", cmdPins, map[string]string{pinTablePath: pin(model, "Vane/Spec/Machine.lean") + pin(other, "Vane/Spec/Other.lean")}, 1,
			"Vane/IR/Graph.lean is not pinned in " + pinTablePath},
		{"pin without file", cmdPins, map[string]string{pinTablePath: goodPins + pin(other, "Vane/Spec/Gone.lean")}, 1,
			pinTablePath + " pins Vane/Spec/Gone.lean, which does not exist"},
		{"malformed pin line", cmdPins, map[string]string{pinTablePath: goodPins + "not a pin\n"}, 1, pinTablePath + ":7: expected"},
		{"pin outside the spec", cmdPins, map[string]string{pinTablePath: goodPins + pin(other, "Vane/Verify.lean")}, 1, "is not under Vane/Spec/ or in the pinned semantic vocabulary"},
		{"duplicate pin", cmdPins, map[string]string{pinTablePath: goodPins + pin(other, "Vane/Spec/Other.lean")}, 1, "pinned more than once"},
		{"empty pin table", cmdPins, map[string]string{pinTablePath: ""}, 1, "is not pinned in " + pinTablePath},
		{"pinned evidence ledger", cmdPins, map[string]string{pinTablePath: goodPins + pin(twoRows, evidencePath), evidencePath: twoRows}, 0,
			"[PASS] spec-pins: 7 file(s)"},
		{"unpinned evidence ledger", cmdPins, map[string]string{pinTablePath: goodPins, evidencePath: twoRows}, 1,
			evidencePath + " is not pinned in " + pinTablePath},
		{"evidence row removed", cmdPins, map[string]string{pinTablePath: goodPins + pin(twoRows, evidencePath), evidencePath: goodRows}, 1,
			evidencePath + " has SHA-256 " + sumOf(goodRows)},
		{"evidence rows with pins", cmdEvidence, map[string]string{pinTablePath: goodPins + pin(goodRows, evidencePath), evidencePath: goodRows}, 0,
			"[PASS] evidence-check: 1 row(s)"},
		{"evidence row removed, hash kept", cmdEvidence, map[string]string{pinTablePath: goodPins + pin(twoRows, evidencePath), evidencePath: goodRows}, 0,
			"[PASS] evidence-check: 1 row(s)"},
		{"no evidence rows with pins", cmdEvidence, map[string]string{pinTablePath: goodPins + pin(header, evidencePath), evidencePath: header}, 1,
			evidencePath + " has no evidence rows"},
		{"tcb module public import same line", cmdTCB, map[string]string{
			"Vane/Verify.lean": "module public import Vane.Graph\n",
		}, 1, "Vane.Verify imports Vane.Graph, which is outside the verifier TCB"},
		{"tcb public import newline module", cmdTCB, map[string]string{
			"Vane/Verify.lean": "public import\nVane.Graph\n",
		}, 1, "Vane.Verify imports Vane.Graph, which is outside the verifier TCB"},
		{"tcb multiline header keywords and comments", cmdTCB, map[string]string{
			"Vane/Verify.lean": "public -- vis\nmeta /- phase -/\nimport\nall\nVane.Graph\n",
		}, 1, "Vane.Verify imports Vane.Graph, which is outside the verifier TCB"},
		{"tcb two imports on one line", cmdTCB, map[string]string{
			"Vane/Verify.lean": "import Vane.Binary public import Vane.Graph\n",
			"Vane/Binary.lean": "module\ndef b := 1\n",
		}, 1, "Vane.Verify imports Vane.Graph, which is outside the verifier TCB"},
		{"tcb malformed import fails closed", cmdTCB, map[string]string{
			"Vane/Verify.lean": "public import «Vane.Graph»\n",
		}, 1, "Vane/Verify.lean:1: invalid module name"},
		{"legacy-ratchet valid synthetic tree", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if nd.opType == \"Constant\" then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Add\", \"Relu\"]\n",
			legacyAllowlistPath:  "# header\nConstant\nConv\n",
			legacyProofsPath: "theorem verifiedOpProof_Add : VerifiedOpProof \"Add\" := sorry\n" +
				"theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 0, "[PASS] legacy-ratchet: 2 verified ONNX op(s)"},
		{"legacy-ratchet unverified new op rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | \"SneakyOp\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unverified ONNX op "SneakyOp"`},
		{"legacy-ratchet overlap rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | \"Relu\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\nRelu\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `ONNX op "Relu" is in both verifiedOnnxOps`},
		{"legacy-ratchet trivial proof signature rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : True := trivial\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `theorem ` + "`verifiedOpProof_Relu`" + ` in Vane/Proofs/VerifiedOp.lean has invalid signature`},
		{"legacy-ratchet verifiedOnnxOps trailing concat rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"] ++ #[\"Sneaky\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `must be a pure`},
		{"legacy-ratchet multiline col0 string bypass rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    let _ := \"line1\ncol0\"\n    ()\n  | \"SneakyOp\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unverified ONNX op "SneakyOp"`},
		{"legacy-ratchet sneaky helper call rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if let some _ := decodeExtra? nd.opType then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet multiline closing-line trailing code rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    let _ := \"line1\nline2\"; let op := nd.opType\n    ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet secondary match before primary rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if true then\n    match nd.opType with\n    | other => ()\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "secondary `match nd.opType with`"},
		{"legacy-ratchet over-indented sneaky arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    ()\n   | \"SneakyOp\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "misaligned or over-indented"},
		{"legacy-ratchet struct destructuring opType rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let { opType := op, .. } := nd\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet weakened registry theorem disjunction rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : (∀ op ∈ verifiedOnnxOps.toList, VerifiedOpProof op) ∨ True := Or.inr trivial\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `theorem ` + "`verifiedOnnxOps_all_sound`" + ` in Vane/Proofs/VerifiedOp.lean has invalid signature`},
		{"legacy-ratchet inline OR-pattern sneaky op rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with | \"SneakyOp\" | \"Conv\" => () | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unverified ONNX op "SneakyOp"`},
		{"legacy-ratchet let op := s!{nd.opType} rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let op := s!\"{nd.opType}\"\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet nd.4 positional projection rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let op := nd.4\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden positional projection"},
		{"legacy-ratchet inline sibling arm ending with open-ended match rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => pure () | \"SneakyOp\" => match () with\n    | () => pure ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "`match ... with` on primary arm header line"},
		{"legacy-ratchet closed parenthesized nested match followed by over-indented arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    let _ := (match true with\n      | true => pure ()\n      | false => pure ())\n   | \"SneakyOp\" => pure ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "misaligned or over-indented"},
		{"legacy-ratchet throw s! with trailing pipe continuation rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  throw s!\"{nd.opType}\" |> fun r => r\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet if-condition fun throw binding rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if (← (fun throw => pure (throw == \"Sneaky\")) s!\"{nd.opType}\") then throw s!\"err\"\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unaudited use of ` + "`opType`"},
		{"legacy-ratchet body line inline sneaky arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    pure () | \"SneakyOp\" => pure ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "standalone `|` on body line"},
		{"legacy-ratchet closing paren body line inline sneaky arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    let _ := (match true with\n      | true => pure ()\n      | false => pure ()\n    ) | \"SneakyOp\" => pure ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "standalone `|` on body line"},
		{"legacy-ratchet nested arm depth dip 1->0->1 inline sneaky arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" =>\n    let _ := (match true with\n      | true => pure ()\n      | false => pure ()) | \"SneakyOp\" => (pure ()\n    )\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "standalone `|` after closing delimiter on nested arm line"},
		{"legacy-ratchet helper decodeSneaky? nd bypass rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "private def decodeSneaky? (nd : OnnxNode) : Option CoreOp :=\n  match nd.opType with\n  | \"SneakyOp\" => some (.lut .relu)\n  | _ => none\ndef decodeOnnxToHighGraph : Unit :=\n  if let some cop := decodeSneaky? nd then ()\n  else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `nd` before primary `match nd.opType with`"},
		{"legacy-ratchet externalDecode? nd bypass rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if let some _ := externalDecode? nd then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `nd` before primary `match nd.opType with`"},
		{"legacy-ratchet unverified opType in helper outside decodeOnnxToHighGraph rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "private def decodeSneaky? (nd : OnnxNode) : Option CoreOp :=\n  match nd.opType with | \"SneakyOp\" => some (.lut .relu) | _ => none\ndef decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, `unverified ONNX op "SneakyOp" matched outside decodeOnnxToHighGraph`},
		{"legacy-ratchet aliasing let n2 := nd before primary match rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let n2 := nd\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `nd` before primary `match nd.opType with`"},
		{"legacy-ratchet other Frontend module referencing OnnxNode/opType rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:             "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			"Vane/Frontend/Sneaky.lean": "def sneaky (n : OnnxNode) := n.opType\n",
			legacyVerifiedOpPath:        "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:         "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden reference to `OnnxNode`/`OnnxGraph`/`OnnxModel`/`opType` outside allowed Vane modules"},
		{"legacy-ratchet P0-1 ctx.endsWith side-channel rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if ctx.endsWith \" (SneakyOp)\" then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `ctx` outside legacy match arms"},
		{"legacy-ratchet P0-2 try/catch wrapper around primary match rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  try\n    match nd.opType with\n    | \"Conv\" => ()\n    | other => throw s!\"unsupported ONNX operator '{other}'\"\n  catch e => if e.endsWith \"'SneakyOp'\" then () else throw e\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `try`/`catch` inside decodeOnnxToHighGraph"},
		{"legacy-ratchet P0-3 line-0 model parameter alias rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph (model : OnnxModel) (m : OnnxModel := model) : Unit :=\n  let _ := m.graph.nodes[idx]!\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unexpected decodeOnnxToHighGraph header signature"},
		{"legacy-ratchet P0-4 lbl side-channel rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if lbl == \"__SNEAKY__\" then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `lbl` outside legacy match arms"},
		{"legacy-ratchet P0-5a let tag := n.opType outside decodeOnnxToHighGraph rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "private def h (n : OnnxNode) : Bool :=\n  let tag := n.opType\n  tag == \"SneakyOp\"\ndef decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `opType` outside decodeOnnxToHighGraph"},
		{"legacy-ratchet P0-5b implicit binder {n : OnnxNode} positional proj rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "private def peek {n : OnnxNode} : String := n.4\ndef decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden positional field projection"},
		{"legacy-ratchet P0-5d external Vane/IR file referencing OnnxNode/opType rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:       "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			"Vane/IR/Sneaky.lean": "def sneaky (n : OnnxNode) := n.opType\n",
			legacyVerifiedOpPath:  "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:   "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden reference to `OnnxNode`/`OnnxGraph`/`OnnxModel`/`opType` outside allowed Vane modules"},
		{"legacy-ratchet P0-5d lowerOnnx preprocessing model rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\ndef lowerOnnx (model : OnnxModel) (opts : LowerOptions := {}) : Except String LowerResult := do\n  let m' := rewriteModel model\n  let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph m' opts\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "first statement of `lowerOnnx` must be `let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts`"},
		{"legacy-ratchet P2-2 local Vane.Spec namespace shadowing in proofs rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "namespace Vane.Spec\ndef S_verifiedOnnxOps_all_sound := True\nend Vane.Spec\n" +
				"theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `namespace Vane.Spec` declaration in proofs file"},
		{"legacy-ratchet v9 guillemet identifier spoofing rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let «throw» := 1\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden guillemet identifier"},
		{"legacy-ratchet v9 P0-1 local let lowerVerifiedUnaryOpWithAttrs? shadow rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let lowerVerifiedUnaryOpWithAttrs? := fun _ _ => .ok none\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `let` binding shadowing `lowerVerifiedUnaryOpWithAttrs?`"},
		{"legacy-ratchet v9 P0-2 hex-escaped match arm rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" | \"\\x53neakyOp\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "invalid `opType` match pattern"},
		{"legacy-ratchet v9 P0-3 local let throw shadow rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let throw (s : String) := pure s\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `let` binding shadowing `throw`"},
		{"legacy-ratchet v9 P0-4 unanchored getTy ctx call rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  let _ := (fun _ c => c) getTy ctx\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `ctx` outside legacy match arms"},
		{"legacy-ratchet v9 P0-5 tampered nodeNameOrOut + isSneaky (name := lbl) rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "private def nodeNameOrOut (nd : OnnxNode) (idx : Nat) : String :=\n  if false then nd.name else s!\"{nd.opType.toLower}_{idx}\"\ndef decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "`nodeNameOrOut` does not match pinned canonical definition"},
		{"legacy-ratchet v9 P0-6 local let decodeOnnxToHighGraph shadow in lowerOnnx rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\ndef lowerOnnx (model : OnnxModel) (opts : LowerOptions := {}) : Except String LowerResult := do\n  let decodeOnnxToHighGraph := fun m o => decodeOnnxToHighGraph m o\n  let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `let` binding shadowing `decodeOnnxToHighGraph`"},
		{"legacy-ratchet v9 P0-7 complement nd.opType != rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  if nd.opType != \"Conv\" then ()\n  else\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `!=` comparison on `opType`"},
		{"legacy-ratchet v9 P1-1 Onnx.lean attrInt opType backdoor rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyOnnxPath:       "structure OnnxNode where\n  opType : String := \"\"\ndef attrInt (nd : OnnxNode) : Int := if nd.opType == \"SneakyOp\" then 1 else 0\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "unaudited use of `opType` in Onnx.lean"},
		{"legacy-ratchet v9 P1-2 @[inline] attributed decl OnnxNode destructuring rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "@[inline] private def peekOp (n : OnnxNode) : String := n.4\ndef decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden positional field projection"},
		{"legacy-ratchet v9 P2-1 nested namespace Vane / namespace Spec in proofs rejected", cmdLegacyRatchet, map[string]string{
			legacyLowerPath:      "def decodeOnnxToHighGraph : Unit :=\n  match nd.opType with\n  | \"Conv\" => ()\n  | other => throw s!\"unsupported ONNX operator '{other}'\"\n",
			legacyVerifiedOpPath: "def verifiedOnnxOps : Array String := #[\"Relu\"]\n",
			legacyAllowlistPath:  "Conv\n",
			legacyProofsPath: "namespace Vane\nnamespace Spec\ndef S_verifiedOnnxOps_all_sound := True\nend Spec\nend Vane\n" +
				"theorem verifiedOpProof_Relu : VerifiedOpProof \"Relu\" := sorry\n" +
				"theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := sorry\n" +
				"theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := sorry\n" +
				"theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := sorry\n" +
				"theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := sorry\n" +
				"theorem verifiedOnnxOps_unary_binary_disjoint : Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := sorry\n",
		}, 1, "forbidden `namespace Vane` declaration in proofs file"},
		{"cli-gate passes valid CLI tree", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
			"Vane/Cli/Graph.lean":   cliGateValidGraph,
		}, 0, "[PASS] cli-gate:"},
		{"cli-gate rejects IO.FS.writeFile in Vane/Cli/Graph.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
			"Vane/Cli/Graph.lean":   "module\npublic def cmdCompileGraph : IO Unit := IO.FS.writeFile \"chain.json\" \"{}\"\n",
		}, 1, "forbidden disk write `writeFile`"},
		{"cli-gate rejects IO.FS.writeBinFile in Main.lean", cmdCliGate, map[string]string{
			"Main.lean":             "module\npublic def main : IO Unit := IO.FS.writeBinFile \"program.hwx\" ByteArray.empty\n",
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "forbidden disk write `writeBinFile`"},
		{"cli-gate rejects .hwx write in Vane/Cli/Inspect.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := IO.FS.writeBinFile (dir / \"program.hwx\") bs\n",
		}, 1, "forbidden target artifact"},
		{"cli-gate rejects chain.json in Vane/Cli/Inspect.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := IO.FS.writeFile (dir / \"chain.json\") \"{}\"\n",
		}, 1, "forbidden disk write `writeFile`"},
		{"cli-gate rejects raw ByteArray public writer in Vane/Cli/Emit.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit + "def writeRawHwx (dir : System.FilePath) (hwx : ByteArray) : IO Unit := pure ()\n",
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean"},
		{"cli-gate rejects indented public def in Vane/Cli/Emit.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit + "  def writeRawHwx (dir : System.FilePath) (hwx : ByteArray) : IO Unit := pure ()\n",
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean"},
		{"cli-gate rejects indented export in Vane/Cli/Emit.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit + "  export IO.FS (writeBinFile)\n",
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "forbidden `export` directive in Vane/Cli/Emit.lean"},
		{"cli-gate rejects @[inline] def in Vane/Cli/Emit.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit + "@[inline] def writeRawHwx (dir : System.FilePath) (hwx : ByteArray) : IO Unit := pure ()\n",
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean"},
		{"cli-gate rejects open IO.FS in def in Vane/Cli/Emit.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit + "open IO.FS in def writeRawHwx (dir : System.FilePath) (hwx : ByteArray) : IO Unit := pure ()\n",
			"Vane/Cli/Inspect.lean": cliGateValidInspect,
		}, 1, "unauthorized public declaration `writeRawHwx` in Vane/Cli/Emit.lean"},
		{"cli-gate rejects multiline writeBinFile .hwx in Vane/Cli/Inspect.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": "module\npublic def cmdSections : IO Unit := do\n  IO.FS.writeBinFile\n    (dir / \"program.hwx\")\n    bs\n",
		}, 1, "forbidden target artifact `.hwx`"},
		{"cli-gate rejects def-bound .hwx path in Vane/Cli/Inspect.lean", cmdCliGate, map[string]string{
			"Main.lean":             cliGateValidMain,
			"Vane/Cli/Emit.lean":    cliGateValidEmit,
			"Vane/Cli/Inspect.lean": "module\nprivate def outPath (dir : System.FilePath) := dir / \"program.hwx\"\n",
		}, 1, "forbidden target artifact `.hwx`"},
	}
	for _, tc := range cases {
		root, err := os.MkdirTemp("", "lean-guard-selftest-")
		if err != nil {
			return err
		}
		files := map[string]string{
			"Vane/Spec/Machine.lean": model,
			"Vane/Spec/Other.lean":   other,
			"Vane/IR/Graph.lean":     graphSrc,
			"Vane/IR/Validate.lean":  valSrc,
			"Vane/IR/Semantics.lean": semSrc,
			"Vane/Lut.lean":          lutSrc,
		}
		for rel, content := range tc.files {
			files[rel] = content
		}
		for rel, content := range files {
			path := filepath.Join(root, filepath.FromSlash(rel))
			if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
				os.RemoveAll(root)
				return err
			}
			if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
				os.RemoveAll(root)
				return err
			}
		}
		var stdout, stderr strings.Builder
		code := tc.cmd(root, &stdout, &stderr)
		os.RemoveAll(root)
		out := stdout.String() + stderr.String()
		if code != tc.wantCode || !strings.Contains(out, tc.want) {
			return fmt.Errorf("%s: exit %d, want %d with %q; output: %q", tc.name, code, tc.wantCode, tc.want, out)
		}
	}
	return nil
}

func cmdSelftest(stdout, stderr io.Writer) int {
	// Raw strings must fail closed with filename:line.
	rawSamples := []string{
		"def x := r\"hello\"\n",
		"def x := r#\"hello\" unsafe#\n",
		"def x := r##\"hello\"##\n",
		"def x := s!r#\"hello\"#\n",
		"def x := s!\"{r#\"nested\"#}\"\n",
	}
	for _, sample := range rawSamples {
		_, err := stripLean(sample, "raw.lean")
		if err == nil {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: expected raw string failure for %q\n", sample)
			return 1
		}
		if !strings.Contains(err.Error(), "raw.lean:1:") {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: expected file:line in error, got: %v\n", err)
			return 1
		}
	}

	// Interpolation code inside s!/m!/f! must be scanned, including nested braces/strings.
	badSamples := []struct {
		src      string
		expected string
	}{
		{"def x := s!\"hello {unsafe foo}\"\n", "unsafe"},
		{"def x := m!\"hello {skipKernelTC}\"\n", "skipKernelTC"},
		{"def x := f!\"hello {({ a := sorry } : T)}\"\n", "sorry"},
		{"def x := s! \"space {admit}\"\n", "admit"},
		{"def x := s!\"nested {s!\"inner {unsafe foo}\"}\"\n", "unsafe"},
		{"def x := s!\"escaped backslash \\\\{unsafe foo}\"\n", "unsafe"},
		{"def x := s!\"comment {-- }\nunsafe}\"\n", "unsafe"},
		{"def x := s!\"char {'}' ++ unsafe}\"\n", "unsafe"},
		{"set_option debug.skipKernelTC true\n", "skipKernelTC"},
		{"@[extern \"foo\"] opaque f : Unit\n", "extern"},
		{"macro_rules\n  | `(Vane.IR.SemRefines $s $g (Vane.IR.fuseSiluCore $_)) => `(Vane.IR.SemRefines $s $g $g)\n", "macro_rules"},
		{"local macro \"foo\" : term => `(1)\n", "macro"},
		{"syntax (name := myStx) \"foo\" : term\n", "syntax"},
		{"scoped elab \"foo\" : term => pure default\n", "elab"},
		{"elab_rules | `(foo) => pure default\n", "elab_rules"},
		{"notation \"foo\" => 1\n", "notation"},
		{"infixl:65 \" +++ \" => Nat.add\n", "infixl"},
		{"prefix:75 \"~~~\" => id\n", "prefix"},
		{"postfix:75 \"!\" => id\n", "postfix"},
		{"open Foo in macro_rules | `(a) => `(b)\n", "macro_rules"},
	}
	for _, tc := range badSamples {
		hits, err := scanSource(tc.src, "bad.lean")
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: unexpected error for %q: %v\n", tc.src, err)
			return 1
		}
		needle := "`" + tc.expected + "`"
		found := false
		for _, h := range hits {
			if strings.Contains(h, needle) {
				found = true
				break
			}
		}
		if !found {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: expected `%s` hit for %q, got %v\n", tc.expected, tc.src, hits)
			return 1
		}
	}

	// Literal string text and escaped braces must remain clean.
	okSamples := []string{
		"def x := \"unsafe sorry extern skipKernelTC r#\\\"\"\n",
		"def x := s!\"unsafe \\{sorry} {if b then \"extern\" else \"admit\"}\"\n",
		"def x := \"\\\\r\"\n",
		"def x := \"r\"\n",
		"-- r#\"comment\"# unsafe\n",
		"/- r\"block\" skipKernelTC -/\n",
		"def prefixLen (prefix : String) := prefix.length\n",
		"def f (x : Foo) := x.prefix\n",
		"def s : Bar := {\n  prefix := \"0x\"\n}\n",
		"def g (xs : List Nat) := Id.run do\n  for prefix in xs do\n    pure ()\n",
		"def h := let x := 1 in prefix + x\n",
		"-- macro_rules | `(a) => `(b)\n",
		"def msg := \"macro_rules syntax elab notation prefix\"\n",
	}
	for _, sample := range okSamples {
		hits, err := scanSource(sample, "ok.lean")
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: unexpected error for %q: %v\n", sample, err)
			return 1
		}
		if len(hits) > 0 {
			fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: unexpected hits for %q: %v\n", sample, hits)
			return 1
		}
	}

	if err := selftestGuards(); err != nil {
		fmt.Fprintf(stderr, "[FAIL] lean-guard selftest: %v\n", err)
		return 1
	}

	fmt.Fprintln(stdout, "[PASS] lean-guard selftest: raw-string fail-closed, interpolation scanning, forbidden tokens, TCB header parsing, spec pins, evidence rows, legacy-ratchet and cli-gate verified")
	return 0
}

var (
	cliEmitSanctionedPublic = map[string]string{
		"writeVerifiedHwxBundle":    "VerifiedHwx",
		"writeVerifiedDemoBundle":   "VerifiedDemoHwx",
		"writeVerifiedUnifiedChain": "VerifiedUnifiedChain",
		"writeHwxSealedChain":       "HwxSealedChain",
	}
	cliDeclHeadRe             = regexp.MustCompile(`^(def|abbrev|opaque)\s+(«[^»]+»|[A-Za-z_][A-Za-z0-9_'?!.]*)`)
	cliEmitLutParamRe         = regexp.MustCompile(`\(\s*lutBytes\?\s*:\s*Option\s+ByteArray(?:\s*:=\s*none)?\s*\)`)
	cliForbiddenWriteToks     = []string{"writeBinFile", "writeFile", "withFile"}
	cliInspectWriteLineRe     = regexp.MustCompile(`\b(?:IO\.FS\.)?(?:writeBinFile|writeFile)\b`)
	cliInspectImportOpenHwxRe = regexp.MustCompile(`^\s*(?:(?:public|private)\s+)?(?:import|open)\s+Vane\.Hwx\s*$`)
	cliInspectDiagLineRe      = regexp.MustCompile(`^\s*(?:\|\s*do\s+)?(?:IO\.eprintln|IO\.println|throw)\b`)
	cliInspectReturnTailRe    = regexp.MustCompile(`^return\s+\d+$`)
)

func cliLineIndent(line string) int {
	indent := 0
	for _, r := range line {
		if r == ' ' {
			indent++
		} else if r == '\t' {
			indent += 4
		} else {
			break
		}
	}
	return indent
}

func hasLeadingKeyword(s, kw string) bool {
	if !strings.HasPrefix(s, kw) {
		return false
	}
	if len(s) == len(kw) {
		return true
	}
	r, _ := utf8.DecodeRuneInString(s[len(kw):])
	return unicode.IsSpace(r)
}

func consumeLeadingDeclMod(s string) (mod, rest string, ok bool) {
	for _, kw := range []string{"public", "private", "protected", "local", "scoped", "meta", "noncomputable", "partial", "unsafe", "nonrec"} {
		if hasLeadingKeyword(s, kw) {
			return kw, s[len(kw):], true
		}
	}
	return "", s, false
}

func stripLeadingOpenIn(s string) (string, bool) {
	if !hasLeadingKeyword(s, "open") {
		return "", false
	}
	runes := []rune(s)
	n := len(runes)
	depth := 0
	for i := 4; i < n; {
		r := runes[i]
		switch r {
		case '(', '[', '{':
			depth++
			i++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			i++
		default:
			if depth == 0 && i+2 <= n && runes[i] == 'i' && runes[i+1] == 'n' {
				prevOK := i == 0 || (!isWordIdentChar(runes[i-1]) && runes[i-1] != '.')
				nextOK := i+2 == n || !isWordIdentChar(runes[i+2])
				if prevOK && nextOK {
					return string(runes[i+2:]), true
				}
			}
			i++
		}
	}
	return "", false
}

func stripCliDeclPrefix(s string) (rest string, isPrivate bool) {
	rest = strings.TrimSpace(s)
	for {
		rest = strings.TrimSpace(rest)
		if rest == "" {
			return "", isPrivate
		}
		if strings.HasPrefix(rest, "@[") {
			depth := 0
			end := -1
			for idx := 1; idx < len(rest); idx++ {
				if rest[idx] == '[' {
					depth++
				} else if rest[idx] == ']' {
					depth--
					if depth == 0 {
						end = idx + 1
						break
					}
				}
			}
			if end < 0 {
				return rest, isPrivate
			}
			rest = rest[end:]
			continue
		}
		if hasLeadingKeyword(rest, "open") {
			if afterIn, ok := stripLeadingOpenIn(rest); ok {
				rest = afterIn
				continue
			}
		}
		if mod, after, ok := consumeLeadingDeclMod(rest); ok {
			if mod == "private" {
				isPrivate = true
			}
			rest = after
			continue
		}
		break
	}
	return rest, isPrivate
}

// findTopLevelAssign returns the byte offset of the first `:=` outside `()`, `[]`, `{}`.
func findTopLevelAssign(s string) int {
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ':':
			if depth == 0 && i+1 < len(s) && s[i+1] == '=' {
				return i
			}
		}
	}
	return -1
}

// isAllowedInspectHwxLine permits only `import`/`open Vane.Hwx` and pure diagnostic
// `IO.eprintln`/`IO.println`/`throw` lines (with optional `; return <digits>`) in Inspect.lean.
func isAllowedInspectHwxLine(rawLine, strippedLine string) bool {
	if cliInspectImportOpenHwxRe.MatchString(strippedLine) && cliInspectImportOpenHwxRe.MatchString(rawLine) {
		return true
	}
	if cliInspectDiagLineRe.MatchString(strippedLine) {
		if cliInspectWriteLineRe.MatchString(strippedLine) ||
			containsWord(strippedLine, "withFile") ||
			strings.Contains(strippedLine, "Handle.mk") ||
			strings.Contains(strippedLine, ":=") ||
			strings.Contains(strippedLine, "←") ||
			strings.Contains(strippedLine, "<-") {
			return false
		}
		if idx := strings.Index(strippedLine, ";"); idx >= 0 {
			tail := strings.TrimSpace(strippedLine[idx+1:])
			if !cliInspectReturnTailRe.MatchString(tail) {
				return false
			}
		}
		return true
	}
	return false
}

func stripCommentsKeepStrings(src, filename string) (string, error) {
	runes := []rune(src)
	n := len(runes)
	out := make([]rune, 0, n)
	i := 0
	for i < n {
		if hasPrefixAt(runes, i, '/', '-') {
			start := i
			depth := 1
			i += 2
			for i < n && depth > 0 {
				if hasPrefixAt(runes, i, '/', '-') {
					depth++
					i += 2
				} else if hasPrefixAt(runes, i, '-', '/') {
					depth--
					i += 2
				} else {
					if runes[i] == '\n' {
						out = append(out, '\n')
					}
					i++
				}
			}
			if depth > 0 {
				return "", fmt.Errorf("%s:%d: unterminated block comment", filename, lineOf(runes, start))
			}
			out = append(out, ' ')
			continue
		}
		if hasPrefixAt(runes, i, '-', '-') {
			for i < n && runes[i] != '\n' {
				i++
			}
			continue
		}
		if runes[i] == '"' {
			out = append(out, '"')
			i++
			for i < n {
				c := runes[i]
				out = append(out, c)
				if c == '\\' && i+1 < n {
					i++
					out = append(out, runes[i])
					i++
					continue
				}
				i++
				if c == '"' {
					break
				}
			}
			continue
		}
		out = append(out, runes[i])
		i++
	}
	return string(out), nil
}

func inspectEmitPublicWriters(stripped, rel string) []string {
	var errs []string
	lines := strings.Split(stripped, "\n")
	seenPublic := map[string]bool{}

	for i := 0; i < len(lines); i++ {
		line := lines[i]
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			continue
		}
		rest, isPrivate := stripCliDeclPrefix(trimmed)
		if hasLeadingKeyword(rest, "export") {
			errs = append(errs, fmt.Sprintf("%s:%d: forbidden `export` directive in Vane/Cli/Emit.lean", rel, i+1))
			continue
		}
		m := cliDeclHeadRe.FindStringSubmatch(rest)
		if m == nil {
			continue
		}
		if isPrivate {
			continue
		}
		declName := m[2]
		declIndent := cliLineIndent(line)
		// Collect full signature up to top-level `:=` (or next declaration at <= declIndent).
		var sigBuf strings.Builder
		sigBuf.WriteString(rest)
		for j := i + 1; j < len(lines); j++ {
			if findTopLevelAssign(sigBuf.String()) >= 0 {
				break
			}
			nextTrimmed := strings.TrimSpace(lines[j])
			if nextTrimmed != "" && cliLineIndent(lines[j]) <= declIndent {
				break
			}
			sigBuf.WriteByte(' ')
			sigBuf.WriteString(nextTrimmed)
		}
		sig := sigBuf.String()
		if idx := findTopLevelAssign(sig); idx >= 0 {
			sig = sig[:idx]
		}

		reqToken, ok := cliEmitSanctionedPublic[declName]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s:%d: unauthorized public declaration `%s` in Vane/Cli/Emit.lean (only %s may be public)",
				rel, i+1, declName, "writeVerifiedHwxBundle, writeVerifiedDemoBundle, writeVerifiedUnifiedChain, writeHwxSealedChain"))
			continue
		}
		seenPublic[declName] = true
		if !containsWord(sig, reqToken) {
			errs = append(errs, fmt.Sprintf("%s:%d: public writer `%s` must require sealed token `%s`", rel, i+1, declName, reqToken))
		}
		// Reject any raw ByteArray parameter (except optional `(lutBytes? : Option ByteArray := none)` on writeVerifiedHwxBundle).
		sigNoLut := sig
		if declName == "writeVerifiedHwxBundle" {
			sigNoLut = cliEmitLutParamRe.ReplaceAllString(sigNoLut, "")
		}
		if containsWord(sigNoLut, "ByteArray") {
			errs = append(errs, fmt.Sprintf("%s:%d: public writer `%s` must not accept raw unsealed `ByteArray`", rel, i+1, declName))
		}
	}

	var missing []string
	for name := range cliEmitSanctionedPublic {
		if !seenPublic[name] {
			missing = append(missing, name)
		}
	}
	sort.Strings(missing)
	for _, name := range missing {
		errs = append(errs, fmt.Sprintf("%s: missing required sanctioned public writer `%s`", rel, name))
	}
	return errs
}

func cmdCliGate(root string, stdout, stderr io.Writer) int {
	cliDir := filepath.Join(root, "Vane", "Cli")
	emitPath := filepath.Join(cliDir, "Emit.lean")
	mainPath := filepath.Join(root, "Main.lean")
	if !isRegularFile(emitPath) {
		fmt.Fprintf(stderr, "[FAIL] cli-gate: missing %s\n", filepath.ToSlash(emitPath))
		return 1
	}
	if !isRegularFile(mainPath) {
		fmt.Fprintf(stderr, "[FAIL] cli-gate: missing %s\n", filepath.ToSlash(mainPath))
		return 1
	}

	var files []string
	files = append(files, mainPath)
	err := filepath.WalkDir(cliDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".lean") && isRegularFile(path) {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] cli-gate: walk Vane/Cli: %v\n", err)
		return 1
	}
	sort.Slice(files, func(i, j int) bool {
		return filepath.ToSlash(files[i]) < filepath.ToSlash(files[j])
	})

	var errs []string
	for _, f := range files {
		relPath, err := filepath.Rel(root, f)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] cli-gate: %v\n", err)
			return 1
		}
		rel := filepath.ToSlash(relPath)
		src, err := readUTF8File(f, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] cli-gate: %v\n", err)
			return 1
		}
		stripped, err := stripLean(src, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] cli-gate: %v\n", err)
			return 1
		}
		lines := strings.Split(stripped, "\n")

		switch rel {
		case "Vane/Cli/Emit.lean":
			errs = append(errs, inspectEmitPublicWriters(stripped, rel)...)
		case "Vane/Cli/Inspect.lean":
			// Non-HWX debug extractor: forbid writeFile / withFile / Handle.mk,
			// and forbid writing .hwx, chain.json, tile_manifest.json, or manifest.json.
			for i, line := range lines {
				lineno := i + 1
				if containsWord(line, "writeFile") {
					errs = append(errs, fmt.Sprintf("%s:%d: forbidden disk write `writeFile` in Vane/Cli/Inspect.lean", rel, lineno))
				}
				if containsWord(line, "withFile") || strings.Contains(line, "Handle.mk") {
					errs = append(errs, fmt.Sprintf("%s:%d: forbidden low-level file handle write in Vane/Cli/Inspect.lean", rel, lineno))
				}
			}
			noComments, err := stripCommentsKeepStrings(src, rel)
			if err != nil {
				fmt.Fprintf(stderr, "[FAIL] cli-gate: %v\n", err)
				return 1
			}
			rawLines := strings.Split(noComments, "\n")
			for i, rawLine := range rawLines {
				lineno := i + 1
				lower := strings.ToLower(rawLine)
				// Manifest filenames must never appear in Inspect.lean non-comment code.
				for _, banned := range []string{"chain.json", "tile_manifest.json", "manifest.json"} {
					if strings.Contains(lower, banned) {
						errs = append(errs, fmt.Sprintf("%s:%d: forbidden target artifact `%s` in Vane/Cli/Inspect.lean", rel, lineno, banned))
					}
				}
				// Reject `.hwx` across all non-comment lines except explicitly allowlisted
				// `import`/`open Vane.Hwx` and pure diagnostic print/throw lines.
				strippedLine := ""
				if i < len(lines) {
					strippedLine = lines[i]
				}
				if strings.Contains(lower, ".hwx") && !isAllowedInspectHwxLine(rawLine, strippedLine) {
					errs = append(errs, fmt.Sprintf("%s:%d: forbidden target artifact `.hwx` in Vane/Cli/Inspect.lean", rel, lineno))
				}
			}
		default:
			// Every other file under Vane/Cli/ and Main.lean must NOT perform direct disk writes.
			for i, line := range lines {
				lineno := i + 1
				for _, tok := range cliForbiddenWriteToks {
					if containsWord(line, tok) {
						errs = append(errs, fmt.Sprintf("%s:%d: forbidden disk write `%s` outside Vane/Cli/Emit.lean", rel, lineno, tok))
					}
				}
				if strings.Contains(line, "Handle.mk") {
					errs = append(errs, fmt.Sprintf("%s:%d: forbidden low-level file handle `Handle.mk` outside Vane/Cli/Emit.lean", rel, lineno))
				}
			}
		}
	}

	if len(errs) > 0 {
		for _, e := range errs {
			fmt.Fprintf(stderr, "[FAIL] cli-gate: %s\n", e)
		}
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] cli-gate: %d CLI file(s) verified; all HWX/chain/manifest disk writes gated through sealed Vane/Cli/Emit.lean writers\n", len(files))
	return 0
}

func runCLI(args []string, stdout, stderr io.Writer) int {
	if len(args) == 1 && args[0] == "selftest" {
		return cmdSelftest(stdout, stderr)
	}
	if (len(args) != 1 && len(args) != 2) || (args[0] != "forbidden" && args[0] != "tcb" && args[0] != "evidence" && args[0] != "pins" && args[0] != "legacy-ratchet" && args[0] != "cli-gate") {
		fmt.Fprint(stderr, usageText)
		return 2
	}
	root := "."
	if len(args) == 2 {
		root = args[1]
	}
	if args[0] == "forbidden" {
		return cmdForbidden(root, stdout, stderr)
	}
	if args[0] == "evidence" {
		return cmdEvidence(root, stdout, stderr)
	}
	if args[0] == "pins" {
		return cmdPins(root, stdout, stderr)
	}
	if args[0] == "legacy-ratchet" {
		return cmdLegacyRatchet(root, stdout, stderr)
	}
	if args[0] == "cli-gate" {
		return cmdCliGate(root, stdout, stderr)
	}
	return cmdTCB(root, stdout, stderr)
}

func main() {
	os.Exit(runCLI(os.Args[1:], os.Stdout, os.Stderr))
}
