package main

import (
	"fmt"
	"io"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"unicode"
)

const (
	legacyLowerPath      = "Vane/Frontend/Lower.lean"
	legacyVerifiedOpPath = "Vane/Frontend/VerifiedOp.lean"
	legacyAllowlistPath  = "Vane/Frontend/legacy-onnx-ops.txt"
	legacyProofsPath     = "Vane/Proofs/VerifiedOp.lean"
)

var (
	onnxOpIdentRe          = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	quotedStrRe            = regexp.MustCompile(`"([^"\\]*)"`)
	opTypeCmpFwdMaskRe     = regexp.MustCompile(`\bnd\.opType\s*(?:==|!=)\s*"([^"]*)"`)
	opTypeCmpRevMaskRe     = regexp.MustCompile(`"([^"]*)"\s*(?:==|!=)\s*nd\.opType\b`)
	verifiedDefRe          = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOps\b`)
	decodeFnDefRe          = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+decodeOnnxToHighGraph\b`)
	topLevelDeclRe         = regexp.MustCompile(`^(?:(?:private|protected|public|noncomputable|partial|unsafe|scoped|local)\s+)*(?:(?:def|theorem|structure|inductive|abbrev|class|instance|namespace)\s+[A-Za-z_«]|end(?:\s|$))`)
	topLevelTheoremRe      = regexp.MustCompile(`^(?:(?:public|private|protected|noncomputable|meta|local|scoped)\s+)*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b`)
	matchOpTypeStartRe     = regexp.MustCompile(`\bmatch\s+nd\.opType\s+with\b`)
	openEndedMatchWithRe   = regexp.MustCompile(`\bmatch\b.*\bwith\s*$`)
	anyMatchWithRe         = regexp.MustCompile(`\bmatch\b.*\bwith\b`)
	catchAllUnsupportedRe  = regexp.MustCompile(`^throw\s+s!"[^"]*unsupported ONNX operator[^"]*"$`)
	allowedNdOpTypeRe      = regexp.MustCompile(`\b(lowerVerifiedUnaryOp\?|lowerVerifiedBinaryOp\?|decodeCompareNodeIR|decodeLogicBinaryNodeIR)\s+nd\.opType\b`)
	allowedThrowFormatRe   = regexp.MustCompile(`^\s*(?:\|\s+)?(?:if\s+.+\s+then\s+)?(throw\s+s!")`)
	rawOpTypeWordRe        = regexp.MustCompile(`\bopType\b`)
	ndPositionalProjRe     = regexp.MustCompile(`\bnd\.\d+\b`)
	ndAnonDestructRe       = regexp.MustCompile(`⟨[^⟩]*⟩\s*:=\s*nd\b`)
	ndCtorDestructRe       = regexp.MustCompile(`\bOnnxNode\.mk\b[^:=]*:=\s*nd\b`)
	ndMatchDestructRe      = regexp.MustCompile(`\bmatch\s+nd\s+with\b`)
	sigAllSoundFrozenRe    = regexp.MustCompile(`^: (?:Vane\.Spec\.)?S_verifiedOnnxOps_all_sound$`)
	sigAllSoundExplicitRe  = regexp.MustCompile(`^: ∀ ([A-Za-z_][A-Za-z0-9_']*) ∈ (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList, (?:Vane\.Spec\.)?VerifiedOpProof ([A-Za-z_][A-Za-z0-9_']*)$`)
	sigCompleteUnaryFrozen = regexp.MustCompile(`^: (?:Vane\.Spec\.)?S_verifiedOnnxOps_complete_unary$`)
	sigCompleteUnaryBind   = regexp.MustCompile(`^\(([A-Za-z_][A-Za-z0-9_']*) : String\) \(([A-Za-z_][A-Za-z0-9_']*) : (?:Vane\.IR\.)?CoreOp\) \([A-Za-z_][A-Za-z0-9_']* : (?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedUnaryOp\? ([A-Za-z_][A-Za-z0-9_']*) = some ([A-Za-z_][A-Za-z0-9_']*)\) : ([A-Za-z_][A-Za-z0-9_']*) ∈ (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList$`)
	sigCompleteUnaryForall = regexp.MustCompile(`^: ∀ \(?([A-Za-z_][A-Za-z0-9_']*)(?: : String)?\)? \(?([A-Za-z_][A-Za-z0-9_']*)(?: : (?:Vane\.IR\.)?CoreOp)?\)?, (?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedUnaryOp\? ([A-Za-z_][A-Za-z0-9_']*) = some ([A-Za-z_][A-Za-z0-9_']*) → ([A-Za-z_][A-Za-z0-9_']*) ∈ (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList$`)
	sigCompleteBinFrozen   = regexp.MustCompile(`^: (?:Vane\.Spec\.)?S_verifiedOnnxOps_complete_binary$`)
	sigCompleteBinBind     = regexp.MustCompile(`^\(([A-Za-z_][A-Za-z0-9_']*) : String\) \(([A-Za-z_][A-Za-z0-9_']*) : (?:Vane\.IR\.)?ElemBinaryOp\) \([A-Za-z_][A-Za-z0-9_']* : (?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedBinaryOp\? ([A-Za-z_][A-Za-z0-9_']*) = some ([A-Za-z_][A-Za-z0-9_']*)\) : ([A-Za-z_][A-Za-z0-9_']*) ∈ (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList$`)
	sigCompleteBinForall   = regexp.MustCompile(`^: ∀ \(?([A-Za-z_][A-Za-z0-9_']*)(?: : String)?\)? \(?([A-Za-z_][A-Za-z0-9_']*)(?: : (?:Vane\.IR\.)?ElemBinaryOp)?\)?, (?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedBinaryOp\? ([A-Za-z_][A-Za-z0-9_']*) = some ([A-Za-z_][A-Za-z0-9_']*) → ([A-Za-z_][A-Za-z0-9_']*) ∈ (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList$`)
	sigNodupFrozenRe       = regexp.MustCompile(`^: (?:Vane\.Spec\.)?S_verifiedOnnxOps_nodup$`)
	sigNodupExplicitRe     = regexp.MustCompile(`^: (?:Vane\.Frontend\.VerifiedOp\.)?verifiedOnnxOps\.toList\.Nodup$`)
	sigDisjointFrozenRe    = regexp.MustCompile(`^: (?:Vane\.Spec\.)?S_verifiedOnnxOps_unary_binary_disjoint$`)
	sigDisjointBindersRe   = regexp.MustCompile(`^\(([A-Za-z_][A-Za-z0-9_']*) : String\) : ¬ \(\((?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedUnaryOp\? ([A-Za-z_][A-Za-z0-9_']*)\)\.isSome ∧ \((?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedBinaryOp\? ([A-Za-z_][A-Za-z0-9_']*)\)\.isSome\)$`)
	sigDisjointForallRe    = regexp.MustCompile(`^: ∀ \(?([A-Za-z_][A-Za-z0-9_']*)(?: : String)?\)?, ¬ \(\((?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedUnaryOp\? ([A-Za-z_][A-Za-z0-9_']*)\)\.isSome ∧ \((?:Vane\.Frontend\.VerifiedOp\.)?lowerVerifiedBinaryOp\? ([A-Za-z_][A-Za-z0-9_']*)\)\.isSome\)$`)
)

// leanLexed holds two equal-length, column-aligned views of comment-stripped Lean source:
//   - rawLines:      comments blanked to spaces (newlines preserved), string/char literals intact
//   - maskLines:     comments AND plain string/char interiors blanked to spaces (same rune width,
//     newlines and `{...}` interpolation code preserved)
//   - startInStr[i]: true iff line i begins inside an open multi-line string literal
//   - closeStrRune[i]: rune column on line i where the open multi-line string from line start
//     closes (or -1 if line i does not begin in a string or does not close that string).
type leanLexed struct {
	rawLines     []string
	maskLines    []string
	startInStr   []bool
	closeStrRune []int
}

// lexLeanDual performs a single-pass interpolation-aware lex producing equal-width
// string-preserving and character-level string-masked buffers. Raw strings and
// unterminated comments, strings, or interpolations fail closed.
func lexLeanDual(src, filename string) (*leanLexed, error) {
	runes := []rune(src)
	n := len(runes)
	keep := make([]rune, 0, n)
	mask := make([]rune, 0, n)
	startInStr := []bool{false}
	closeStrRune := []int{-1}
	curLine := 0
	lineStartOutIdx := 0

	nextLine := func(inStr bool) {
		curLine++
		lineStartOutIdx = len(mask)
		startInStr = append(startInStr, inStr)
		closeStrRune = append(closeStrRune, -1)
	}

	var scanCodeDual func(i int, stopOnRbrace bool, strDepth int) (int, error)
	var scanStrDual func(i int, interpolated bool, strDepth int) (int, error)

	scanStrDual = func(i int, interpolated bool, strDepth int) (int, error) {
		start := i
		openLine := curLine
		keep = append(keep, '"')
		mask = append(mask, '"')
		i++ // consume opening '"'
		for i < n {
			c := runes[i]
			if c == '"' {
				closeCol := len(mask) - lineStartOutIdx
				keep = append(keep, '"')
				mask = append(mask, '"')
				if strDepth == 0 && curLine > openLine && startInStr[curLine] && closeStrRune[curLine] < 0 {
					closeStrRune[curLine] = closeCol
				}
				return i + 1, nil
			}
			if c == '\\' {
				if i+1 >= n {
					return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
				}
				nxt := runes[i+1]
				keep = append(keep, c, nxt)
				if nxt == '\n' {
					mask = append(mask, ' ', '\n')
					nextLine(true)
				} else {
					mask = append(mask, ' ', ' ')
				}
				i += 2
			} else if interpolated && c == '{' {
				keep = append(keep, '{')
				mask = append(mask, '{')
				var err error
				i, err = scanCodeDual(i+1, true, strDepth+1)
				if err != nil {
					return 0, err
				}
				keep = append(keep, '}')
				mask = append(mask, '}')
			} else {
				keep = append(keep, c)
				if c == '\n' {
					mask = append(mask, '\n')
					nextLine(true)
				} else {
					mask = append(mask, ' ')
				}
				i++
			}
		}
		return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
	}

	scanCodeDual = func(i int, stopOnRbrace bool, strDepth int) (int, error) {
		braceDepth := 0
		pendingInterp := false
		for i < n {
			c := runes[i]
			if stopOnRbrace {
				if c == '{' {
					braceDepth++
					pendingInterp = false
					keep = append(keep, c)
					mask = append(mask, c)
					i++
					continue
				}
				if c == '}' {
					if braceDepth == 0 {
						return i + 1, nil
					}
					braceDepth--
					pendingInterp = false
					keep = append(keep, c)
					mask = append(mask, c)
					i++
					continue
				}
			}

			if hasPrefixAt(runes, i, '/', '-') {
				start := i
				depth := 1
				keep = append(keep, ' ', ' ')
				mask = append(mask, ' ', ' ')
				i += 2
				for i < n && depth > 0 {
					if hasPrefixAt(runes, i, '/', '-') {
						depth++
						keep = append(keep, ' ', ' ')
						mask = append(mask, ' ', ' ')
						i += 2
					} else if hasPrefixAt(runes, i, '-', '/') {
						depth--
						keep = append(keep, ' ', ' ')
						mask = append(mask, ' ', ' ')
						i += 2
					} else {
						if runes[i] == '\n' {
							keep = append(keep, '\n')
							mask = append(mask, '\n')
							nextLine(false)
						} else {
							keep = append(keep, ' ')
							mask = append(mask, ' ')
						}
						i++
					}
				}
				if depth > 0 {
					return 0, fmt.Errorf("%s:%d: unterminated block comment", filename, lineOf(runes, start))
				}
			} else if hasPrefixAt(runes, i, '-', '-') {
				for i < n && runes[i] != '\n' {
					keep = append(keep, ' ')
					mask = append(mask, ' ')
					i++
				}
			} else if c == '\n' {
				keep = append(keep, '\n')
				mask = append(mask, '\n')
				nextLine(false)
				i++
			} else if unicode.IsSpace(c) {
				keep = append(keep, c)
				mask = append(mask, c)
				i++
			} else if isRawStringOpener(runes, i) {
				return 0, fmt.Errorf("%s:%d: raw string literal is forbidden by lean-guard", filename, lineOf(runes, i))
			} else if isInterpPrefix(runes, i) {
				keep = append(keep, runes[i], runes[i+1])
				mask = append(mask, runes[i], runes[i+1])
				i += 2
				pendingInterp = true
			} else if c == '"' {
				var err error
				i, err = scanStrDual(i, pendingInterp, strDepth)
				if err != nil {
					return 0, err
				}
				pendingInterp = false
			} else if c == '\'' && (len(keep) == 0 || !isIdentChar(keep[len(keep)-1])) {
				pendingInterp = false
				if nextIdx, ok := matchCharLit(runes, i); ok {
					keep = append(keep, runes[i:nextIdx]...)
					mask = append(mask, '\'')
					for k := i + 1; k < nextIdx-1; k++ {
						mask = append(mask, ' ')
					}
					mask = append(mask, '\'')
					i = nextIdx
				} else {
					keep = append(keep, c)
					mask = append(mask, c)
					i++
				}
			} else {
				pendingInterp = false
				keep = append(keep, c)
				mask = append(mask, c)
				i++
			}
		}
		if stopOnRbrace {
			return 0, fmt.Errorf("%s:%d: unterminated string interpolation", filename, lineOf(runes, n))
		}
		return i, nil
	}

	if _, err := scanCodeDual(0, false, 0); err != nil {
		return nil, err
	}
	return &leanLexed{
		rawLines:     strings.Split(string(keep), "\n"),
		maskLines:    strings.Split(string(mask), "\n"),
		startInStr:   startInStr,
		closeStrRune: closeStrRune,
	}, nil
}

func leadingSpaces(line string) int {
	n := 0
	for _, r := range line {
		if r == ' ' {
			n++
		} else if r == '\t' {
			n += 2
		} else {
			break
		}
	}
	return n
}

func extractQuotedOps(segment string) []string {
	matches := quotedStrRe.FindAllStringSubmatch(segment, -1)
	ops := make([]string, 0, len(matches))
	for _, m := range matches {
		if m[1] != "" {
			ops = append(ops, m[1])
		}
	}
	return ops
}

// sliceByRuneRange converts byte offsets in maskRef into rune counts and slices s identically.
func sliceByRuneRange(s string, startByte, endByte int, maskRef string) string {
	startRune := len([]rune(maskRef[:startByte]))
	endRune := len([]rune(maskRef[:endByte]))
	sr := []rune(s)
	if startRune < 0 || endRune > len(sr) || startRune > endRune {
		return ""
	}
	return string(sr[startRune:endRune])
}

// splitTopLevelPipes splits aligned (raw, mask) strings on standalone `|` tokens (ignoring `||`,
// `|>`, anything inside strings/char literals, and anything inside balanced `(...)`/`[...]`/`{...}`).
func splitTopLevelPipes(raw, mask string) (rawParts, maskParts []string) {
	rr := []rune(raw)
	mr := []rune(mask)
	n := len(mr)
	start := 0
	inStr := false
	delimDepth := 0
	for i := 0; i < n; {
		c := mr[i]
		if inStr {
			if c == '"' {
				inStr = false
			}
			i++
			continue
		}
		if c == '"' {
			inStr = true
			i++
			continue
		}
		if c == '\'' && (i == 0 || !isIdentChar(mr[i-1])) {
			if nextIdx, ok := matchCharLit(mr, i); ok {
				i = nextIdx
				continue
			}
		}
		switch c {
		case '(', '[', '{':
			delimDepth++
		case ')', ']', '}':
			if delimDepth > 0 {
				delimDepth--
			}
		case '|':
			if delimDepth == 0 {
				if i+1 < n && (mr[i+1] == '|' || mr[i+1] == '>') {
					i += 2
					continue
				}
				rawParts = append(rawParts, string(rr[start:i]))
				maskParts = append(maskParts, string(mr[start:i]))
				start = i + 1
			}
		}
		i++
	}
	rawParts = append(rawParts, string(rr[start:]))
	maskParts = append(maskParts, string(mr[start:]))
	return rawParts, maskParts
}

// containsStandalonePipe returns true iff mask contains a standalone `|` token (excluding `||` and
// `|>`) outside double-quoted strings and Lean char literals.
func containsStandalonePipe(mask string) bool {
	mr := []rune(mask)
	n := len(mr)
	inStr := false
	for i := 0; i < n; {
		c := mr[i]
		if inStr {
			if c == '"' {
				inStr = false
			}
			i++
			continue
		}
		if c == '"' {
			inStr = true
			i++
			continue
		}
		if c == '\'' && (i == 0 || !isIdentChar(mr[i-1])) {
			if nextIdx, ok := matchCharLit(mr, i); ok {
				i = nextIdx
				continue
			}
		}
		if c == '|' {
			if i+1 < n && (mr[i+1] == '|' || mr[i+1] == '>') {
				i += 2
				continue
			}
			return true
		}
		i++
	}
	return false
}

// scanDelimAndTopPipe updates the running delimiter depth (`(`, `[`, `{` vs `)`, `]`, `}`)
// across a masked code line (skipping double-quoted strings and Lean char literals), returning
// the end-of-line depth, the minimum depth reached anywhere on the line (including entry depth),
// and whether any standalone `|` (excluding `||` and `|>`) occurs at depth 0.
func scanDelimAndTopPipe(mask string, depth int) (endDepth, minDepth int, hasTopPipe bool) {
	mr := []rune(mask)
	n := len(mr)
	minDepth = depth
	inStr := false
	for i := 0; i < n; {
		c := mr[i]
		if inStr {
			if c == '"' {
				inStr = false
			}
			i++
			continue
		}
		if c == '"' {
			inStr = true
			i++
			continue
		}
		if c == '\'' && (i == 0 || !isIdentChar(mr[i-1])) {
			if nextIdx, ok := matchCharLit(mr, i); ok {
				i = nextIdx
				continue
			}
		}
		switch c {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
				if depth < minDepth {
					minDepth = depth
				}
			}
		case '|':
			if i+1 < n && (mr[i+1] == '|' || mr[i+1] == '>') {
				i += 2
				continue
			}
			if depth == 0 {
				hasTopPipe = true
			}
		}
		i++
	}
	return depth, minDepth, hasTopPipe
}

// hasTopLevelMatchWith returns true iff mask contains `match ... with` at delimiter depth 0
// (outside `(...)`, `[...]`, `{...}`, strings, and char literals).
func hasTopLevelMatchWith(mask string) bool {
	mr := []rune(mask)
	n := len(mr)
	var top []rune
	inStr := false
	depth := 0
	for i := 0; i < n; {
		c := mr[i]
		if inStr {
			if c == '"' {
				inStr = false
			}
			top = append(top, ' ')
			i++
			continue
		}
		if c == '"' {
			inStr = true
			top = append(top, ' ')
			i++
			continue
		}
		if c == '\'' && (i == 0 || !isIdentChar(mr[i-1])) {
			if nextIdx, ok := matchCharLit(mr, i); ok {
				for k := i; k < nextIdx; k++ {
					top = append(top, ' ')
				}
				i = nextIdx
				continue
			}
		}
		switch c {
		case '(', '[', '{':
			depth++
			top = append(top, ' ')
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			top = append(top, ' ')
		default:
			if depth == 0 {
				top = append(top, c)
			} else {
				top = append(top, ' ')
			}
		}
		i++
	}
	return anyMatchWithRe.MatchString(string(top))
}

// indexOutsideStrings finds the first byte index of needle in s outside double-quoted strings
// and Lean char literals.
func indexOutsideStrings(s, needle string) int {
	runes := []rune(s)
	needleRunes := []rune(needle)
	n := len(runes)
	m := len(needleRunes)
	if m == 0 {
		return 0
	}
	inStr := false
	bytePos := 0
	for i := 0; i < n; {
		r := runes[i]
		if inStr {
			if r == '\\' && i+1 < n {
				bytePos += len(string(runes[i : i+2]))
				i += 2
				continue
			}
			if r == '"' {
				inStr = false
			}
			bytePos += len(string(r))
			i++
			continue
		}
		if r == '"' {
			inStr = true
			bytePos += len(string(r))
			i++
			continue
		}
		if r == '\'' && (i == 0 || !isIdentChar(runes[i-1])) {
			if nextIdx, ok := matchCharLit(runes, i); ok {
				bytePos += len(string(runes[i:nextIdx]))
				i = nextIdx
				continue
			}
		}
		if i+m <= n {
			matched := true
			for k := 0; k < m; k++ {
				if runes[i+k] != needleRunes[k] {
					matched = false
					break
				}
			}
			if matched {
				return bytePos
			}
		}
		bytePos += len(string(r))
		i++
	}
	return -1
}

type matchBlock struct {
	lineIdx    int
	matchCol   int
	armCol     int
	hasCatch   bool
	catchStart int
	catchBody  []string
}

// parseInlineMatchArms parses one or more inline `| pat1 | pat2 => body` arms from aligned
// (raw, mask) segments (already split at top-level `|`). Properly accumulates OR-patterns
// spanning multiple `|` segments without `=>`, and returns whether an unclosed pattern
// remains pending for the next line.
func parseInlineMatchArms(rawParts, maskParts []string, startIdx, lineIdx int, opSet map[string]bool, blk *matchBlock) (openPat bool, openPatOps int) {
	var pendingOps []string
	sawPat := false
	for k := startIdx; k < len(maskParts); k++ {
		segMask := strings.TrimSpace(maskParts[k])
		segRaw := strings.TrimSpace(rawParts[k])
		if segMask == "" {
			continue
		}
		arrow := indexOutsideStrings(segMask, "=>")
		if arrow < 0 {
			// OR-pattern segment without `=>` (e.g. `"SneakyOp"` in `| "SneakyOp" | "Conv" => ()`).
			sawPat = true
			pendingOps = append(pendingOps, extractQuotedOps(segRaw)...)
			continue
		}
		patRaw := sliceByRuneRange(segRaw, 0, arrow, segMask)
		bodyRaw := strings.TrimSpace(sliceByRuneRange(segRaw, arrow+2, len(segMask), segMask))
		allOps := append(pendingOps, extractQuotedOps(patRaw)...)
		if len(allOps) == 0 {
			blk.hasCatch = true
			blk.catchStart = lineIdx
			blk.catchBody = []string{bodyRaw}
		} else {
			for _, op := range allOps {
				opSet[op] = true
			}
		}
		pendingOps = nil
		sawPat = false
	}
	if sawPat {
		for _, op := range pendingOps {
			opSet[op] = true
		}
		return true, len(pendingOps)
	}
	return false, 0
}

// validateCatchAllBody ensures the catch-all arm (`| other =>` / `| _ =>`) of the primary
// `match nd.opType with` in decodeOnnxToHighGraph only throws an unsupported-operator error.
func validateCatchAllBody(bodyLines []string, rel string) error {
	var nonEmpty []string
	for _, l := range bodyLines {
		t := strings.TrimSpace(l)
		if t != "" {
			nonEmpty = append(nonEmpty, t)
		}
	}
	joined := strings.Join(nonEmpty, " ")
	if !catchAllUnsupportedRe.MatchString(joined) {
		return fmt.Errorf("%s: primary `match nd.opType with` catch-all arm must directly throw an unsupported ONNX operator error (got %q)", rel, joined)
	}
	return nil
}

// findClosingMaskInterpQuote starts at the opening `"` byte offset of an interpolated
// string literal in a masked code line (where plain string/char interiors and escapes are
// already blanked to spaces, while `{...}` interpolation code and quote delimiters remain)
// and returns the byte offset immediately AFTER its matching closing `"`.
func findClosingMaskInterpQuote(maskLine string, openQuoteByte int) (int, bool) {
	if openQuoteByte < 0 || openQuoteByte >= len(maskLine) || maskLine[openQuoteByte] != '"' {
		return 0, false
	}
	mr := []rune(maskLine[openQuoteByte:])
	n := len(mr)
	var scanStr func(i int) (int, bool)
	var scanCode func(i int) (int, bool)

	scanStr = func(i int) (int, bool) {
		if i >= n || mr[i] != '"' {
			return 0, false
		}
		i++ // consume opening '"'
		for i < n {
			switch mr[i] {
			case '"':
				return i + 1, true
			case '{':
				var ok bool
				i, ok = scanCode(i + 1)
				if !ok {
					return 0, false
				}
			default:
				i++
			}
		}
		return 0, false
	}

	scanCode = func(i int) (int, bool) {
		braceDepth := 0
		for i < n {
			switch mr[i] {
			case '{':
				braceDepth++
				i++
			case '}':
				if braceDepth == 0 {
					return i + 1, true
				}
				braceDepth--
				i++
			case '"':
				var ok bool
				i, ok = scanStr(i)
				if !ok {
					return 0, false
				}
			default:
				i++
			}
		}
		return 0, false
	}

	endRune, ok := scanStr(0)
	if !ok {
		return 0, false
	}
	return openQuoteByte + len(string(mr[:endRune])), true
}

// stripAllowedOpTypeFormat replaces `{nd.opType}` with `{}` ONLY when it appears in:
//   - the exact diagnostic context binding `let ctx := s!"node '{lbl}' ({nd.opType})"`, or
//   - strictly inside the anchored `throw s!"..."` literal of a `throw s!"..."` /
//     `| throw s!"..."` / `if ... then throw s!"..."` statement whose closing `"` is
//     followed ONLY by trailing whitespace (rejecting any `if`-condition `throw` binding,
//     trailing `|> ...`, `;`, or other continuation expressions).
func stripAllowedOpTypeFormat(rawLine, maskLine string) string {
	if strings.TrimSpace(rawLine) == `let ctx := s!"node '{lbl}' ({nd.opType})"` {
		return strings.ReplaceAll(maskLine, "{nd.opType}", "{}")
	}
	loc := allowedThrowFormatRe.FindStringSubmatchIndex(maskLine)
	if loc == nil || len(loc) < 4 {
		return maskLine
	}
	throwStart := loc[2]
	openQuote := loc[3] - 1
	endAfterQuote, ok := findClosingMaskInterpQuote(maskLine, openQuote)
	if !ok {
		return maskLine
	}
	if strings.TrimSpace(maskLine[endAfterQuote:]) != "" {
		return maskLine
	}
	tail := maskLine[throwStart:endAfterQuote]
	if strings.Contains(tail, ";") {
		return maskLine
	}
	return maskLine[:throwStart] + strings.ReplaceAll(tail, "{nd.opType}", "{}") + maskLine[endAfterQuote:]
}

// auditOpTypeUses enforces that:
//  1. Every occurrence of `\bopType\b` inside decodeOnnxToHighGraph (including after closing `"`
//     of a multi-line string) is accounted for by audited patterns only (with `{nd.opType}`
//     strictly restricted to `throw s!"..."` and `let ctx := s!"node '{lbl}' ({nd.opType})"`).
//  2. No field-name-free `OnnxNode` projections or destructuring of `nd` occur (`nd.4`,
//     `let ⟨...⟩ := nd`, `OnnxNode.mk ... := nd`, `match nd with`).
func auditOpTypeUses(rawLines, maskLines []string, primaryStart, primaryCatchAll int, validMatchLines map[int]bool, rel string) error {
	// P2-1: Reject multi-line or single-line anonymous/constructor/match destructuring of `nd`.
	joinedMask := strings.Join(maskLines, "\n")
	if ndPositionalProjRe.MatchString(joinedMask) {
		return fmt.Errorf("%s: forbidden positional projection `nd.<digit>` inside decodeOnnxToHighGraph", rel)
	}
	if ndAnonDestructRe.MatchString(joinedMask) {
		return fmt.Errorf("%s: forbidden anonymous constructor destructuring `⟨...⟩ := nd` inside decodeOnnxToHighGraph", rel)
	}
	if ndCtorDestructRe.MatchString(joinedMask) {
		return fmt.Errorf("%s: forbidden `OnnxNode.mk` destructuring of `nd` inside decodeOnnxToHighGraph", rel)
	}
	if ndMatchDestructRe.MatchString(joinedMask) {
		return fmt.Errorf("%s: forbidden `match nd with` destructuring inside decodeOnnxToHighGraph", rel)
	}

	for i, maskLine := range maskLines {
		if !strings.Contains(maskLine, "opType") {
			continue
		}
		s := maskLine
		// 1. P1-3: Strip `{nd.opType}` ONLY inside `throw s!"..."` tails and the exact `let ctx` diagnostic line.
		s = stripAllowedOpTypeFormat(rawLines[i], s)
		// 2. Strip plain-literal equality/inequality comparisons (no `{` interpolation).
		stripPlainCmp := func(re *regexp.Regexp, line string) string {
			return re.ReplaceAllStringFunc(line, func(m string) string {
				if strings.Contains(m, "{") {
					return m
				}
				return " _cmp_ "
			})
		}
		s = stripPlainCmp(opTypeCmpFwdMaskRe, s)
		s = stripPlainCmp(opTypeCmpRevMaskRe, s)
		// 3. Strip `match nd.opType with` only on audited match lines.
		if validMatchLines[i] {
			s = matchOpTypeStartRe.ReplaceAllString(s, " _match_ ")
		}
		// 4. Strip verified lowering calls and (strictly inside explicit primary match arms) legacy helpers.
		s = allowedNdOpTypeRe.ReplaceAllStringFunc(s, func(m string) string {
			if strings.HasPrefix(m, "lowerVerifiedUnaryOp?") || strings.HasPrefix(m, "lowerVerifiedBinaryOp?") {
				return " _verified_ "
			}
			if primaryStart >= 0 && i > primaryStart && (primaryCatchAll < 0 || i < primaryCatchAll) {
				return " _legacy_helper_ "
			}
			return m
		})
		if rawOpTypeWordRe.MatchString(s) {
			return fmt.Errorf("%s: unaudited use of `opType` in decodeOnnxToHighGraph (line +%d): %q — dispatch must use verified lowering or audited `match nd.opType with`",
				rel, i+1, strings.TrimSpace(rawLines[i]))
		}
	}
	return nil
}

// extractLegacyLowerOps extracts the sorted, deduplicated set of all ONNX opType strings
// dispatched directly in decodeOnnxToHighGraph inside Vane/Frontend/Lower.lean while enforcing
// all fail-closed lexer, match-arm, region, and `opType`/`nd` audit invariants.
func extractLegacyLowerOps(src, rel string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	allRaw := lexed.rawLines
	allMask := lexed.maskLines
	allStartInStr := lexed.startInStr
	allCloseStrRune := lexed.closeStrRune

	startLine := -1
	for i, mline := range allMask {
		if allStartInStr[i] {
			continue
		}
		if decodeFnDefRe.MatchString(mline) {
			if startLine >= 0 {
				return nil, fmt.Errorf("%s: multiple `def decodeOnnxToHighGraph` declarations found", rel)
			}
			startLine = i
		}
	}
	if startLine < 0 {
		return nil, fmt.Errorf("%s: missing `def decodeOnnxToHighGraph`", rel)
	}
	endLine := len(allMask)
	for i := startLine + 1; i < len(allMask); i++ {
		if allStartInStr[i] {
			continue
		}
		if len(allMask[i]) > 0 && !unicode.IsSpace(rune(allMask[i][0])) && topLevelDeclRe.MatchString(allMask[i]) {
			endLine = i
			break
		}
	}
	fnRaw := allRaw[startLine:endLine]
	fnMask := allMask[startLine:endLine]
	fnStartInStr := allStartInStr[startLine:endLine]
	fnCloseStrRune := allCloseStrRune[startLine:endLine]

	opSet := make(map[string]bool)
	extractCmpOps := func(re *regexp.Regexp, maskLine, rawLine string) {
		for _, loc := range re.FindAllStringSubmatchIndex(maskLine, -1) {
			if len(loc) < 4 {
				continue
			}
			if strings.Contains(maskLine[loc[2]:loc[3]], "{") {
				continue
			}
			lit := sliceByRuneRange(rawLine, loc[2], loc[3], maskLine)
			if lit != "" {
				opSet[lit] = true
			}
		}
	}
	for i := range fnMask {
		extractCmpOps(opTypeCmpFwdMaskRe, fnMask[i], fnRaw[i])
		extractCmpOps(opTypeCmpRevMaskRe, fnMask[i], fnRaw[i])
	}

	type nestedMatch struct {
		stmtCol   int
		armCol    int
		openDepth int
	}
	var blocks []matchBlock

	for i := 0; i < len(fnMask); i++ {
		loc := matchOpTypeStartRe.FindStringIndex(fnMask[i])
		if loc == nil {
			continue
		}
		matchCol := leadingSpaces(fnMask[i])
		blk := matchBlock{lineIdx: i, matchCol: matchCol, armCol: -1, catchStart: -1}
		restMask := strings.TrimSpace(fnMask[i][loc[1]:])
		restRaw := strings.TrimSpace(sliceByRuneRange(fnRaw[i], loc[1], len(fnMask[i]), fnMask[i]))
		hadInlineArms := false
		inPat := false
		patOps := 0
		if restMask != "" {
			hadInlineArms = true
			blk.armCol = matchCol
			rawParts, maskParts := splitTopLevelPipes(restRaw, restMask)
			inPat, patOps = parseInlineMatchArms(rawParts, maskParts, 0, i, opSet, &blk)
		}

		j := i + 1
		for j < len(fnMask) && !fnStartInStr[j] && strings.TrimSpace(fnMask[j]) == "" {
			j++
		}
		if !hadInlineArms {
			if j >= len(fnMask) || fnStartInStr[j] || !strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") {
				return nil, fmt.Errorf("%s: `match nd.opType with` at line +%d has no pattern arms", rel, i+1)
			}
			blk.armCol = leadingSpaces(fnMask[j])
		} else if j < len(fnMask) && !fnStartInStr[j] && (inPat || (strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") && leadingSpaces(fnMask[j]) >= matchCol)) {
			if strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") {
				blk.armCol = leadingSpaces(fnMask[j])
			}
		} else {
			blocks = append(blocks, blk)
			continue
		}

		armCol := blk.armCol
		inCatchBody := false
		var nested []nestedMatch
		delimDepth := 0
		if hadInlineArms {
			delimDepth, _, _ = scanDelimAndTopPipe(restMask, 0)
		}

		popNestedForCol := func(col int, startsPipe bool) {
			for len(nested) > 0 {
				top := nested[len(nested)-1]
				if top.armCol >= 0 {
					if col < top.armCol || (col == top.stmtCol && !startsPipe) {
						nested = nested[:len(nested)-1]
						continue
					}
				} else {
					if col < top.stmtCol || (col == top.stmtCol && !startsPipe) {
						nested = nested[:len(nested)-1]
						continue
					}
				}
				break
			}
		}

		popNestedForDepth := func(depth int) {
			for len(nested) > 0 && depth < nested[len(nested)-1].openDepth {
				nested = nested[:len(nested)-1]
			}
		}

		isAllowedLetThrowLine := func(rawStr, maskStr string) bool {
			if !strings.HasPrefix(maskStr, "let ") || indexOutsideStrings(maskStr, "=>") >= 0 {
				return false
			}
			_, parts := splitTopLevelPipes(rawStr, maskStr)
			return len(parts) == 2 && strings.HasPrefix(strings.TrimSpace(parts[1]), "throw ")
		}

		for ; j < len(fnMask); j++ {
			if fnStartInStr[j] {
				if inCatchBody {
					blk.catchBody = append(blk.catchBody, fnRaw[j])
				} else if fnCloseStrRune[j] >= 0 {
					mr := []rune(fnMask[j])
					if fnCloseStrRune[j]+1 < len(mr) {
						afterMask := string(mr[fnCloseStrRune[j]+1:])
						// P1-4: Reject ANY standalone `|` after closing multi-line string quote,
						// even if `=>` is on a subsequent line!
						if containsStandalonePipe(afterMask) {
							return nil, fmt.Errorf("%s: standalone `|` after closing multi-line string quote at line +%d is forbidden: %q",
								rel, j+1, strings.TrimSpace(fnRaw[j]))
						}
						var minD int
						delimDepth, minD, _ = scanDelimAndTopPipe(afterMask, delimDepth)
						popNestedForDepth(minD)
						if openEndedMatchWithRe.MatchString(afterMask) {
							nested = append(nested, nestedMatch{stmtCol: fnCloseStrRune[j] + 1, armCol: -1, openDepth: delimDepth})
						}
					}
				}
				continue
			}
			maskTrim := strings.TrimSpace(fnMask[j])
			if maskTrim == "" {
				continue
			}
			rawTrim := strings.TrimSpace(fnRaw[j])
			col := leadingSpaces(fnMask[j])
			prevDepth := delimDepth
			var minDepth int
			var hasTopPipe bool
			delimDepth, minDepth, hasTopPipe = scanDelimAndTopPipe(fnMask[j], delimDepth)
			// Pop any parenthesized/bracketed nested match whose enclosing delimiter already closed
			// before this line began.
			popNestedForDepth(prevDepth)
			if !inPat && col < armCol {
				if prevDepth == 0 {
					break
				}
				// Inside a multi-line parenthesized/bracketed/braced expression, Lean 4 allows
				// col < armCol without ending the enclosing match. Do not break early, and reject
				// any top-level `|` appearing after the closing delimiter on this line.
				if hasTopPipe {
					return nil, fmt.Errorf("%s: standalone `|` after closing delimiter at line +%d (col %d < armCol %d) is forbidden: %q",
						rel, j+1, col, armCol, rawTrim)
				}
				popNestedForDepth(minDepth)
				if inCatchBody {
					blk.catchBody = append(blk.catchBody, fnRaw[j])
				} else if openEndedMatchWithRe.MatchString(maskTrim) {
					nested = append(nested, nestedMatch{stmtCol: col, armCol: -1, openDepth: delimDepth})
				}
				continue
			}
			startsPipe := strings.HasPrefix(maskTrim, "|") && !strings.HasPrefix(maskTrim, "|>") && !strings.HasPrefix(maskTrim, "||")
			if !inPat {
				popNestedForCol(col, startsPipe)
			}

			isPrimaryArmLine := false
			if col == armCol && startsPipe {
				nested = nil
				isPrimaryArmLine = true
			} else if !inPat && col > armCol && startsPipe {
				if len(nested) > 0 {
					topOpenDepth := nested[len(nested)-1].openDepth
					// P1-2 (v5): Catch closing a parenthesized nested match followed by a top-level `|`
					// even when the line re-opens a delimiter (`| false => pure ()) | "SneakyOp" => (`).
					if (minDepth < topOpenDepth || topOpenDepth > 0) && hasTopPipe {
						return nil, fmt.Errorf("%s: standalone `|` after closing delimiter on nested arm line +%d is forbidden: %q",
							rel, j+1, rawTrim)
					}
					if nested[len(nested)-1].armCol < 0 {
						nested[len(nested)-1].armCol = col
					}
					popNestedForDepth(minDepth)
					if openEndedMatchWithRe.MatchString(maskTrim) {
						nested = append(nested, nestedMatch{stmtCol: col, armCol: -1, openDepth: delimDepth})
					}
					continue
				}
				afterPipe := strings.TrimSpace(maskTrim[1:])
				if strings.HasPrefix(afterPipe, "throw ") && indexOutsideStrings(maskTrim, "=>") < 0 {
					popNestedForDepth(minDepth)
					continue
				}
				return nil, fmt.Errorf("%s: misaligned or over-indented `|` arm at line +%d (col %d > armCol %d) outside any nested `match ... with`: %q",
					rel, j+1, col, armCol, rawTrim)
			}

			if isPrimaryArmLine {
				if inCatchBody {
					inCatchBody = false
				}
				if !inPat {
					patOps = 0
				}
				inPat = true
			}

			if inPat {
				arrow := indexOutsideStrings(maskTrim, "=>")
				if arrow >= 0 {
					patRaw := sliceByRuneRange(rawTrim, 0, arrow, maskTrim)
					qops := extractQuotedOps(patRaw)
					for _, op := range qops {
						opSet[op] = true
						patOps++
					}
					afterArrowMask := strings.TrimSpace(maskTrim[arrow+2:])
					afterArrowRaw := strings.TrimSpace(sliceByRuneRange(rawTrim, arrow+2, len(maskTrim), maskTrim))
					inPat = false
					if patOps == 0 {
						blk.hasCatch = true
						blk.catchStart = j
						inCatchBody = true
						if afterArrowRaw != "" {
							blk.catchBody = append(blk.catchBody, afterArrowRaw)
						}
					} else {
						// P1-1 (v4): ALWAYS split on top-level `|` FIRST before checking
						// `openEndedMatchWithRe`, so an inline sibling arm ending with an
						// open-ended `match ... with` cannot bypass sibling arm extraction!
						rawParts, maskParts := splitTopLevelPipes(afterArrowRaw, afterArrowMask)
						if len(maskParts) > 1 {
							if hasTopLevelMatchWith(maskParts[0]) {
								return nil, fmt.Errorf("%s: unparenthesized inline `match ... with` on primary arm line +%d is forbidden: %q",
									rel, j+1, rawTrim)
							}
							openP, openOps := parseInlineMatchArms(rawParts, maskParts, 1, j, opSet, &blk)
							if openP {
								inPat = true
								patOps = openOps
							} else {
								for k := 1; k < len(maskParts)-1; k++ {
									segMask := strings.TrimSpace(maskParts[k])
									if segArrow := indexOutsideStrings(segMask, "=>"); segArrow >= 0 {
										if hasTopLevelMatchWith(strings.TrimSpace(segMask[segArrow+2:])) {
											return nil, fmt.Errorf("%s: unparenthesized inline `match ... with` on primary arm line +%d is forbidden: %q",
												rel, j+1, rawTrim)
										}
									}
								}
								lastMask := strings.TrimSpace(maskParts[len(maskParts)-1])
								if lastArrow := indexOutsideStrings(lastMask, "=>"); lastArrow >= 0 {
									lastBodyMask := strings.TrimSpace(lastMask[lastArrow+2:])
									popNestedForDepth(minDepth)
									if openEndedMatchWithRe.MatchString(lastBodyMask) {
										nested = append(nested, nestedMatch{stmtCol: col, armCol: -1, openDepth: delimDepth})
									} else if hasTopLevelMatchWith(lastBodyMask) {
										return nil, fmt.Errorf("%s: unparenthesized inline `match ... with` on primary arm line +%d is forbidden: %q",
											rel, j+1, rawTrim)
									}
								}
							}
						} else {
							popNestedForDepth(minDepth)
							if openEndedMatchWithRe.MatchString(afterArrowMask) {
								nested = append(nested, nestedMatch{stmtCol: col, armCol: -1, openDepth: delimDepth})
							} else if hasTopLevelMatchWith(afterArrowMask) {
								return nil, fmt.Errorf("%s: unparenthesized inline `match ... with` on primary arm line +%d is forbidden: %q",
									rel, j+1, rawTrim)
							}
						}
					}
				} else {
					for _, op := range extractQuotedOps(rawTrim) {
						opSet[op] = true
						patOps++
					}
				}
				continue
			} else if inCatchBody {
				blk.catchBody = append(blk.catchBody, fnRaw[j])
				popNestedForDepth(minDepth)
				continue
			}

			// P1-1 (v5): Ordinary body line (`!inPat && !startsPipe && !inCatchBody && col >= armCol`).
			// Reject any top-level standalone `|` UNLESS it is an audited `let ... | throw ...` line.
			if hasTopPipe && !isAllowedLetThrowLine(rawTrim, maskTrim) {
				return nil, fmt.Errorf("%s: standalone `|` on body line +%d is forbidden: %q",
					rel, j+1, rawTrim)
			}
			popNestedForDepth(minDepth)
			if openEndedMatchWithRe.MatchString(maskTrim) {
				// P1-2: Only push open-ended `match ... with` lines onto `nested` (never completed inline matches!),
				// and record `openDepth` so closing its enclosing `(...)` pops it immediately.
				nested = append(nested, nestedMatch{stmtCol: col, armCol: -1, openDepth: delimDepth})
			}
		}
		blocks = append(blocks, blk)
	}

	if len(blocks) == 0 {
		return nil, fmt.Errorf("%s: no `match nd.opType with` dispatch found in decodeOnnxToHighGraph", rel)
	}

	primary := blocks[0]
	for _, b := range blocks[1:] {
		if b.armCol < primary.armCol {
			primary = b
		}
	}
	if !primary.hasCatch {
		return nil, fmt.Errorf("%s: primary `match nd.opType with` is missing a fail-closed catch-all arm", rel)
	}
	if err := validateCatchAllBody(primary.catchBody, rel); err != nil {
		return nil, err
	}

	validMatchLines := map[int]bool{primary.lineIdx: true}
	for _, b := range blocks {
		if b.lineIdx == primary.lineIdx {
			continue
		}
		if !(b.lineIdx > primary.lineIdx && b.lineIdx < primary.catchStart) {
			return nil, fmt.Errorf("%s: secondary `match nd.opType with` at line +%d is outside explicit legacy arms of primary match (lines +%d..+%d)",
				rel, b.lineIdx+1, primary.lineIdx+1, primary.catchStart+1)
		}
		validMatchLines[b.lineIdx] = true
	}

	if err := auditOpTypeUses(fnRaw, fnMask, primary.lineIdx, primary.catchStart, validMatchLines, rel); err != nil {
		return nil, err
	}

	if len(opSet) == 0 {
		return nil, fmt.Errorf("%s: zero legacy ONNX opTypes extracted from decodeOnnxToHighGraph", rel)
	}
	ops := make([]string, 0, len(opSet))
	for op := range opSet {
		ops = append(ops, op)
	}
	sort.Strings(ops)
	return ops, nil
}

// extractVerifiedOps extracts the sorted, deduplicated list of ONNX opType strings
// from `def verifiedOnnxOps` in Vane/Frontend/VerifiedOp.lean, failing closed if the
// RHS contains anything other than a single `#[ "Op1", "Op2", ... ]` string-array literal.
func extractVerifiedOps(src, rel string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	rawLines := lexed.rawLines
	maskLines := lexed.maskLines
	startInStr := lexed.startInStr

	startLine := -1
	for i, line := range maskLines {
		if startInStr[i] {
			continue
		}
		if verifiedDefRe.MatchString(line) {
			if startLine >= 0 {
				return nil, fmt.Errorf("%s: multiple `def verifiedOnnxOps` declarations found", rel)
			}
			startLine = i
		}
	}
	if startLine < 0 {
		return nil, fmt.Errorf("%s: missing `def verifiedOnnxOps`", rel)
	}
	endLine := len(maskLines)
	for i := startLine + 1; i < len(maskLines); i++ {
		if startInStr[i] {
			continue
		}
		if len(maskLines[i]) > 0 && !unicode.IsSpace(rune(maskLines[i][0])) && topLevelDeclRe.MatchString(maskLines[i]) {
			endLine = i
			break
		}
	}
	declText := strings.Join(rawLines[startLine:endLine], "\n")
	assignIdx := indexOutsideStrings(declText, ":=")
	if assignIdx < 0 {
		return nil, fmt.Errorf("%s: `def verifiedOnnxOps` missing `:=`", rel)
	}
	rhs := strings.TrimSpace(declText[assignIdx+2:])
	if !strings.HasPrefix(rhs, "#[") || !strings.HasSuffix(rhs, "]") {
		return nil, fmt.Errorf("%s: `def verifiedOnnxOps` RHS must be a single `#[ ... ]` array literal of strings", rel)
	}
	inner := strings.TrimSpace(rhs[2 : len(rhs)-1])
	if inner == "" {
		return nil, fmt.Errorf("%s: `verifiedOnnxOps` is empty; refusing to pass an empty verified registry", rel)
	}

	var ops []string
	i := 0
	for i < len(inner) {
		for i < len(inner) && unicode.IsSpace(rune(inner[i])) {
			i++
		}
		if i >= len(inner) {
			break
		}
		if inner[i] != '"' {
			return nil, fmt.Errorf("%s: `def verifiedOnnxOps` must contain only quoted string literals (unexpected token near %q)", rel, inner[i:])
		}
		j := i + 1
		for j < len(inner) && inner[j] != '"' {
			if inner[j] == '\\' {
				return nil, fmt.Errorf("%s: escaped character not allowed in verifiedOnnxOps entry", rel)
			}
			j++
		}
		if j >= len(inner) {
			return nil, fmt.Errorf("%s: unterminated string literal in verifiedOnnxOps", rel)
		}
		ops = append(ops, inner[i+1:j])
		i = j + 1
		for i < len(inner) && unicode.IsSpace(rune(inner[i])) {
			i++
		}
		if i < len(inner) {
			if inner[i] != ',' {
				return nil, fmt.Errorf("%s: `def verifiedOnnxOps` must be a pure `#[...]` literal (unexpected trailing token near %q)", rel, inner[i:])
			}
			i++
		}
	}

	if len(ops) == 0 {
		return nil, fmt.Errorf("%s: `verifiedOnnxOps` is empty; refusing to pass an empty verified registry", rel)
	}
	seen := make(map[string]bool, len(ops))
	for idx, op := range ops {
		if !onnxOpIdentRe.MatchString(op) {
			return nil, fmt.Errorf("%s: invalid opType %q in verifiedOnnxOps", rel, op)
		}
		if seen[op] {
			return nil, fmt.Errorf("%s: duplicate opType %q in verifiedOnnxOps", rel, op)
		}
		seen[op] = true
		if idx > 0 && ops[idx-1] >= op {
			return nil, fmt.Errorf("%s: verifiedOnnxOps is not strictly sorted (%q before %q)", rel, ops[idx-1], op)
		}
	}
	return ops, nil
}

// parseLegacyAllowlist parses Vane/Frontend/legacy-onnx-ops.txt, enforcing strict sorting,
// no duplicates, and valid opType identifiers.
func parseLegacyAllowlist(src, rel string) ([]string, error) {
	var ops []string
	seen := make(map[string]int)
	for i, raw := range strings.Split(src, "\n") {
		lineno := i + 1
		line := strings.TrimSuffix(raw, "\r")
		if strings.TrimSpace(line) == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if line != strings.TrimSpace(line) || !onnxOpIdentRe.MatchString(line) {
			return nil, fmt.Errorf("%s:%d: invalid legacy ONNX opType %q", rel, lineno, line)
		}
		if prevLine, dup := seen[line]; dup {
			return nil, fmt.Errorf("%s:%d: duplicate legacy ONNX opType %q (first seen on line %d)", rel, lineno, line, prevLine)
		}
		if len(ops) > 0 && ops[len(ops)-1] > line {
			return nil, fmt.Errorf("%s:%d: legacy ONNX opTypes must be strictly sorted (%q precedes %q)", rel, lineno, ops[len(ops)-1], line)
		}
		seen[line] = lineno
		ops = append(ops, line)
	}
	return ops, nil
}

// extractTopLevelTheoremSigs parses every top-level `theorem <Name> <sig> := ...` in
// comment-stripped (string-preserving) Lean source and maps <Name> -> normalized signature.
func extractTopLevelTheoremSigs(src, rel string) (map[string]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	rawLines := lexed.rawLines
	maskLines := lexed.maskLines
	startInStr := lexed.startInStr
	sigs := make(map[string]string)

	for i := 0; i < len(maskLines); i++ {
		if startInStr[i] {
			continue
		}
		m := topLevelTheoremRe.FindStringSubmatchIndex(maskLines[i])
		if m == nil {
			continue
		}
		name := maskLines[i][m[2]:m[3]]
		end := len(maskLines)
		for j := i + 1; j < len(maskLines); j++ {
			if startInStr[j] {
				continue
			}
			if len(maskLines[j]) > 0 && !unicode.IsSpace(rune(maskLines[j][0])) && topLevelDeclRe.MatchString(maskLines[j]) {
				end = j
				break
			}
		}
		decl := sliceByRuneRange(rawLines[i], m[3], len(maskLines[i]), maskLines[i])
		if end > i+1 {
			decl += "\n" + strings.Join(rawLines[i+1:end], "\n")
		}
		assignIdx := indexOutsideStrings(decl, ":=")
		if assignIdx < 0 {
			return nil, fmt.Errorf("%s:%d: theorem %q is missing `:=`", rel, i+1, name)
		}
		sig := strings.Join(strings.Fields(decl[:assignIdx]), " ")
		if _, dup := sigs[name]; dup {
			return nil, fmt.Errorf("%s:%d: duplicate theorem %q", rel, i+1, name)
		}
		sigs[name] = sig
	}
	return sigs, nil
}

func checkRegistryTheoremSig(name, sig string) bool {
	switch name {
	case "verifiedOnnxOps_all_sound":
		if sigAllSoundFrozenRe.MatchString(sig) {
			return true
		}
		if m := sigAllSoundExplicitRe.FindStringSubmatch(sig); m != nil {
			return m[1] == m[2]
		}
		return false
	case "verifiedOnnxOps_complete_unary":
		if sigCompleteUnaryFrozen.MatchString(sig) {
			return true
		}
		if m := sigCompleteUnaryBind.FindStringSubmatch(sig); m != nil {
			return m[1] == m[3] && m[1] == m[5] && m[2] == m[4]
		}
		if m := sigCompleteUnaryForall.FindStringSubmatch(sig); m != nil {
			return m[1] == m[3] && m[1] == m[5] && m[2] == m[4]
		}
		return false
	case "verifiedOnnxOps_complete_binary":
		if sigCompleteBinFrozen.MatchString(sig) {
			return true
		}
		if m := sigCompleteBinBind.FindStringSubmatch(sig); m != nil {
			return m[1] == m[3] && m[1] == m[5] && m[2] == m[4]
		}
		if m := sigCompleteBinForall.FindStringSubmatch(sig); m != nil {
			return m[1] == m[3] && m[1] == m[5] && m[2] == m[4]
		}
		return false
	case "verifiedOnnxOps_nodup":
		return sigNodupFrozenRe.MatchString(sig) || sigNodupExplicitRe.MatchString(sig)
	case "verifiedOnnxOps_unary_binary_disjoint":
		if sigDisjointFrozenRe.MatchString(sig) {
			return true
		}
		if m := sigDisjointBindersRe.FindStringSubmatch(sig); m != nil {
			return m[1] == m[2] && m[1] == m[3]
		}
		if m := sigDisjointForallRe.FindStringSubmatch(sig); m != nil {
			return m[1] == m[2] && m[1] == m[3]
		}
		return false
	default:
		return false
	}
}

// checkVerifiedProofs structurally verifies that Vane/Proofs/VerifiedOp.lean declares:
//  1. A top-level `theorem verifiedOpProof_<Op> : VerifiedOpProof "<Op>"` for EVERY op in verifiedOps;
//  2. All 5 registry-wide soundness/completeness/nodup/disjointness theorems with exact anchored signatures.
func checkVerifiedProofs(src, rel string, verifiedOps []string) ([]string, error) {
	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}
	var errs []string

	requiredRegistryTheorems := []string{
		"verifiedOnnxOps_all_sound",
		"verifiedOnnxOps_complete_unary",
		"verifiedOnnxOps_complete_binary",
		"verifiedOnnxOps_nodup",
		"verifiedOnnxOps_unary_binary_disjoint",
	}
	for _, name := range requiredRegistryTheorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkRegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range verifiedOps {
		thmName := "verifiedOpProof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpProof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpProof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func cmdLegacyRatchet(root string, stdout, stderr io.Writer) int {
	lowerSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyLowerPath)), legacyLowerPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	verifiedSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyVerifiedOpPath)), legacyVerifiedOpPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	allowSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyAllowlistPath)), legacyAllowlistPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	proofsSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyProofsPath)), legacyProofsPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}

	lowerOps, err := extractLegacyLowerOps(lowerSrc, legacyLowerPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	verifiedOps, err := extractVerifiedOps(verifiedSrc, legacyVerifiedOpPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	allowOps, err := parseLegacyAllowlist(allowSrc, legacyAllowlistPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}

	var errs []string
	allowSet := make(map[string]bool, len(allowOps))
	for _, op := range allowOps {
		allowSet[op] = true
	}
	lowerSet := make(map[string]bool, len(lowerOps))
	for _, op := range lowerOps {
		lowerSet[op] = true
	}
	verifiedSet := make(map[string]bool, len(verifiedOps))
	for _, op := range verifiedOps {
		verifiedSet[op] = true
	}

	// Invariant 1: Every ONNX opType dispatched in Lower.lean must be in legacy-onnx-ops.txt.
	for _, op := range lowerOps {
		if !allowSet[op] {
			errs = append(errs, fmt.Sprintf("unverified ONNX op %q dispatched in %s is not in %s (add it to %s + %s instead)",
				op, legacyLowerPath, legacyAllowlistPath, legacyVerifiedOpPath, legacyProofsPath))
		}
	}

	// Invariant 2: legacy-onnx-ops.txt must be disjoint from verifiedOnnxOps.
	for _, op := range allowOps {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and %s; remove it from %s",
				op, legacyVerifiedOpPath, legacyAllowlistPath, legacyAllowlistPath))
		}
	}

	// Invariant 3: Every entry in legacy-onnx-ops.txt must actually exist in Lower.lean (no stale entries).
	for _, op := range allowOps {
		if !lowerSet[op] {
			errs = append(errs, fmt.Sprintf("stale entry %q in %s is not dispatched in %s; remove it to tighten the ratchet",
				op, legacyAllowlistPath, legacyLowerPath))
		}
	}

	// Invariant 4: Every op in verifiedOnnxOps must have a real soundness theorem + all 5 exact registry theorems.
	proofErrs, err := checkVerifiedProofs(proofsSrc, legacyProofsPath, verifiedOps)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	errs = append(errs, proofErrs...)

	sort.Strings(errs)
	for _, e := range errs {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %s\n", e)
	}
	if len(errs) > 0 {
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven in %s; %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
		len(verifiedOps), legacyProofsPath, len(allowOps), legacyAllowlistPath)
	return 0
}
