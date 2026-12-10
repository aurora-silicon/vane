package main

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

const (
	onnxSealLowerPath       = "Vane/Frontend/Lower.lean"
	onnxSealLegacyListPath  = "Vane/Frontend/legacy-onnx-ops.txt"
	onnxSealRawOnnxModule   = "Vane.Frontend.Onnx"
	onnxSealProofsDirPrefix = "Vane/Proofs/"
)

var onnxSealForbiddenTokens = []string{
	"loadOnnx",
	"parseOnnx",
	"OnnxModel",
	"OnnxGraph",
	"OnnxNode",
	"opType",
}

// checkImportAllHeader scans a comment- and string-stripped Lean module for `import all`:
//   - outside Vane/Proofs/: ANY `import all` is forbidden (closes `private mk` certificate forgery
//     across VerifiedHwx, VerifiedChain, VerifiedTiledWithViews, VerifiedUnifiedChain, and VerifiedOnnxModel);
//   - inside Vane/Proofs/: `public`/`meta` `import all` is forbidden (only private `import all` is permitted).
func checkImportAllHeader(stripped, rel string) []string {
	var errs []string
	toks := scanHeaderTokens(stripped)
	inProofs := strings.HasPrefix(rel, onnxSealProofsDirPrefix)
	for i := 0; i < len(toks); i++ {
		if toks[i].text != "import" || i+1 >= len(toks) || toks[i+1].text != "all" {
			continue
		}
		if !inProofs {
			errs = append(errs, fmt.Sprintf("%s:%d: forbidden `import all` outside %s (closes private mk certificate forgery)", rel, toks[i].line, onnxSealProofsDirPrefix))
			continue
		}
		// Walk backward over adjacent declaration/import modifiers (`public`, `private`, `meta`).
		for j := i - 1; j >= 0 && isHeaderKeyword(toks[j].text) && toks[j].text != "import"; j-- {
			if toks[j].text == "public" || toks[j].text == "meta" {
				errs = append(errs, fmt.Sprintf("%s:%d: forbidden `%s ... import all` inside %s (only private `import all` is permitted)", rel, toks[i].line, toks[j].text, onnxSealProofsDirPrefix))
				break
			}
		}
	}
	return errs
}

func collectLeanFilesUnder(dir string) ([]string, error) {
	var files []string
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(d.Name(), ".lean") && isRegularFile(path) {
			files = append(files, path)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Slice(files, func(i, j int) bool {
		return filepath.ToSlash(files[i]) < filepath.ToSlash(files[j])
	})
	return files, nil
}

// cmdOnnxSeal enforces the two structural boundary invariants backing Lean's type-enforced
// 0-legacy ONNX seal (`VerifiedOnnxModel`):
//
//  1. Global `import all` gate: forbid `import all` in `Main.lean`, `Vane.lean`, and every
//     `Vane/**/*.lean` outside `Vane/Proofs/**/*.lean` (and forbid `public`/`meta` `import all`
//     even inside `Vane/Proofs/`).
//  2. Raw ONNX boundary gate: forbid `Main.lean`, `Vane/Cli/**/*.lean`, and `Vane/Frontend/Lower.lean`
//     from importing `Vane.Frontend.Onnx` directly or referencing `loadOnnx`, `parseOnnx`,
//     `OnnxModel`, `OnnxGraph`, `OnnxNode`, or `opType`, and fail closed if
//     `Vane/Frontend/legacy-onnx-ops.txt` exists.
func cmdOnnxSeal(root string, stdout, stderr io.Writer) int {
	mainPath := filepath.Join(root, "Main.lean")
	lowerPath := filepath.Join(root, filepath.FromSlash(onnxSealLowerPath))
	vaneDir := filepath.Join(root, "Vane")
	cliDir := filepath.Join(root, "Vane", "Cli")

	for _, req := range []struct {
		path string
		desc string
		dir  bool
	}{
		{mainPath, "Main.lean", false},
		{lowerPath, onnxSealLowerPath, false},
		{vaneDir, "Vane/", true},
		{cliDir, "Vane/Cli/", true},
	} {
		info, err := os.Stat(req.path)
		if err != nil || (req.dir && !info.IsDir()) || (!req.dir && !info.Mode().IsRegular()) {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: missing required %s\n", req.desc)
			return 1
		}
	}

	var errs []string

	// Guard 2a: Vane/Frontend/legacy-onnx-ops.txt must not exist.
	legacyPath := filepath.Join(root, filepath.FromSlash(onnxSealLegacyListPath))
	if _, err := os.Stat(legacyPath); err == nil {
		errs = append(errs, fmt.Sprintf("%s must not exist (0-legacy ONNX lock active)", onnxSealLegacyListPath))
	} else if !os.IsNotExist(err) {
		fmt.Fprintf(stderr, "[FAIL] onnx-seal: stat %s: %v\n", onnxSealLegacyListPath, err)
		return 1
	}

	// Guard 1: Global `import all` gate across Main.lean, Vane.lean, and Vane/**/*.lean.
	vaneFiles, err := collectLeanFilesUnder(vaneDir)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] onnx-seal: walk Vane/: %v\n", err)
		return 1
	}
	allProdFiles := []string{mainPath}
	if topVane := filepath.Join(root, "Vane.lean"); isRegularFile(topVane) {
		allProdFiles = append(allProdFiles, topVane)
	}
	allProdFiles = append(allProdFiles, vaneFiles...)

	for _, f := range allProdFiles {
		relPath, err := filepath.Rel(root, f)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		rel := filepath.ToSlash(relPath)
		src, err := readUTF8File(f, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		stripped, err := stripLean(src, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		errs = append(errs, checkImportAllHeader(stripped, rel)...)
	}

	// Guard 2b: Raw ONNX boundary gate across Main.lean, Vane/Cli/**/*.lean, and Vane/Frontend/Lower.lean.
	cliFiles, err := collectLeanFilesUnder(cliDir)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] onnx-seal: walk Vane/Cli/: %v\n", err)
		return 1
	}
	boundaryFiles := append([]string{mainPath, lowerPath}, cliFiles...)

	for _, f := range boundaryFiles {
		relPath, err := filepath.Rel(root, f)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		rel := filepath.ToSlash(relPath)
		src, err := readUTF8File(f, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		stripped, err := stripLean(src, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		imports, err := parseHeaderImports(stripped, rel)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] onnx-seal: %v\n", err)
			return 1
		}
		for _, imp := range imports {
			if imp == onnxSealRawOnnxModule {
				errs = append(errs, fmt.Sprintf("%s: forbidden direct import of %s (must use Vane.Frontend.VerifiedOnnxModel)", rel, onnxSealRawOnnxModule))
			}
		}
		for i, line := range strings.Split(stripped, "\n") {
			lineno := i + 1
			if containsWord(line, onnxSealRawOnnxModule) {
				errs = append(errs, fmt.Sprintf("%s:%d: forbidden reference to `%s` (must use Vane.Frontend.VerifiedOnnxModel)", rel, lineno, onnxSealRawOnnxModule))
			}
			if strings.ContainsRune(line, '«') {
				errs = append(errs, fmt.Sprintf("%s:%d: forbidden guillemet identifier in ONNX boundary module", rel, lineno))
			}
			for _, tok := range onnxSealForbiddenTokens {
				if containsWord(line, tok) {
					errs = append(errs, fmt.Sprintf("%s:%d: forbidden raw ONNX identifier `%s` (must use VerifiedOnnxModel/VerifiedOnnxNode)", rel, lineno, tok))
				}
			}
		}
	}

	sort.Strings(errs)
	for _, e := range errs {
		fmt.Fprintf(stderr, "[FAIL] onnx-seal: %s\n", e)
	}
	if len(errs) > 0 {
		return 1
	}
	fmt.Fprintf(stdout, "[PASS] onnx-seal: %d file(s) clean of non-proof `import all`; %d boundary file(s) sealed against raw Vane.Frontend.Onnx (0 legacy ops)\n",
		len(allProdFiles), len(boundaryFiles))
	return 0
}
