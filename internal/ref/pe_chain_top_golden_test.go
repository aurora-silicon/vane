package ref

import (
	"bufio"
	"os"
	"strconv"
	"strings"
	"testing"
)

// TestPeChainTopGolden checks PeChain against every row of testdata/pe_chain_top_golden.tsv:
// 51 one-source chains on the 32 edge input words, measured with device probes of 2026-11-29
// on an M4 Air (H16) and an M5 Air (H17), whose outputs were identical. 15 chains have finite
// constants and intermediates far above the fp16 range; 36 have a constant whose fp16 word
// is an infinity or a NaN pattern. Columns: in_scale, bias, scale (fp16 words in hex, "-"
// for an absent step), input, device_output.
func TestPeChainTopGolden(t *testing.T) {
	f, err := os.Open("testdata/pe_chain_top_golden.tsv")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	word := func(s string) uint16 {
		t.Helper()
		v, err := strconv.ParseUint(s, 16, 16)
		if err != nil {
			t.Fatalf("bad fp16 word %q: %v", s, err)
		}
		return uint16(v)
	}
	constant := func(s string) *uint16 {
		t.Helper()
		if s == "-" {
			return nil
		}
		v := word(s)
		return &v
	}

	rows, failed := 0, 0
	sc := bufio.NewScanner(f)
	for line := 1; sc.Scan(); line++ {
		if line == 1 {
			continue // header
		}
		col := strings.Split(sc.Text(), "\t")
		if len(col) != 5 {
			t.Fatalf("line %d: %d columns, want 5", line, len(col))
		}
		in, dev := word(col[3]), word(col[4])
		x := Tensor{N: 1, C: 1, H: 1, W: 1, Data: []uint16{in}}
		y, err := PeChain(x, constant(col[0]), constant(col[1]), constant(col[2]))
		if err != nil {
			t.Fatalf("line %d: PeChain: %v", line, err)
		}
		rows++
		if y.Data[0] != dev {
			failed++
			if failed <= 20 {
				t.Errorf("line %d: in_scale=%s bias=%s scale=%s x=0x%04x got 0x%04x, device 0x%04x",
					line, col[0], col[1], col[2], in, y.Data[0], dev)
			}
		}
	}
	if err := sc.Err(); err != nil {
		t.Fatal(err)
	}
	if rows != 1632 {
		t.Fatalf("read %d golden rows, want 1632", rows)
	}
	if failed > 0 {
		t.Fatalf("%d of %d golden rows differ from the device", failed, rows)
	}
}
