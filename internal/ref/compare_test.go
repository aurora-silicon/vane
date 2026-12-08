package ref

import (
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func mkBitsTensor(t *testing.T, n, c, h, w int, bits []uint16) Tensor {
	t.Helper()
	x, err := NewTensor(n, c, h, w)
	if err != nil {
		t.Fatalf("NewTensor(%d,%d,%d,%d): %v", n, c, h, w, err)
	}
	if len(bits) != len(x.Data) {
		t.Fatalf("bits len %d != tensor len %d", len(bits), len(x.Data))
	}
	copy(x.Data, bits)
	return x
}

func mkF64Tensor(t *testing.T, n, c, h, w int, vals []float64) Tensor {
	t.Helper()
	bits := make([]uint16, len(vals))
	for i, v := range vals {
		bits[i] = fp16.FromFloat64(v)
	}
	return mkBitsTensor(t, n, c, h, w, bits)
}

func assertExactTensor(t *testing.T, label string, got, want Tensor) {
	t.Helper()
	if got.N != want.N || got.C != want.C || got.H != want.H || got.W != want.W {
		t.Fatalf("%s: shape (%d,%d,%d,%d) != want (%d,%d,%d,%d)",
			label, got.N, got.C, got.H, got.W, want.N, want.C, want.H, want.W)
	}
	for i := range want.Data {
		if got.Data[i] != want.Data[i] {
			t.Fatalf("%s[%d] = 0x%04x (%g), want 0x%04x (%g)",
				label, i, got.Data[i], fp16.ToFloat64(got.Data[i]), want.Data[i], fp16.ToFloat64(want.Data[i]))
		}
	}
}

func TestCompareIEEE754Specials(t *testing.T) {
	// Test all 5 compare ops over an exhaustive matrix of IEEE-754 edge cases:
	// -Inf, -2.0, -subnormal, -0.0, +0.0, +subnormal, +2.0, +Inf, +qNaN, -qNaN, payload NaN.
	vals := []uint16{
		fp16.NegInf,
		fp16.FromFloat64(-2.0),
		0x8001, // -2^-24 subnormal
		fp16.NegZero,
		fp16.PosZero,
		0x0001, // +2^-24 subnormal
		fp16.FromFloat64(2.0),
		fp16.PosInf,
		fp16.QuietNaN,
		0xfe00, // negative quiet NaN
		0x7c01, // signaling/non-canonical NaN payload
	}
	m := len(vals)
	a := mkBitsTensor(t, 1, 1, m, 1, vals)
	b := mkBitsTensor(t, 1, 1, 1, m, vals)

	ops := []CompareOp{
		CompareEqual,
		CompareGreater,
		CompareLess,
		CompareGreaterOrEqual,
		CompareLessOrEqual,
	}

	for _, op := range ops {
		got, err := Compare(a, b, op)
		if err != nil {
			t.Fatalf("Compare(%s): %v", op, err)
		}
		if got.N != 1 || got.C != 1 || got.H != m || got.W != m {
			t.Fatalf("Compare(%s) shape (%d,%d,%d,%d) != (1,1,%d,%d)", op, got.N, got.C, got.H, got.W, m, m)
		}
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				ab := vals[i]
				bb := vals[j]
				av := fp16.ToFloat64(ab)
				bv := fp16.ToFloat64(bb)
				gotBits := got.Data[got.Index(0, 0, i, j)]

				// Explicitly assert NaN is always false for every op.
				if fp16.IsNaN(ab) || fp16.IsNaN(bb) {
					if gotBits != fp16False {
						t.Fatalf("%s(0x%04x, 0x%04x) = 0x%04x, want 0x0000 (NaN must compare false)", op, ab, bb, gotBits)
					}
					continue
				}

				var wantBool bool
				switch op {
				case CompareEqual:
					wantBool = av == bv
				case CompareGreater:
					wantBool = av > bv
				case CompareLess:
					wantBool = av < bv
				case CompareGreaterOrEqual:
					wantBool = av >= bv
				case CompareLessOrEqual:
					wantBool = av <= bv
				}
				wantBits := boolToFP16(wantBool)
				if gotBits != wantBits {
					t.Fatalf("%s(0x%04x=%g, 0x%04x=%g) = 0x%04x, want 0x%04x",
						op, ab, av, bb, bv, gotBits, wantBits)
				}
			}
		}
	}

	// Spot-check -0.0 vs +0.0 directly
	negZero := mkBitsTensor(t, 1, 1, 1, 1, []uint16{fp16.NegZero})
	posZero := mkBitsTensor(t, 1, 1, 1, 1, []uint16{fp16.PosZero})
	for _, tc := range []struct {
		op   CompareOp
		want uint16
	}{
		{CompareEqual, fp16True},
		{CompareGreater, fp16False},
		{CompareLess, fp16False},
		{CompareGreaterOrEqual, fp16True},
		{CompareLessOrEqual, fp16True},
	} {
		got, err := Compare(negZero, posZero, tc.op)
		if err != nil {
			t.Fatalf("Compare(-0,+0,%s): %v", tc.op, err)
		}
		if got.Data[0] != tc.want {
			t.Fatalf("Compare(-0.0,+0.0,%s) = 0x%04x, want 0x%04x", tc.op, got.Data[0], tc.want)
		}
	}
}

func TestCompareBroadcast4DAndErrors(t *testing.T) {
	// Full 4D broadcast: a=(2,1,3,1) vs b=(1,4,1,5) -> (2,4,3,5)
	a := mkF64Tensor(t, 2, 1, 3, 1, []float64{-1, 0, 2, 3, 1, -2})
	b := mkF64Tensor(t, 1, 4, 1, 5, []float64{
		-2, -1, 0, 1, 2,
		0, 0, 0, 0, 0,
		3, 2, 1, 0, -1,
		-3, 1.5, 2, -0.5, 4,
	})
	got, err := Compare(a, b, CompareGreaterOrEqual)
	if err != nil {
		t.Fatalf("Compare 4D broadcast: %v", err)
	}
	if got.N != 2 || got.C != 4 || got.H != 3 || got.W != 5 {
		t.Fatalf("unexpected broadcast shape (%d,%d,%d,%d)", got.N, got.C, got.H, got.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 4; c++ {
			for h := 0; h < 3; h++ {
				for w := 0; w < 5; w++ {
					av := fp16.ToFloat64(a.Data[a.Index(n, 0, h, 0)])
					bv := fp16.ToFloat64(b.Data[b.Index(0, c, 0, w)])
					want := boolToFP16(av >= bv)
					if got.Data[got.Index(n, c, h, w)] != want {
						t.Fatalf("broadcast(%d,%d,%d,%d) got 0x%04x, want 0x%04x",
							n, c, h, w, got.Data[got.Index(n, c, h, w)], want)
					}
				}
			}
		}
	}

	// Alias case-insensitivity
	if _, err := Compare(a, b, CompareOp("GreaterOrEqual")); err != nil {
		t.Fatalf("Compare alias GreaterOrEqual: %v", err)
	}
	if _, err := Compare(a, b, CompareOp("LessOrEqual")); err != nil {
		t.Fatalf("Compare alias LessOrEqual: %v", err)
	}

	// Fail-closed error checks
	if _, err := Compare(a, b, CompareOp("not_equal")); err == nil {
		t.Fatalf("expected error for unsupported CompareOp")
	}
	badN, _ := NewTensor(3, 1, 1, 1)
	if _, err := Compare(a, badN, CompareEqual); err == nil {
		t.Fatalf("expected error for incompatible N broadcast (2 vs 3)")
	}
	badC, _ := NewTensor(1, 3, 1, 1)
	if _, err := Compare(b, badC, CompareEqual); err == nil {
		t.Fatalf("expected error for incompatible C broadcast (4 vs 3)")
	}
	if _, err := Compare(Tensor{N: 1, C: 1, H: 1, W: 1}, b, CompareEqual); err == nil {
		t.Fatalf("expected error for invalid tensor a")
	}
	if _, err := Compare(a, Tensor{N: 1, C: 1, H: 1, W: 1}, CompareEqual); err == nil {
		t.Fatalf("expected error for invalid tensor b")
	}
}

func TestLogicalOpsTruthinessAndBroadcast(t *testing.T) {
	// Values testing truthiness:
	// false: +0.0 (0x0000), -0.0 (0x8000)
	// true:  1.0, -2.5, +subnormal (0x0001), -subnormal (0x8001), +Inf, -Inf, QuietNaN
	vals := []uint16{
		fp16.PosZero,
		fp16.NegZero,
		fp16.FromFloat64(1.0),
		fp16.FromFloat64(-2.5),
		0x0001,
		0x8001,
		fp16.PosInf,
		fp16.NegInf,
		fp16.QuietNaN,
	}
	truthy := []bool{false, false, true, true, true, true, true, true, true}
	m := len(vals)

	// LogicalNot
	tIn := mkBitsTensor(t, 1, 1, 1, m, vals)
	notOut, err := LogicalNot(tIn)
	if err != nil {
		t.Fatalf("LogicalNot: %v", err)
	}
	for i := 0; i < m; i++ {
		want := boolToFP16(!truthy[i])
		if notOut.Data[i] != want {
			t.Fatalf("LogicalNot(0x%04x) = 0x%04x, want 0x%04x", vals[i], notOut.Data[i], want)
		}
	}

	// LogicalBin (and, or, xor) across full truth table with H x W broadcast
	a := mkBitsTensor(t, 1, 1, m, 1, vals)
	b := mkBitsTensor(t, 1, 1, 1, m, vals)
	for _, op := range []LogicalOp{LogicalAnd, LogicalOr, LogicalXor} {
		got, err := LogicalBin(a, b, op)
		if err != nil {
			t.Fatalf("LogicalBin(%s): %v", op, err)
		}
		if got.H != m || got.W != m {
			t.Fatalf("LogicalBin(%s) shape mismatch (%d,%d)", op, got.H, got.W)
		}
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				var wantBool bool
				switch op {
				case LogicalAnd:
					wantBool = truthy[i] && truthy[j]
				case LogicalOr:
					wantBool = truthy[i] || truthy[j]
				case LogicalXor:
					wantBool = truthy[i] != truthy[j]
				}
				want := boolToFP16(wantBool)
				if got.Data[got.Index(0, 0, i, j)] != want {
					t.Fatalf("%s(0x%04x, 0x%04x) = 0x%04x, want 0x%04x",
						op, vals[i], vals[j], got.Data[got.Index(0, 0, i, j)], want)
				}
			}
		}
	}

	// 4D broadcast with N > 1
	a4 := mkBitsTensor(t, 2, 1, 2, 1, []uint16{fp16.PosZero, fp16.FromFloat64(1.0), fp16.NegZero, fp16.FromFloat64(-3.0)})
	b4 := mkBitsTensor(t, 1, 3, 1, 2, []uint16{
		fp16.FromFloat64(1.0), fp16.PosZero,
		fp16.NegZero, fp16.FromFloat64(2.0),
		fp16.PosInf, fp16.NegZero,
	})
	xorOut, err := LogicalBin(a4, b4, LogicalXor)
	if err != nil {
		t.Fatalf("LogicalBin 4D xor: %v", err)
	}
	if xorOut.N != 2 || xorOut.C != 3 || xorOut.H != 2 || xorOut.W != 2 {
		t.Fatalf("unexpected 4D xor shape (%d,%d,%d,%d)", xorOut.N, xorOut.C, xorOut.H, xorOut.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 3; c++ {
			for h := 0; h < 2; h++ {
				for w := 0; w < 2; w++ {
					want := boolToFP16(fp16Truthy(a4.Data[a4.Index(n, 0, h, 0)]) != fp16Truthy(b4.Data[b4.Index(0, c, 0, w)]))
					if xorOut.Data[xorOut.Index(n, c, h, w)] != want {
						t.Fatalf("xor4D(%d,%d,%d,%d) mismatch", n, c, h, w)
					}
				}
			}
		}
	}

	// Negative tests
	if _, err := LogicalBin(a, b, LogicalOp("nand")); err == nil {
		t.Fatalf("expected error for unsupported logical op")
	}
	badH, _ := NewTensor(1, 1, 2, 1)
	if _, err := LogicalBin(a, badH, LogicalAnd); err == nil {
		t.Fatalf("expected error for incompatible H broadcast")
	}
	if _, err := LogicalNot(Tensor{N: 1, C: 1, H: 1, W: 1}); err == nil {
		t.Fatalf("expected error for invalid LogicalNot tensor")
	}
}

func TestWhereBroadcastAndBitIsolation(t *testing.T) {
	// 1. Exact bit preservation and ±Inf / NaN isolation in unselected branch.
	// cond has: +1.0 (true), +0.0 (false), -0.0 (false), -0.5 (true), +Inf (true), +0.0 (false)
	cond := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16True,
		fp16False,
		fp16.NegZero, // MUST select y!
		fp16.FromFloat64(-0.5),
		fp16.PosInf,
		fp16False,
	})
	x := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.NegZero,  // selected: preserve exact -0.0 bit pattern
		fp16.PosInf,   // unselected: must NOT contaminate y
		fp16.QuietNaN, // unselected: must NOT contaminate y
		0x7e42,        // selected: preserve exact NaN payload bits
		0x0001,        // selected: preserve exact subnormal bits
		fp16.NegInf,   // unselected: must NOT contaminate y
	})
	y := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.QuietNaN, // unselected: must NOT contaminate x
		fp16.FromFloat64(3.5),
		fp16.FromFloat64(-4.25),
		fp16.PosInf, // unselected: must NOT contaminate x
		fp16.NegInf, // unselected: must NOT contaminate x
		0xfe19,      // selected: preserve exact negative NaN payload bits
	})

	got, err := Where(cond, x, y)
	if err != nil {
		t.Fatalf("Where isolation: %v", err)
	}
	want := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.NegZero,
		fp16.FromFloat64(3.5),
		fp16.FromFloat64(-4.25),
		0x7e42,
		0x0001,
		0xfe19,
	})
	assertExactTensor(t, "Where isolation", got, want)

	// 2. Full 3-way 4D broadcasting:
	// cond=(2,1,1,3), x=(1,2,1,3), y=(1,1,2,1) -> (2,2,2,3)
	c3 := mkBitsTensor(t, 2, 1, 1, 3, []uint16{
		fp16True, fp16False, fp16.NegZero,
		fp16False, fp16.FromFloat64(2.0), fp16True,
	})
	x3 := mkBitsTensor(t, 1, 2, 1, 3, []uint16{
		0x3c00, 0x4000, 0x4200,
		0xbc00, 0xc000, 0xc200,
	})
	y3 := mkBitsTensor(t, 1, 1, 2, 1, []uint16{
		0x4400, // 4.0
		0xc400, // -4.0
	})
	got3, err := Where(c3, x3, y3)
	if err != nil {
		t.Fatalf("Where 3-way broadcast: %v", err)
	}
	if got3.N != 2 || got3.C != 2 || got3.H != 2 || got3.W != 3 {
		t.Fatalf("Where 3-way shape (%d,%d,%d,%d) != (2,2,2,3)", got3.N, got3.C, got3.H, got3.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 2; c++ {
			for h := 0; h < 2; h++ {
				for w := 0; w < 3; w++ {
					var wantBits uint16
					if fp16Truthy(c3.Data[c3.Index(n, 0, 0, w)]) {
						wantBits = x3.Data[x3.Index(0, c, 0, w)]
					} else {
						wantBits = y3.Data[y3.Index(0, 0, h, 0)]
					}
					if got3.Data[got3.Index(n, c, h, w)] != wantBits {
						t.Fatalf("Where3(%d,%d,%d,%d) = 0x%04x, want 0x%04x",
							n, c, h, w, got3.Data[got3.Index(n, c, h, w)], wantBits)
					}
				}
			}
		}
	}

	// Negative tests
	badW, _ := NewTensor(1, 1, 1, 4)
	if _, err := Where(c3, x3, badW); err == nil {
		t.Fatalf("expected error for incompatible 3-way W broadcast (3 vs 4)")
	}
	if _, err := Where(Tensor{N: 1, C: 1, H: 1, W: 1}, x3, y3); err == nil {
		t.Fatalf("expected error for invalid cond tensor")
	}
}

func TestArgMaxAndArgMinAxesTiesSpecials(t *testing.T) {
	// 1. All 4 axes (positive 0..3 and negative -4..-1)
	// Shape (2, 3, 2, 4) with distinct values
	x, _ := NewTensor(2, 3, 2, 4)
	vals := []float64{
		// n=0
		1, 5, 3, 2, 4, 0, 9, 6, // c=0: h=0 [1,5,3,2], h=1 [4,0,9,6]
		8, 2, 7, 1, 3, 10, 5, 4, // c=1: h=0 [8,2,7,1], h=1 [3,10,5,4]
		0, 6, 2, 11, 12, 1, 4, 3, // c=2: h=0 [0,6,2,11], h=1 [12,1,4,3]
		// n=1
		9, 4, 2, 8, 1, 7, 3, 15, // c=0: h=0 [9,4,2,8], h=1 [1,7,3,15]
		2, 13, 6, 0, 14, 5, 8, 2, // c=1: h=0 [2,13,6,0], h=1 [14,5,8,2]
		7, 3, 16, 1, 6, 2, 1, 10, // c=2: h=0 [7,3,16,1], h=1 [6,2,1,10]
	}
	for i, v := range vals {
		x.Data[i] = fp16.FromFloat64(v)
	}

	// Verify positive and negative axis equivalence for all 4 axes
	for _, ax := range []int{0, 1, 2, 3} {
		negAx := ax - 4
		maxPos, err := ArgMax(x, ax, true, false)
		if err != nil {
			t.Fatalf("ArgMax axis=%d: %v", ax, err)
		}
		maxNeg, err := ArgMax(x, negAx, true, false)
		if err != nil {
			t.Fatalf("ArgMax axis=%d: %v", negAx, err)
		}
		assertExactTensor(t, "ArgMax pos vs neg axis", maxPos, maxNeg)

		minPos, err := ArgMin(x, ax, true, false)
		if err != nil {
			t.Fatalf("ArgMin axis=%d: %v", ax, err)
		}
		minNeg, err := ArgMin(x, negAx, true, false)
		if err != nil {
			t.Fatalf("ArgMin axis=%d: %v", negAx, err)
		}
		assertExactTensor(t, "ArgMin pos vs neg axis", minPos, minNeg)
	}

	// Spot-check exact results along W (axis=3) and N (axis=0) and C (axis=1) and H (axis=2)
	maxW, _ := ArgMax(x, 3, true, false)
	assertExactTensor(t, "ArgMax W", maxW, mkF64Tensor(t, 2, 3, 2, 1, []float64{
		1, 2, // n=0 c=0
		0, 1, // n=0 c=1
		3, 0, // n=0 c=2
		0, 3, // n=1 c=0
		1, 0, // n=1 c=1
		2, 3, // n=1 c=2
	}))
	minW, _ := ArgMin(x, -1, true, false)
	assertExactTensor(t, "ArgMin W", minW, mkF64Tensor(t, 2, 3, 2, 1, []float64{
		0, 1, // n=0 c=0
		3, 0, // n=0 c=1
		0, 1, // n=0 c=2
		2, 0, // n=1 c=0
		3, 3, // n=1 c=1
		3, 2, // n=1 c=2
	}))
	maxN, _ := ArgMax(x, 0, true, false)
	if maxN.N != 1 || maxN.C != 3 || maxN.H != 2 || maxN.W != 4 {
		t.Fatalf("ArgMax N shape mismatch (%d,%d,%d,%d)", maxN.N, maxN.C, maxN.H, maxN.W)
	}
	// At (c=0,h=0,w=0): n=0 has 1, n=1 has 9 -> max index 1; at (c=0,h=0,w=1): n=0 has 5, n=1 has 4 -> 0
	if maxN.Data[maxN.Index(0, 0, 0, 0)] != fp16.FromFloat64(1) || maxN.Data[maxN.Index(0, 0, 0, 1)] != fp16.FromFloat64(0) {
		t.Fatalf("ArgMax N spot-check failed")
	}
	maxC, _ := ArgMax(x, 1, true, false)
	if maxC.N != 2 || maxC.C != 1 || maxC.H != 2 || maxC.W != 4 {
		t.Fatalf("ArgMax C shape mismatch")
	}
	// n=0,h=0,w=0: c=0(1),c=1(8),c=2(0) -> 1
	if maxC.Data[maxC.Index(0, 0, 0, 0)] != fp16.FromFloat64(1) {
		t.Fatalf("ArgMax C spot-check failed")
	}
	maxH, _ := ArgMax(x, 2, true, false)
	if maxH.N != 2 || maxH.C != 3 || maxH.H != 1 || maxH.W != 4 {
		t.Fatalf("ArgMax H shape mismatch")
	}
	// n=0,c=0,w=0: h=0(1),h=1(4) -> 1; n=0,c=0,w=1: h=0(5),h=1(0) -> 0
	if maxH.Data[maxH.Index(0, 0, 0, 0)] != fp16.FromFloat64(1) || maxH.Data[maxH.Index(0, 0, 0, 1)] != fp16.FromFloat64(0) {
		t.Fatalf("ArgMax H spot-check failed")
	}

	// 2. Ties with selectLastIndex = false vs true
	ties := mkF64Tensor(t, 1, 1, 1, 5, []float64{2, 5, -3, 5, -3})
	got, _ := ArgMax(ties, 3, true, false)
	assertExactTensor(t, "ArgMax tie first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{1}))
	got, _ = ArgMax(ties, 3, true, true)
	assertExactTensor(t, "ArgMax tie last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{3}))
	got, _ = ArgMin(ties, 3, true, false)
	assertExactTensor(t, "ArgMin tie first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{2}))
	got, _ = ArgMin(ties, 3, true, true)
	assertExactTensor(t, "ArgMin tie last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{4}))

	// 3. -0.0 and +0.0 ties
	zeroTiesMax := mkBitsTensor(t, 1, 1, 1, 4, []uint16{
		fp16.FromFloat64(-1.0),
		fp16.NegZero,
		fp16.PosZero,
		fp16.FromFloat64(-2.0),
	})
	got, _ = ArgMax(zeroTiesMax, 3, true, false)
	assertExactTensor(t, "ArgMax -0/+0 first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{1}))
	got, _ = ArgMax(zeroTiesMax, 3, true, true)
	assertExactTensor(t, "ArgMax -0/+0 last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{2}))

	zeroTiesMin := mkBitsTensor(t, 1, 1, 1, 4, []uint16{
		fp16.FromFloat64(1.0),
		fp16.PosZero,
		fp16.NegZero,
		fp16.FromFloat64(2.0),
	})
	got, _ = ArgMin(zeroTiesMin, 3, true, false)
	assertExactTensor(t, "ArgMin +0/-0 first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{1}))
	got, _ = ArgMin(zeroTiesMin, 3, true, true)
	assertExactTensor(t, "ArgMin +0/-0 last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{2}))

	// 4. ±Inf ordering & ties
	infT := mkBitsTensor(t, 1, 1, 1, 5, []uint16{
		fp16.NegInf,
		fp16.FromFloat64(0.0),
		fp16.PosInf,
		fp16.NegInf,
		fp16.PosInf,
	})
	got, _ = ArgMax(infT, 3, true, false)
	assertExactTensor(t, "ArgMax ±Inf first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{2}))
	got, _ = ArgMax(infT, 3, true, true)
	assertExactTensor(t, "ArgMax ±Inf last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{4}))
	got, _ = ArgMin(infT, 3, true, false)
	assertExactTensor(t, "ArgMin ±Inf first", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{0}))
	got, _ = ArgMin(infT, 3, true, true)
	assertExactTensor(t, "ArgMin ±Inf last", got, mkF64Tensor(t, 1, 1, 1, 1, []float64{3}))

	// 5. Boundary axis length 2048 succeeds, 2049 fails closed
	ok2048, _ := NewTensor(1, 1, 1, 2048)
	ok2048.Data[2047] = fp16.FromFloat64(10.0)
	ok2048.Data[2046] = fp16.FromFloat64(-10.0)
	got2048Max, err := ArgMax(ok2048, 3, true, false)
	if err != nil {
		t.Fatalf("ArgMax dim=2048 failed: %v", err)
	}
	if fp16.ToFloat64(got2048Max.Data[0]) != 2047.0 {
		t.Fatalf("ArgMax dim=2048 got %g, want 2047", fp16.ToFloat64(got2048Max.Data[0]))
	}
	got2048Min, err := ArgMin(ok2048, 3, true, false)
	if err != nil {
		t.Fatalf("ArgMin dim=2048 failed: %v", err)
	}
	if fp16.ToFloat64(got2048Min.Data[0]) != 2046.0 {
		t.Fatalf("ArgMin dim=2048 got %g, want 2046", fp16.ToFloat64(got2048Min.Data[0]))
	}

	tooBig, _ := NewTensor(1, 1, 1, 2049)
	if _, err := ArgMax(tooBig, 3, true, false); err == nil {
		t.Fatalf("expected ArgMax dim=2049 (> 2048) to fail closed")
	}
	if _, err := ArgMin(tooBig, 3, true, false); err == nil {
		t.Fatalf("expected ArgMin dim=2049 (> 2048) to fail closed")
	}

	// 6. Fail-closed checks: keepDims=false, out-of-range axis, NaN input
	if _, err := ArgMax(ties, 3, false, false); err == nil {
		t.Fatalf("expected ArgMax keepDims=false to fail closed")
	}
	if _, err := ArgMin(ties, 3, false, false); err == nil {
		t.Fatalf("expected ArgMin keepDims=false to fail closed")
	}
	for _, badAx := range []int{-5, 4, 99} {
		if _, err := ArgMax(ties, badAx, true, false); err == nil {
			t.Fatalf("expected ArgMax axis=%d to fail", badAx)
		}
		if _, err := ArgMin(ties, badAx, true, false); err == nil {
			t.Fatalf("expected ArgMin axis=%d to fail", badAx)
		}
	}
	nanFirst := mkBitsTensor(t, 1, 1, 1, 3, []uint16{fp16.QuietNaN, fp16.FromFloat64(1.0), fp16.FromFloat64(2.0)})
	nanLater := mkBitsTensor(t, 1, 1, 1, 3, []uint16{fp16.FromFloat64(1.0), fp16.QuietNaN, fp16.FromFloat64(2.0)})
	for _, nt := range []Tensor{nanFirst, nanLater} {
		if _, err := ArgMax(nt, 3, true, false); err == nil {
			t.Fatalf("expected ArgMax on NaN input to fail closed")
		}
		if _, err := ArgMin(nt, 3, true, true); err == nil {
			t.Fatalf("expected ArgMin on NaN input to fail closed")
		}
	}
}

func TestCastAllTargetsAndErrors(t *testing.T) {
	// 1. fp16 / float16 exact bit-preserving copy
	raw := mkBitsTensor(t, 1, 1, 2, 4, []uint16{
		fp16.PosZero, fp16.NegZero, 0x0001, 0x8001,
		fp16.PosInf, fp16.NegInf, 0x7e42, 0xfe19,
	})
	for _, tgt := range []string{"fp16", "float16", "FP16"} {
		got, err := Cast(raw, tgt)
		if err != nil {
			t.Fatalf("Cast(%s): %v", tgt, err)
		}
		assertExactTensor(t, "Cast "+tgt, got, raw)
		// Ensure returned slice does not alias input
		got.Data[0] = fp16True
		if raw.Data[0] != fp16.PosZero {
			t.Fatalf("Cast(%s) aliased input data slice", tgt)
		}
	}

	// 2. fp32 / float / float32 round-trip
	finiteAndInf := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.PosZero, fp16.NegZero, 0x0001, fp16.FromFloat64(-3.25), fp16.PosInf, fp16.NegInf,
	})
	for _, tgt := range []string{"fp32", "float", "float32"} {
		got, err := Cast(finiteAndInf, tgt)
		if err != nil {
			t.Fatalf("Cast(%s): %v", tgt, err)
		}
		assertExactTensor(t, "Cast "+tgt, got, finiteAndInf)
	}

	// 3. bool
	boolGot, err := Cast(raw, "bool")
	if err != nil {
		t.Fatalf("Cast(bool): %v", err)
	}
	assertExactTensor(t, "Cast bool", boolGot, mkBitsTensor(t, 1, 1, 2, 4, []uint16{
		fp16False, fp16False, fp16True, fp16True,
		fp16True, fp16True, fp16True, fp16True,
	}))

	// 4. Integer truncation toward zero for positive and negative fractions,
	// including -0.7 -> +0.0 (canonical zero, NOT -0.0).
	fracs := mkBitsTensor(t, 1, 1, 2, 4, []uint16{
		fp16.FromFloat64(2.9),
		fp16.FromFloat64(2.1),
		fp16.FromFloat64(0.9),
		fp16.NegZero,
		fp16.FromFloat64(-0.7),
		fp16.FromFloat64(-2.1),
		fp16.FromFloat64(-2.9),
		fp16.FromFloat64(-127.5),
	})
	wantInt := mkBitsTensor(t, 1, 1, 2, 4, []uint16{
		fp16.FromFloat64(2.0),
		fp16.FromFloat64(2.0),
		fp16.PosZero,
		fp16.PosZero,
		fp16.PosZero,
		fp16.FromFloat64(-2.0),
		fp16.FromFloat64(-2.0),
		fp16.FromFloat64(-127.0),
	})
	for _, tgt := range []string{"int8", "int16", "int32", "int64"} {
		got, err := Cast(fracs, tgt)
		if err != nil {
			t.Fatalf("Cast(%s) fracs: %v", tgt, err)
		}
		assertExactTensor(t, "Cast "+tgt, got, wantInt)
	}

	// uint8 truncation (including -0.5 -> +0.0 and 255.5 -> 255.0)
	u8In := mkF64Tensor(t, 1, 1, 1, 4, []float64{-0.5, 0.9, 42.75, 255.5})
	u8Got, err := Cast(u8In, "uint8")
	if err != nil {
		t.Fatalf("Cast(uint8): %v", err)
	}
	assertExactTensor(t, "Cast uint8", u8Got, mkBitsTensor(t, 1, 1, 1, 4, []uint16{
		fp16.PosZero,
		fp16.PosZero,
		fp16.FromFloat64(42.0),
		fp16.FromFloat64(255.0),
	}))

	// Range boundaries for int8, uint8, int16, int32, int64
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 2, []float64{-128.5, 127.5}), "int8"); err != nil {
		t.Fatalf("Cast(int8) exact boundaries failed: %v", err)
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{128.0}), "int8"); err == nil {
		t.Fatalf("expected Cast(int8) 128.0 to fail closed")
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{-129.0}), "int8"); err == nil {
		t.Fatalf("expected Cast(int8) -129.0 to fail closed")
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{-1.0}), "uint8"); err == nil {
		t.Fatalf("expected Cast(uint8) -1.0 to fail closed")
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{256.0}), "uint8"); err == nil {
		t.Fatalf("expected Cast(uint8) 256.0 to fail closed")
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 2, []float64{-32768.0, 32752.0}), "int16"); err != nil {
		t.Fatalf("Cast(int16) in-range failed: %v", err)
	}
	if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{32768.0}), "int16"); err == nil {
		t.Fatalf("expected Cast(int16) 32768.0 to fail closed")
	}
	// int32 and int64 cover full finite FP16 range [-65504, 65504]
	maxFP16 := mkF64Tensor(t, 1, 1, 1, 2, []float64{-65504.0, 65504.0})
	for _, tgt := range []string{"int32", "int64"} {
		got, err := Cast(maxFP16, tgt)
		if err != nil {
			t.Fatalf("Cast(%s) full fp16 range failed: %v", tgt, err)
		}
		assertExactTensor(t, "Cast "+tgt+" maxFP16", got, maxFP16)
	}

	// 5. Non-finite values (+Inf, -Inf, NaN) cast to any integer type MUST fail closed
	for _, badBits := range []uint16{fp16.PosInf, fp16.NegInf, fp16.QuietNaN} {
		badT := mkBitsTensor(t, 1, 1, 1, 1, []uint16{badBits})
		for _, tgt := range []string{"int8", "uint8", "int16", "int32", "int64"} {
			if _, err := Cast(badT, tgt); err == nil {
				t.Fatalf("expected Cast(0x%04x, %s) to fail closed", badBits, tgt)
			}
		}
	}

	// 6. Unsupported target types MUST fail closed
	for _, badTgt := range []string{"", "bfloat16", "string", "uint64", "complex64", "int4"} {
		if _, err := Cast(mkF64Tensor(t, 1, 1, 1, 1, []float64{1.0}), badTgt); err == nil {
			t.Fatalf("expected Cast to %q to fail closed", badTgt)
		}
	}
	// Invalid tensor
	if _, err := Cast(Tensor{N: 1, C: 1, H: 1, W: 1}, "fp16"); err == nil {
		t.Fatalf("expected Cast on invalid tensor to fail")
	}
}
