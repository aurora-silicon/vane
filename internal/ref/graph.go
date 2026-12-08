package ref

import (
	"encoding/json"
	"fmt"
	"math"
	"strings"

	"github.com/aurora-silicon/vane/internal/fp16"
)

// GraphInputSpec describes a network input surface in a multi-task graph JSON spec.
type GraphInputSpec struct {
	Name      string `json:"name"`
	C         int    `json:"c"`
	H         int    `json:"h"`
	W         int    `json:"w"`
	ShortName string `json:"short_name,omitempty"`
}

// GraphActSpec represents an activation field in graph JSON, accepting either a plain
// string ("gelu") or a parameterized object ({"name": "hard_sigmoid", "alpha": 0.2, ...}).
type GraphActSpec struct {
	Name   string   `json:"name"`
	Alpha  *float64 `json:"alpha,omitempty"`
	Beta   *float64 `json:"beta,omitempty"`
	Lo     *float64 `json:"lo,omitempty"`
	Hi     *float64 `json:"hi,omitempty"`
	Eps    *float64 `json:"eps,omitempty"`
	Scalar *float64 `json:"scalar,omitempty"`
}

// UnmarshalJSON accepts either a JSON string or a JSON object for GraphActSpec.
func (a *GraphActSpec) UnmarshalJSON(data []byte) error {
	var s string
	if err := json.Unmarshal(data, &s); err == nil {
		*a = GraphActSpec{Name: s}
		return nil
	}
	type alias GraphActSpec
	var obj alias
	if err := json.Unmarshal(data, &obj); err != nil {
		return err
	}
	*a = GraphActSpec(obj)
	return nil
}

// MarshalJSON emits a plain string when no parameters are set, or an object otherwise.
func (a GraphActSpec) MarshalJSON() ([]byte, error) {
	if a.Alpha == nil && a.Beta == nil && a.Lo == nil && a.Hi == nil && a.Eps == nil && a.Scalar == nil {
		return json.Marshal(a.Name)
	}
	type alias GraphActSpec
	return json.Marshal(alias(a))
}

// ToActSpec converts GraphActSpec to a normalized ActSpec with defaults matching the CLI.
func (a GraphActSpec) ToActSpec() (ActSpec, error) {
	low := strings.ToLower(a.Name)
	spec := ActSpec{Name: low}
	switch low {
	case "", "none", "relu", "copy", "relu6", "abs", "sign", "tanh", "erf", "sigmoid", "gelu", "silu", "exp2", "exp", "sqrt", "inverse", "log2":
		return spec, nil
	case "clip":
		if a.Lo == nil || a.Hi == nil {
			return spec, fmt.Errorf("clip requires both lo and hi")
		}
		spec.Lo, spec.Hi = *a.Lo, *a.Hi
		return spec, nil
	case "leaky_relu":
		spec.Alpha = 0.01
		if a.Alpha != nil {
			spec.Alpha = *a.Alpha
		}
		return spec, nil
	case "threshold":
		if a.Scalar != nil {
			spec.Scalar = *a.Scalar
		} else if a.Alpha != nil {
			spec.Scalar = *a.Alpha
		} else if a.Lo != nil {
			spec.Scalar = *a.Lo
		}
		return spec, nil
	case "thresholded_relu":
		spec.Alpha = 1.0
		if a.Alpha != nil {
			spec.Alpha = *a.Alpha
		} else if a.Scalar != nil {
			spec.Alpha = *a.Scalar
		} else if a.Lo != nil {
			spec.Alpha = *a.Lo
		}
		return spec, nil
	case "hard_sigmoid":
		spec.Alpha, spec.Beta = 0.2, 0.5
		if a.Alpha != nil {
			spec.Alpha = *a.Alpha
		}
		if a.Beta != nil {
			spec.Beta = *a.Beta
		}
		return spec, nil
	case "clamp_max":
		if a.Scalar != nil {
			spec.Scalar = *a.Scalar
		} else if a.Lo != nil {
			spec.Scalar = *a.Lo
		} else if a.Alpha != nil {
			spec.Scalar = *a.Alpha
		}
		return spec, nil
	case "clamp_min":
		if a.Scalar != nil {
			spec.Scalar = *a.Scalar
		} else if a.Hi != nil {
			spec.Scalar = *a.Hi
		} else if a.Alpha != nil {
			spec.Scalar = *a.Alpha
		}
		return spec, nil
	case "elu":
		spec.Alpha = 1.0
		if a.Alpha != nil {
			spec.Alpha = *a.Alpha
		}
		return spec, nil
	case "scaled_tanh":
		spec.Alpha, spec.Beta = 1.0, 1.0
		if a.Alpha != nil {
			spec.Alpha = *a.Alpha
		}
		if a.Beta != nil {
			spec.Beta = *a.Beta
		}
		return spec, nil
	case "rsqrt":
		if a.Eps != nil {
			spec.Eps = *a.Eps
		}
		return spec, nil
	default:
		return spec, fmt.Errorf("unknown activation %q", a.Name)
	}
}

// GraphQuantSpec represents optional native NE weight quantization metadata on
// conv1x1, linear, or dense conv3x3 nodes in graph.json.
type GraphQuantSpec struct {
	Format     string `json:"format"`
	Scales     string `json:"scales,omitempty"`
	ZeroPoints string `json:"zero_points,omitempty"`
	Palette    string `json:"palette,omitempty"`
}

// GraphNodeSpec describes one node in topological order inside a graph.json spec.
// Note: Bias is stored as json.RawMessage so the same JSON field name "bias" can hold
// a filename string or boolean on conv nodes, or a numeric scalar on PE chain nodes.
type GraphNodeSpec struct {
	ID              string          `json:"id"`
	Op              string          `json:"op"`
	Inputs          []string        `json:"inputs"`
	OutPlacement    string          `json:"out_placement,omitempty"`
	Mode            string          `json:"mode,omitempty"`
	Cin             int             `json:"cin,omitempty"`
	Cout            int             `json:"cout,omitempty"`
	K               int             `json:"k,omitempty"`
	N               int             `json:"n,omitempty"`
	Stride          int             `json:"stride,omitempty"`
	Pad             string          `json:"pad,omitempty"`
	Weights         string          `json:"weights,omitempty"`
	Quant           *GraphQuantSpec `json:"quant,omitempty"`
	Bias            json.RawMessage `json:"bias,omitempty"`
	HasBias         bool            `json:"has_bias,omitempty"`
	Relu            bool            `json:"relu,omitempty"`
	Act             *GraphActSpec   `json:"act,omitempty"`
	PeOp            string          `json:"pe_op,omitempty"`
	Alpha           *float64        `json:"alpha,omitempty"`
	Beta            *float64        `json:"beta,omitempty"`
	InScale         *float64        `json:"in_scale,omitempty"`
	Scale           *float64        `json:"scale,omitempty"`
	Scalar          *float64        `json:"scalar,omitempty"`
	KH              int             `json:"kh,omitempty"`
	KW              int             `json:"kw,omitempty"`
	SH              int             `json:"sh,omitempty"`
	SW              int             `json:"sw,omitempty"`
	DH              int             `json:"dh,omitempty"`
	DW              int             `json:"dw,omitempty"`
	PT              int             `json:"pt,omitempty"`
	PB              int             `json:"pb,omitempty"`
	PL              int             `json:"pl,omitempty"`
	PR              int             `json:"pr,omitempty"`
	Group           int             `json:"group,omitempty"`
	Strides         []int           `json:"strides,omitempty"`
	Dilations       []int           `json:"dilations,omitempty"`
	Pads            []int           `json:"pads,omitempty"`
	OutputPadding   []int           `json:"output_padding,omitempty"`
	ExcludePad      *bool           `json:"exclude_pad,omitempty"`
	ReduceOp        string          `json:"reduce_op,omitempty"`
	Axes            string          `json:"axes,omitempty"`
	Eps             *float64        `json:"eps,omitempty"`
	Perm            []int           `json:"perm,omitempty"`
	Begin           []int           `json:"begin,omitempty"`
	End             []int           `json:"end,omitempty"`
	Step            []int           `json:"step,omitempty"`
	Axis            *int            `json:"axis,omitempty"`
	OutShape        []int           `json:"out_shape,omitempty"`
	Blocksize       int             `json:"blocksize,omitempty"`
	ConstantValue   *float64        `json:"constant_value,omitempty"`
	Sizes           []int           `json:"sizes,omitempty"`
	Scales          []float64       `json:"scales,omitempty"`
	CoordMode       string          `json:"coord_mode,omitempty"`
	NearestMode     string          `json:"nearest_mode,omitempty"`
	Heads           int             `json:"heads,omitempty"`
	TransposeA      bool            `json:"transpose_a,omitempty"`
	TransposeB      bool            `json:"transpose_b,omitempty"`
	KeepDims        *bool           `json:"keepdims,omitempty"`
	SelectLastIndex bool            `json:"select_last_index,omitempty"`
	To              string          `json:"to,omitempty"`
	NumGroups       int             `json:"num_groups,omitempty"`
	Indices         []int           `json:"indices,omitempty"`
	Lambd           *float64        `json:"lambd,omitempty"`
	Gamma           *float64        `json:"gamma,omitempty"`
}

// EffectiveCin returns Cin if set, otherwise K (for linear nodes).
func (n GraphNodeSpec) EffectiveCin() int {
	if n.Cin > 0 {
		return n.Cin
	}
	return n.K
}

// EffectiveCout returns Cout if set, otherwise N (for linear nodes).
func (n GraphNodeSpec) EffectiveCout() int {
	if n.Cout > 0 {
		return n.Cout
	}
	return n.N
}

// ConvBiasSpec parses a conv node's Bias / HasBias fields, returning (wantsBias, path, err).
func (n GraphNodeSpec) ConvBiasSpec() (bool, string, error) {
	if len(n.Bias) == 0 || string(n.Bias) == "null" {
		return n.HasBias, "", nil
	}
	var b bool
	if err := json.Unmarshal(n.Bias, &b); err == nil {
		return b || n.HasBias, "", nil
	}
	var s string
	if err := json.Unmarshal(n.Bias, &s); err == nil {
		if s == "" {
			return n.HasBias, "", nil
		}
		return true, s, nil
	}
	return false, "", fmt.Errorf("node %q: conv 'bias' must be a path string or boolean", n.ID)
}

// PeBiasFloat parses a PE chain node's numeric Bias field (if present).
func (n GraphNodeSpec) PeBiasFloat() (*float64, error) {
	if len(n.Bias) == 0 || string(n.Bias) == "null" {
		return nil, nil
	}
	var v float64
	if err := json.Unmarshal(n.Bias, &v); err != nil {
		return nil, fmt.Errorf("node %q: PE 'bias' must be a number: %w", n.ID, err)
	}
	return &v, nil
}

// ResolveConvAct resolves a conv node's activation fields into (ActSpec, isFusedLut, error).
func (n GraphNodeSpec) ResolveConvAct() (ActSpec, bool, error) {
	if n.Act == nil || strings.ToLower(n.Act.Name) == "" {
		if n.Relu {
			return ActSpec{Name: "relu"}, false, nil
		}
		return ActSpec{Name: "none"}, false, nil
	}
	low := strings.ToLower(n.Act.Name)
	if low == "none" {
		if n.Relu {
			return ActSpec{}, false, fmt.Errorf("node %q: cannot combine relu=true with act=none", n.ID)
		}
		return ActSpec{Name: "none"}, false, nil
	}
	if low == "relu" {
		return ActSpec{Name: "relu"}, false, nil
	}
	if n.Relu {
		return ActSpec{}, false, fmt.Errorf("node %q: cannot combine relu=true with LUT act=%q", n.ID, n.Act.Name)
	}
	spec, err := n.Act.ToActSpec()
	if err != nil {
		return ActSpec{}, false, fmt.Errorf("node %q: %w", n.ID, err)
	}
	return spec, true, nil
}

// GraphSpec is the top-level multi-task DAG JSON specification shared with `vane compile-graph`.
type GraphSpec struct {
	Target      string           `json:"target"`
	Placement   string           `json:"placement,omitempty"`
	StripHeight json.RawMessage  `json:"strip_height,omitempty"`
	Inputs      []GraphInputSpec `json:"inputs"`
	Nodes       []GraphNodeSpec  `json:"nodes"`
}

// GraphNodeWeights supplies fp16 weights (or quantized weights) and optional fp16 bias for a conv node.
type GraphNodeWeights struct {
	Weights []uint16
	Bias    []uint16
	Quant   *QuantWeights
}

func graphF16CanonZero(v float64) uint16 {
	u := fp16.FromFloat64(v)
	if u == fp16.NegZero {
		return fp16.PosZero
	}
	return u
}

func scaledResizeDim(inDim int, scale float64, requireIntScale bool) (int, error) {
	if inDim <= 0 {
		return 0, fmt.Errorf("input dimension %d must be > 0", inDim)
	}
	if math.IsNaN(scale) || math.IsInf(scale, 0) || scale <= 0 {
		return 0, fmt.Errorf("scale %v must be finite and > 0", scale)
	}
	if requireIntScale {
		if scale < 1 || scale != math.Trunc(scale) || scale >= float64(math.MaxInt) {
			return 0, fmt.Errorf("nearest scale %v must be a positive integer", scale)
		}
		intScale := int(scale)
		outDim, ok := mulInt(inDim, intScale)
		if !ok || float64(inDim)*scale != float64(outDim) || outDim%inDim != 0 {
			return 0, fmt.Errorf("nearest scaled dimension %d * %v is not an exact integer multiple", inDim, scale)
		}
		return outDim, nil
	}
	prod := float64(inDim) * scale
	if math.IsNaN(prod) || math.IsInf(prod, 0) || prod < 1 || prod >= float64(math.MaxInt) {
		return 0, fmt.Errorf("scaled dimension %d * %v out of range", inDim, scale)
	}
	outDim := int(math.Floor(prod))
	if outDim < 1 || prod != float64(outDim) {
		return 0, fmt.Errorf("linear scaled dimension %d * %v = %v must be an exact integer", inDim, scale, prod)
	}
	return outDim, nil
}

func resolvePe1ChainParams(nd GraphNodeSpec) (inScale, bias, scale *uint16, err error) {
	optU16 := func(p *float64) *uint16 {
		if p == nil {
			return nil
		}
		u := graphF16CanonZero(*p)
		return &u
	}
	switch strings.ToLower(nd.PeOp) {
	case "linear":
		a := uint16(fp16.FromFloat64(1.0))
		if nd.Alpha != nil {
			a = graphF16CanonZero(*nd.Alpha)
		}
		b := uint16(fp16.PosZero)
		if nd.Beta != nil {
			b = graphF16CanonZero(*nd.Beta)
		}
		return &a, &b, nil, nil
	case "chain":
		pb, err := nd.PeBiasFloat()
		if err != nil {
			return nil, nil, nil, err
		}
		return optU16(nd.InScale), optU16(pb), optU16(nd.Scale), nil
	case "sadd":
		if nd.Scalar == nil {
			return nil, nil, nil, fmt.Errorf("node %q: sadd requires scalar", nd.ID)
		}
		b := graphF16CanonZero(*nd.Scalar)
		return nil, &b, nil, nil
	case "ssub":
		if nd.Scalar == nil {
			return nil, nil, nil, fmt.Errorf("node %q: ssub requires scalar", nd.ID)
		}
		sBits := graphF16CanonZero(*nd.Scalar)
		var b uint16
		if (sBits & 0x7fff) == 0 {
			b = fp16.PosZero
		} else {
			b = sBits ^ 0x8000
		}
		return nil, &b, nil, nil
	case "srsub":
		if nd.Scalar == nil {
			return nil, nil, nil, fmt.Errorf("node %q: srsub requires scalar", nd.ID)
		}
		negOne := fp16.FromFloat64(-1.0)
		b := graphF16CanonZero(*nd.Scalar)
		return &negOne, &b, nil, nil
	case "smul":
		if nd.Scalar == nil {
			return nil, nil, nil, fmt.Errorf("node %q: smul requires scalar", nd.ID)
		}
		a := graphF16CanonZero(*nd.Scalar)
		return nil, nil, &a, nil
	case "sdiv":
		if nd.Scalar == nil {
			return nil, nil, nil, fmt.Errorf("node %q: sdiv requires scalar", nd.ID)
		}
		raw := graphF16CanonZero(*nd.Scalar)
		if !fp16.IsFinite(raw) {
			return nil, nil, nil, fmt.Errorf("node %q: sdiv scalar must be finite fp16", nd.ID)
		}
		sv := fp16.ToFloat64(raw)
		if sv == 0 {
			return nil, nil, nil, fmt.Errorf("node %q: sdiv scalar cannot be zero", nd.ID)
		}
		inv := 1.0 / sv
		u := graphF16CanonZero(inv)
		if !fp16.IsFinite(u) {
			return nil, nil, nil, fmt.Errorf("node %q: sdiv reciprocal overflows fp16", nd.ID)
		}
		return nil, nil, &u, nil
	default:
		return nil, nil, nil, fmt.Errorf("node %q: unknown PE chain op %q", nd.ID, nd.PeOp)
	}
}

func peUnaryF64(op string, x Tensor) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	out, _ := NewTensor(x.N, x.C, x.H, x.W)
	switch op {
	case "abs":
		for i, h := range x.Data {
			out.Data[i] = fp16.FromFloat64(math.Abs(fp16.ToFloat64(h)))
		}
	case "square":
		for i, h := range x.Data {
			v := fp16.ToFloat64(h)
			out.Data[i] = fp16.FromFloat64(v * v)
		}
	default:
		return Tensor{}, fmt.Errorf("unsupported PE unary op %q", op)
	}
	return out, nil
}

func is1DTensor(t Tensor) bool {
	nonOne := 0
	for _, d := range [4]int{t.N, t.C, t.H, t.W} {
		if d != 1 {
			nonOne++
		}
	}
	return nonOne <= 1
}

func resolveGraphNormInputs(nd GraphNodeSpec, env map[string]Tensor, nodeWeights map[string]GraphNodeWeights) (Tensor, []uint16, []uint16, error) {
	switch len(nd.Inputs) {
	case 1:
		x, ok := env[nd.Inputs[0]]
		if !ok {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
		}
		nw, ok := nodeWeights[nd.ID]
		if !ok {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): missing weights (scale/bias)", nd.ID, nd.Op)
		}
		return x, nw.Weights, nw.Bias, nil
	case 3:
		x, ok0 := env[nd.Inputs[0]]
		if !ok0 {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
		}
		sT, ok1 := env[nd.Inputs[1]]
		if !ok1 {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[1])
		}
		bT, ok2 := env[nd.Inputs[2]]
		if !ok2 {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[2])
		}
		if nw, ok := nodeWeights[nd.ID]; ok && (len(nw.Weights) > 0 || len(nw.Bias) > 0) {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): scale/bias provided in both inputs and nodeWeights", nd.ID, nd.Op)
		}
		if !is1DTensor(sT) {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): scale input shape (%d,%d,%d,%d) must be 1D", nd.ID, nd.Op, sT.N, sT.C, sT.H, sT.W)
		}
		if !is1DTensor(bT) {
			return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): bias input shape (%d,%d,%d,%d) must be 1D", nd.ID, nd.Op, bT.N, bT.C, bT.H, bT.W)
		}
		return x, sT.Data, bT.Data, nil
	default:
		return Tensor{}, nil, nil, fmt.Errorf("node %q (%s): expected 1 or 3 inputs, got %d", nd.ID, nd.Op, len(nd.Inputs))
	}
}

func evalGraph(spec GraphSpec, inputs map[string]Tensor, nodeWeights map[string]GraphNodeWeights, exactHW bool) (Tensor, map[string]Tensor, error) {
	if len(spec.Inputs) < 1 || len(spec.Inputs) > 3 {
		return Tensor{}, nil, fmt.Errorf("graph must have 1..3 inputs, got %d", len(spec.Inputs))
	}
	if len(spec.Nodes) == 0 {
		return Tensor{}, nil, fmt.Errorf("graph must have at least 1 node")
	}

	env := make(map[string]Tensor, len(spec.Inputs)+len(spec.Nodes))
	for _, inp := range spec.Inputs {
		t, ok := inputs[inp.Name]
		if !ok {
			return Tensor{}, nil, fmt.Errorf("missing graph input tensor %q", inp.Name)
		}
		if err := t.Validate(); err != nil {
			return Tensor{}, nil, fmt.Errorf("invalid input tensor %q: %w", inp.Name, err)
		}
		if t.N != 1 || t.C != inp.C || t.H != inp.H || t.W != inp.W {
			return Tensor{}, nil, fmt.Errorf("input tensor %q shape (%d,%d,%d,%d) != spec (1,%d,%d,%d)",
				inp.Name, t.N, t.C, t.H, t.W, inp.C, inp.H, inp.W)
		}
		env[inp.Name] = t
	}

	var lastOut Tensor
	for _, nd := range spec.Nodes {
		if nd.ID == "" {
			return Tensor{}, nil, fmt.Errorf("graph node has empty id")
		}
		if _, exists := env[nd.ID]; exists {
			return Tensor{}, nil, fmt.Errorf("duplicate tensor/node id %q", nd.ID)
		}

		var out Tensor
		var err error
		switch strings.ToLower(nd.Op) {
		case "conv1x1", "linear":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			nw, ok := nodeWeights[nd.ID]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: missing weights", nd.ID)
			}
			cout := nd.EffectiveCout()
			if cout <= 0 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): cout/n must be > 0", nd.ID, nd.Op)
			}
			actSpec, isLut, errAct := nd.ResolveConvAct()
			if errAct != nil {
				return Tensor{}, nil, errAct
			}
			isQuant := nw.Quant != nil || (nd.Quant != nil && strings.ToLower(nd.Quant.Format) != "fp16")
			if isQuant {
				if nw.Quant == nil {
					return Tensor{}, nil, fmt.Errorf("node %q: spec declares quant=%q but GraphNodeWeights.Quant is nil", nd.ID, nd.Quant.Format)
				}
				if nd.Quant != nil && strings.ToLower(nd.Quant.Format) != strings.ToLower(nw.Quant.Format) {
					return Tensor{}, nil, fmt.Errorf("node %q: quant format mismatch spec=%q vs weights=%q", nd.ID, nd.Quant.Format, nw.Quant.Format)
				}
				if isLut {
					return Tensor{}, nil, fmt.Errorf("node %q: fused LUT activation is not supported with quantized weights", nd.ID)
				}
				out, err = EvalConv1x1Quant(x, *nw.Quant, cout, nw.Bias, actSpec.Name == "relu")
			} else if exactHW {
				if isLut {
					tbl, preScale, shift, errL := BuildLutTable(actSpec)
					if errL != nil {
						return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, errL)
					}
					out, err = Conv2d1x1Q1516Lut(x, nw.Weights, cout, nw.Bias, tbl, preScale, shift)
				} else {
					out, err = Conv2d1x1Q1516(x, nw.Weights, cout, nw.Bias, actSpec.Name == "relu")
				}
			} else {
				out, err = Conv2d1x1Act(x, nw.Weights, cout, nw.Bias, actSpec)
			}

		case "conv3x3":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (conv3x3): expected 1 input, got %d", nd.ID, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			nw, ok := nodeWeights[nd.ID]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: missing weights", nd.ID)
			}
			mode := strings.ToLower(nd.Mode)
			if mode == "" {
				mode = "dense"
			}
			groups := 1
			cout := nd.Cout
			switch mode {
			case "dense":
				groups = 1
			case "depthwise":
				groups = x.C
				if cout == 0 {
					cout = x.C
				}
			default:
				return Tensor{}, nil, fmt.Errorf("node %q: unsupported conv3x3 mode %q", nd.ID, nd.Mode)
			}
			stride := nd.Stride
			if stride == 0 {
				stride = 1
			}
			pad := strings.ToLower(nd.Pad)
			if pad == "" {
				pad = "same"
			}
			actSpec, isLut, errAct := nd.ResolveConvAct()
			if errAct != nil {
				return Tensor{}, nil, errAct
			}
			isQuant := nw.Quant != nil || (nd.Quant != nil && strings.ToLower(nd.Quant.Format) != "fp16")
			if isQuant {
				if nw.Quant == nil {
					return Tensor{}, nil, fmt.Errorf("node %q: spec declares quant=%q but GraphNodeWeights.Quant is nil", nd.ID, nd.Quant.Format)
				}
				if nd.Quant != nil && strings.ToLower(nd.Quant.Format) != strings.ToLower(nw.Quant.Format) {
					return Tensor{}, nil, fmt.Errorf("node %q: quant format mismatch spec=%q vs weights=%q", nd.ID, nd.Quant.Format, nw.Quant.Format)
				}
				if mode != "dense" {
					return Tensor{}, nil, fmt.Errorf("node %q: quantized conv3x3 only supports dense mode", nd.ID)
				}
				if isLut {
					return Tensor{}, nil, fmt.Errorf("node %q: fused LUT activation is not supported with quantized weights", nd.ID)
				}
				out, err = EvalConv3x3Quant(x, *nw.Quant, cout, nw.Bias, stride, pad, actSpec.Name == "relu")
			} else if exactHW {
				if isLut {
					tbl, preScale, shift, errL := BuildLutTable(actSpec)
					if errL != nil {
						return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, errL)
					}
					out, err = Conv2d3x3Q1516Lut(x, nw.Weights, cout, nw.Bias, stride, pad, groups, tbl, preScale, shift)
				} else {
					out, err = Conv2d3x3Q1516(x, nw.Weights, cout, nw.Bias, stride, pad, groups, actSpec.Name == "relu")
				}
			} else {
				out, err = Conv2d3x3PadAct(x, nw.Weights, cout, nw.Bias, stride, pad, groups, actSpec)
			}

		case "conv_transpose", "convtranspose":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			if nd.Relu || nd.Act != nil {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): fused activation (relu/act) is not supported on conv_transpose", nd.ID, nd.Op)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			nw, ok := nodeWeights[nd.ID]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: missing weights", nd.ID)
			}
			kh, kw := nd.KH, nd.KW
			if kh == 0 && nd.K > 0 {
				kh = nd.K
			}
			if kw == 0 && nd.K > 0 {
				kw = nd.K
			}
			sh, sw := nd.SH, nd.SW
			if len(nd.Strides) > 0 {
				if len(nd.Strides) != 2 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): strides must have length 2, got %d", nd.ID, nd.Op, len(nd.Strides))
				}
				if nd.Strides[0] <= 0 || nd.Strides[1] <= 0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): strides must be > 0, got %v", nd.ID, nd.Op, nd.Strides)
				}
				sh, sw = nd.Strides[0], nd.Strides[1]
			} else if sh == 0 && sw == 0 && nd.Stride > 0 {
				sh, sw = nd.Stride, nd.Stride
			}
			dh, dw := nd.DH, nd.DW
			if len(nd.Dilations) > 0 {
				if len(nd.Dilations) != 2 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): dilations must have length 2, got %d", nd.ID, nd.Op, len(nd.Dilations))
				}
				if nd.Dilations[0] <= 0 || nd.Dilations[1] <= 0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): dilations must be > 0, got %v", nd.ID, nd.Op, nd.Dilations)
				}
				dh, dw = nd.Dilations[0], nd.Dilations[1]
			}
			pt, pl, pb, pr := nd.PT, nd.PL, nd.PB, nd.PR
			if len(nd.Pads) > 0 {
				if len(nd.Pads) != 4 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): pads must have length 4, got %d", nd.ID, nd.Op, len(nd.Pads))
				}
				pt, pl, pb, pr = nd.Pads[0], nd.Pads[1], nd.Pads[2], nd.Pads[3]
			}
			opH, opW := 0, 0
			if len(nd.OutputPadding) > 0 {
				if len(nd.OutputPadding) != 2 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): output_padding must have length 2, got %d", nd.ID, nd.Op, len(nd.OutputPadding))
				}
				opH, opW = nd.OutputPadding[0], nd.OutputPadding[1]
			}
			ctSpec := ConvTransposeSpec{
				Cout:  nd.Cout,
				KH:    kh,
				KW:    kw,
				SH:    sh,
				SW:    sw,
				DH:    dh,
				DW:    dw,
				PT:    pt,
				PL:    pl,
				PB:    pb,
				PR:    pr,
				OpH:   opH,
				OpW:   opW,
				Group: nd.Group,
			}
			if exactHW {
				out, err = ConvTranspose2dQ1516(x, nw.Weights, nw.Bias, ctSpec)
			} else {
				out, err = ConvTranspose2d(x, nw.Weights, nw.Bias, ctSpec)
			}

		case "pe":
			peOp := strings.ToLower(nd.PeOp)
			switch peOp {
			case "abs", "square":
				if len(nd.Inputs) != 1 {
					return Tensor{}, nil, fmt.Errorf("node %q (pe %s): expected 1 input", nd.ID, peOp)
				}
				x, ok := env[nd.Inputs[0]]
				if !ok {
					return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
				}
				if exactHW {
					out, err = PeUnary(peOp, x)
				} else {
					out, err = peUnaryF64(peOp, x)
				}
			case "linear", "chain", "sadd", "ssub", "srsub", "smul", "sdiv":
				if len(nd.Inputs) != 1 {
					return Tensor{}, nil, fmt.Errorf("node %q (pe %s): expected 1 input", nd.ID, peOp)
				}
				x, ok := env[nd.Inputs[0]]
				if !ok {
					return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
				}
				inSc, b, sc, errP := resolvePe1ChainParams(nd)
				if errP != nil {
					return Tensor{}, nil, errP
				}
				if exactHW {
					out, err = PeChain(x, inSc, b, sc)
				} else {
					out, err = PeChainF64(x, inSc, b, sc)
				}
			case "add", "sub", "rsub", "mul", "max", "min":
				if len(nd.Inputs) != 2 {
					return Tensor{}, nil, fmt.Errorf("node %q (pe %s): expected 2 inputs", nd.ID, peOp)
				}
				x, ok1 := env[nd.Inputs[0]]
				if !ok1 {
					return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
				}
				z, ok2 := env[nd.Inputs[1]]
				if !ok2 {
					return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[1])
				}
				if exactHW {
					out, err = PeBinary(peOp, x, z, false)
				} else {
					out, err = PeBinaryF64(peOp, x, z, false)
				}
			default:
				return Tensor{}, nil, fmt.Errorf("node %q: unknown pe_op %q", nd.ID, nd.PeOp)
			}

		case "lut":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (lut): expected 1 input", nd.ID)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			if nd.Act == nil || nd.Act.Name == "" {
				return Tensor{}, nil, fmt.Errorf("node %q (lut): missing act field", nd.ID)
			}
			actSpec, errA := nd.Act.ToActSpec()
			if errA != nil {
				return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, errA)
			}
			if exactHW {
				switch actSpec.Name {
				case "relu":
					out, err = Relu(x)
				case "copy":
					cp := make([]uint16, len(x.Data))
					copy(cp, x.Data)
					out = Tensor{N: x.N, C: x.C, H: x.H, W: x.W, Data: cp}
				default:
					tbl, preScale, shift, errL := BuildLutTable(actSpec)
					if errL != nil {
						return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, errL)
					}
					out, err = ApplyLutTensor(x, tbl, preScale, shift)
				}
			} else {
				out, err = ApplyActF64(x, actSpec)
			}

		case "max_pool", "avg_pool":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input", nd.ID, nd.Op)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			excl := true
			if nd.ExcludePad != nil {
				excl = *nd.ExcludePad
			}
			pspec := PoolSpec{
				Op:         strings.ToLower(nd.Op),
				KH:         nd.KH,
				KW:         nd.KW,
				SH:         nd.SH,
				SW:         nd.SW,
				Pad:        nd.Pad,
				PT:         nd.PT,
				PB:         nd.PB,
				PL:         nd.PL,
				PR:         nd.PR,
				ExcludePad: excl,
			}
			out, err = EvalPool(x, pspec)

		case "reduce":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (reduce): expected 1 input", nd.ID)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			rc, rh, rw, errAx := ParseReduceAxes(nd.Axes)
			if errAx != nil {
				return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, errAx)
			}
			eps := 0.0
			if nd.Eps != nil {
				eps = *nd.Eps
			}
			out, err = EvalReduce(x, ReduceSpec{
				Op:      nd.ReduceOp,
				ReduceC: rc,
				ReduceH: rh,
				ReduceW: rw,
				Eps:     eps,
			})

		case "transpose":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (transpose): expected 1 input", nd.ID)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			if len(nd.Perm) != 4 {
				return Tensor{}, nil, fmt.Errorf("node %q (transpose): perm must have length 4", nd.ID)
			}
			out, err = Transpose(x, [4]int{nd.Perm[0], nd.Perm[1], nd.Perm[2], nd.Perm[3]})

		case "slice":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (slice): expected 1 input", nd.ID)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			if len(nd.Begin) != 4 || len(nd.End) != 4 {
				return Tensor{}, nil, fmt.Errorf("node %q (slice): begin and end must each have length 4", nd.ID)
			}
			step := [4]int{1, 1, 1, 1}
			if len(nd.Step) > 0 {
				if len(nd.Step) != 4 {
					return Tensor{}, nil, fmt.Errorf("node %q (slice): step must have length 4", nd.ID)
				}
				step = [4]int{nd.Step[0], nd.Step[1], nd.Step[2], nd.Step[3]}
			}
			out, err = Slice(x, [4]int{nd.Begin[0], nd.Begin[1], nd.Begin[2], nd.Begin[3]}, [4]int{nd.End[0], nd.End[1], nd.End[2], nd.End[3]}, step)

		case "concat":
			if len(nd.Inputs) < 2 {
				return Tensor{}, nil, fmt.Errorf("node %q (concat): expected >= 2 inputs", nd.ID)
			}
			if nd.Axis == nil {
				return Tensor{}, nil, fmt.Errorf("node %q (concat): missing required field 'axis'", nd.ID)
			}
			inTs := make([]Tensor, len(nd.Inputs))
			for idx, name := range nd.Inputs {
				t, ok := env[name]
				if !ok {
					return Tensor{}, nil, fmt.Errorf("node %q (concat): unknown input %q", nd.ID, name)
				}
				inTs[idx] = t
			}
			out, err = Concat(inTs, *nd.Axis)

		case "reshape":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (reshape): expected 1 input", nd.ID)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			var osh [4]int
			if len(nd.OutShape) == 4 {
				osh = [4]int{nd.OutShape[0], nd.OutShape[1], nd.OutShape[2], nd.OutShape[3]}
			} else if len(nd.OutShape) == 3 {
				osh = [4]int{1, nd.OutShape[0], nd.OutShape[1], nd.OutShape[2]}
			} else {
				return Tensor{}, nil, fmt.Errorf("node %q (reshape): out_shape must have length 4 or 3, got %d", nd.ID, len(nd.OutShape))
			}
			out, err = Reshape(x, osh)

		case "depth_to_space", "depthtospace":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input", nd.ID, nd.Op)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			out, err = DepthToSpace(x, nd.Blocksize, nd.Mode)

		case "space_to_depth", "spacetodepth":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input", nd.ID, nd.Op)
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			out, err = SpaceToDepth(x, nd.Blocksize)

		case "pad":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (pad): expected 1 input, got %d", nd.ID, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			pt, pl, pb, pr := nd.PT, nd.PL, nd.PB, nd.PR
			if len(nd.Pads) > 0 {
				switch len(nd.Pads) {
				case 4:
					pt, pl, pb, pr = nd.Pads[0], nd.Pads[1], nd.Pads[2], nd.Pads[3]
				case 8:
					if nd.Pads[0] != 0 || nd.Pads[1] != 0 || nd.Pads[4] != 0 || nd.Pads[5] != 0 {
						return Tensor{}, nil, fmt.Errorf("node %q (pad): only spatial (H,W) padding is supported, got 8-elem pads %v", nd.ID, nd.Pads)
					}
					pt, pl, pb, pr = nd.Pads[2], nd.Pads[3], nd.Pads[6], nd.Pads[7]
				default:
					return Tensor{}, nil, fmt.Errorf("node %q (pad): pads must have length 4 or 8, got %d", nd.ID, len(nd.Pads))
				}
			}
			constVal := 0.0
			if nd.ConstantValue != nil {
				constVal = *nd.ConstantValue
			} else if nd.Scalar != nil {
				constVal = *nd.Scalar
			}
			out, err = Pad2d(x, pt, pl, pb, pr, nd.Mode, constVal)

		case "resize", "upsample":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q: unknown input %q", nd.ID, nd.Inputs[0])
			}
			mode := strings.ToLower(nd.Mode)
			if mode == "" {
				mode = "nearest"
			}
			if mode != "nearest" && mode != "linear" {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unsupported mode %q (expected \"nearest\" or \"linear\")", nd.ID, nd.Op, nd.Mode)
			}
			hasSizes := len(nd.Sizes) > 0
			hasScales := len(nd.Scales) > 0
			hasSHSW := nd.SH != 0 || nd.SW != 0
			if hasSizes && hasScales {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): sizes and scales are mutually exclusive", nd.ID, nd.Op)
			}
			if (hasSizes || hasScales) && hasSHSW {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): cannot combine sh/sw with sizes or scales", nd.ID, nd.Op)
			}
			var outH, outW int
			switch {
			case hasSizes:
				switch len(nd.Sizes) {
				case 2:
					outH, outW = nd.Sizes[0], nd.Sizes[1]
				case 4:
					if nd.Sizes[0] != x.N || nd.Sizes[1] != x.C {
						return Tensor{}, nil, fmt.Errorf("node %q (%s): sizes %v incompatible with input (%d,%d,%d,%d)",
							nd.ID, nd.Op, nd.Sizes, x.N, x.C, x.H, x.W)
					}
					outH, outW = nd.Sizes[2], nd.Sizes[3]
				default:
					return Tensor{}, nil, fmt.Errorf("node %q (%s): sizes must have length 2 or 4, got %d", nd.ID, nd.Op, len(nd.Sizes))
				}
			case hasScales:
				var scaleH, scaleW float64
				switch len(nd.Scales) {
				case 2:
					scaleH, scaleW = nd.Scales[0], nd.Scales[1]
				case 4:
					if math.IsNaN(nd.Scales[0]) || math.IsInf(nd.Scales[0], 0) || nd.Scales[0] != 1.0 ||
						math.IsNaN(nd.Scales[1]) || math.IsInf(nd.Scales[1], 0) || nd.Scales[1] != 1.0 {
						return Tensor{}, nil, fmt.Errorf("node %q (%s): only spatial (H,W) scaling is supported, got N/C scales (%v,%v)",
							nd.ID, nd.Op, nd.Scales[0], nd.Scales[1])
					}
					scaleH, scaleW = nd.Scales[2], nd.Scales[3]
				default:
					return Tensor{}, nil, fmt.Errorf("node %q (%s): scales must have length 2 or 4, got %d", nd.ID, nd.Op, len(nd.Scales))
				}
				requireIntScale := mode == "nearest"
				var errS error
				outH, errS = scaledResizeDim(x.H, scaleH, requireIntScale)
				if errS != nil {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): H %w", nd.ID, nd.Op, errS)
				}
				outW, errS = scaledResizeDim(x.W, scaleW, requireIntScale)
				if errS != nil {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): W %w", nd.ID, nd.Op, errS)
				}
			case hasSHSW:
				sh, sw := nd.SH, nd.SW
				if sh < 0 || sw < 0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): sh/sw must be >= 0, got (%d,%d)", nd.ID, nd.Op, sh, sw)
				}
				if sh == 0 {
					sh = 1
				}
				if sw == 0 {
					sw = 1
				}
				var okH, okW bool
				outH, okH = mulInt(x.H, sh)
				outW, okW = mulInt(x.W, sw)
				if !okH || !okW {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): scaled spatial dims (%d*%d, %d*%d) overflow int",
						nd.ID, nd.Op, x.H, sh, x.W, sw)
				}
			default:
				return Tensor{}, nil, fmt.Errorf("node %q (%s): requires one of sizes, scales, or sh/sw", nd.ID, nd.Op)
			}

			coordMode := nd.CoordMode
			nearestMode := nd.NearestMode
			if strings.ToLower(nd.Op) == "upsample" {
				if coordMode == "" {
					coordMode = "asymmetric"
				}
				if nearestMode == "" {
					nearestMode = "floor"
				}
			}
			switch mode {
			case "nearest":
				out, err = ResizeNearest(x, outH, outW, coordMode, nearestMode)
			case "linear":
				out, err = ResizeLinear(x, outH, outW, coordMode)
			}

		case "matmul":
			if len(nd.Inputs) != 2 {
				return Tensor{}, nil, fmt.Errorf("node %q (matmul): expected 2 inputs, got %d", nd.ID, len(nd.Inputs))
			}
			a, ok1 := env[nd.Inputs[0]]
			if !ok1 {
				return Tensor{}, nil, fmt.Errorf("node %q (matmul): unknown input %q", nd.ID, nd.Inputs[0])
			}
			b, ok2 := env[nd.Inputs[1]]
			if !ok2 {
				return Tensor{}, nil, fmt.Errorf("node %q (matmul): unknown input %q", nd.ID, nd.Inputs[1])
			}
			heads := nd.Heads
			if heads == 0 {
				heads = 1
			}
			out, err = EvalMatmul(a, b, MatmulSpec{
				Heads:      heads,
				TransposeA: nd.TransposeA,
				TransposeB: nd.TransposeB,
				Scale:      nd.Scale,
			}, exactHW)

		case "equal", "greater", "less", "greater_or_equal", "greaterorequal", "less_or_equal", "lessorequal":
			if len(nd.Inputs) != 2 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 2 inputs, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			a, ok1 := env[nd.Inputs[0]]
			if !ok1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			b, ok2 := env[nd.Inputs[1]]
			if !ok2 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[1])
			}
			out, err = Compare(a, b, CompareOp(strings.ToLower(nd.Op)))

		case "and", "or", "xor":
			if len(nd.Inputs) != 2 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 2 inputs, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			a, ok1 := env[nd.Inputs[0]]
			if !ok1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			b, ok2 := env[nd.Inputs[1]]
			if !ok2 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[1])
			}
			out, err = LogicalBin(a, b, LogicalOp(strings.ToLower(nd.Op)))

		case "not":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = LogicalNot(x)

		case "where":
			if len(nd.Inputs) != 3 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 3 inputs, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			cond, ok0 := env[nd.Inputs[0]]
			if !ok0 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			x, ok1 := env[nd.Inputs[1]]
			if !ok1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[1])
			}
			y, ok2 := env[nd.Inputs[2]]
			if !ok2 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[2])
			}
			out, err = Where(cond, x, y)

		case "argmax", "arg_max", "argmin", "arg_min":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			axis := 0
			if nd.Axis != nil {
				axis = *nd.Axis
			}
			keepDims := true
			if nd.KeepDims != nil {
				keepDims = *nd.KeepDims
			}
			lowOp := strings.ToLower(nd.Op)
			if lowOp == "argmax" || lowOp == "arg_max" {
				out, err = ArgMax(x, axis, keepDims, nd.SelectLastIndex)
			} else {
				out, err = ArgMin(x, axis, keepDims, nd.SelectLastIndex)
			}

		case "cast":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			if strings.TrimSpace(nd.To) == "" {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): missing required field 'to'", nd.ID, nd.Op)
			}
			out, err = Cast(x, nd.To)

		case "instance_norm", "instancenorm", "instance_normalization", "instancenormalization":
			x, scale, bias, errN := resolveGraphNormInputs(nd, env, nodeWeights)
			if errN != nil {
				return Tensor{}, nil, errN
			}
			eps := 1e-5
			if nd.Eps != nil {
				eps = *nd.Eps
			}
			out, err = InstanceNormalization(x, scale, bias, eps)

		case "group_norm", "groupnorm", "group_normalization", "groupnormalization":
			x, scale, bias, errN := resolveGraphNormInputs(nd, env, nodeWeights)
			if errN != nil {
				return Tensor{}, nil, errN
			}
			if nd.NumGroups != 0 && nd.Group != 0 && nd.NumGroups != nd.Group {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): conflicting num_groups=%d and group=%d", nd.ID, nd.Op, nd.NumGroups, nd.Group)
			}
			numGroups := nd.NumGroups
			if numGroups == 0 {
				numGroups = nd.Group
			}
			eps := 1e-5
			if nd.Eps != nil {
				eps = *nd.Eps
			}
			out, err = GroupNormalization(x, scale, bias, numGroups, eps)

		case "global_max_pool", "globalmaxpool":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = GlobalMaxPool(x)

		case "log_softmax", "logsoftmax":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			axis := -1
			if nd.Axis != nil {
				axis = *nd.Axis
			}
			out, err = LogSoftmax(x, axis)

		case "hard_swish", "hardswish":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = HardSwish(x)

		case "mish":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = Mish(x)

		case "prelu", "p_relu":
			switch len(nd.Inputs) {
			case 2:
				x, ok0 := env[nd.Inputs[0]]
				if !ok0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
				}
				slope, ok1 := env[nd.Inputs[1]]
				if !ok1 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[1])
				}
				if nw, ok := nodeWeights[nd.ID]; ok && len(nw.Weights) > 0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): slope provided in both inputs and nodeWeights", nd.ID, nd.Op)
				}
				out, err = PRelu(x, slope)
			case 1:
				x, ok := env[nd.Inputs[0]]
				if !ok {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
				}
				nw, ok := nodeWeights[nd.ID]
				if !ok || len(nw.Weights) == 0 {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): missing slope weights", nd.ID, nd.Op)
				}
				var slope Tensor
				switch len(nw.Weights) {
				case 1:
					slope = Tensor{N: 1, C: 1, H: 1, W: 1, Data: nw.Weights}
				case x.C:
					slope = Tensor{N: 1, C: x.C, H: 1, W: 1, Data: nw.Weights}
				case len(x.Data):
					slope = Tensor{N: x.N, C: x.C, H: x.H, W: x.W, Data: nw.Weights}
				default:
					return Tensor{}, nil, fmt.Errorf("node %q (%s): slope weights length %d must be 1, C (%d), or total (%d)",
						nd.ID, nd.Op, len(nw.Weights), x.C, len(x.Data))
				}
				out, err = PRelu(x, slope)
			default:
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 or 2 inputs, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}

		case "selu":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			alpha := DefaultSeluAlpha
			if nd.Alpha != nil {
				alpha = *nd.Alpha
			}
			gamma := DefaultSeluGamma
			if nd.Gamma != nil {
				gamma = *nd.Gamma
			}
			out, err = Selu(x, alpha, gamma)

		case "celu":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			alpha := 1.0
			if nd.Alpha != nil {
				alpha = *nd.Alpha
			}
			out, err = Celu(x, alpha)

		case "softsign", "soft_sign":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = Softsign(x)

		case "shrink":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			bias := 0.0
			if trimmed := strings.TrimSpace(string(nd.Bias)); len(trimmed) > 0 && trimmed != "null" {
				if errB := json.Unmarshal(nd.Bias, &bias); errB != nil {
					return Tensor{}, nil, fmt.Errorf("node %q (%s): 'bias' must be a number: %w", nd.ID, nd.Op, errB)
				}
			}
			lambd := 0.5
			if nd.Lambd != nil {
				lambd = *nd.Lambd
			}
			out, err = Shrink(x, bias, lambd)

		case "gather":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			axis := 0
			if nd.Axis != nil {
				axis = *nd.Axis
			}
			out, err = Gather(x, axis, nd.Indices)

		case "identity", "dropout":
			if len(nd.Inputs) != 1 {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): expected 1 input, got %d", nd.ID, nd.Op, len(nd.Inputs))
			}
			x, ok := env[nd.Inputs[0]]
			if !ok {
				return Tensor{}, nil, fmt.Errorf("node %q (%s): unknown input %q", nd.ID, nd.Op, nd.Inputs[0])
			}
			out, err = NewTensor(x.N, x.C, x.H, x.W)
			if err == nil {
				copy(out.Data, x.Data)
			}

		default:
			return Tensor{}, nil, fmt.Errorf("node %q: unsupported op %q", nd.ID, nd.Op)
		}

		if err != nil {
			return Tensor{}, nil, fmt.Errorf("node %q: %w", nd.ID, err)
		}
		env[nd.ID] = out
		lastOut = out
	}

	return lastOut, env, nil
}

// EvalGraph evaluates a multi-task DAG using hardware-accurate operator models
// (including native quantized conv1x1/linear/conv3x3 weight dequantization).
func EvalGraph(spec GraphSpec, inputs map[string]Tensor, nodeWeights map[string]GraphNodeWeights) (Tensor, map[string]Tensor, error) {
	return evalGraph(spec, inputs, nodeWeights, true)
}

// EvalGraphQ1516 evaluates a multi-task DAG using the exact hardware arithmetic models:
// Q15.16 NE conv accumulation, 128-byte NE LUT interpolation, and H17 PE RNA16PE rounding.
func EvalGraphQ1516(spec GraphSpec, inputs map[string]Tensor, nodeWeights map[string]GraphNodeWeights) (Tensor, map[string]Tensor, error) {
	return evalGraph(spec, inputs, nodeWeights, true)
}

// EvalGraphF64 evaluates a multi-task DAG using analytical float64 operators rounded to fp16
// at each node boundary.
func EvalGraphF64(spec GraphSpec, inputs map[string]Tensor, nodeWeights map[string]GraphNodeWeights) (Tensor, map[string]Tensor, error) {
	return evalGraph(spec, inputs, nodeWeights, false)
}
