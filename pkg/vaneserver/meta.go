package vaneserver

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
)

// TensorMeta describes one named runtime graph input or output tensor packed
// contiguously inside a VaneServer SHM_SLOT input or output window.
type TensorMeta struct {
	Name  string `json:"name"`
	Bytes int    `json:"bytes"`
}

// Meta describes the static SHM_SLOT geometry, compile-time FP16 input-domain
// guards, and ordered input/output tensor metadata emitted by
// `vane compile-server-elf --json`.
type Meta struct {
	Target     string       `json:"target"`
	Stages     int          `json:"stages"`
	Bytes      int          `json:"bytes,omitempty"`
	Out        string       `json:"out,omitempty"`
	NumSlots   int          `json:"num_slots"`
	InOffset   int          `json:"in_offset"`
	InBytes    int          `json:"in_bytes"`
	OutOffset  int          `json:"out_offset"`
	OutBytes   int          `json:"out_bytes"`
	SlotStride int          `json:"slot_stride"`
	TotalSize  int          `json:"total_size"`
	ReqNonNaN  bool         `json:"req_non_nan"`
	ReqNeNorm  bool         `json:"req_ne_norm"`
	Inputs     []TensorMeta `json:"inputs,omitempty"`
	Outputs    []TensorMeta `json:"outputs,omitempty"`
}

// LoadMeta reads, parses, and validates a VaneServer metadata JSON file.
func LoadMeta(path string) (Meta, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return Meta{}, fmt.Errorf("vaneserver: read meta %q: %w", path, err)
	}
	meta, err := ParseMeta(data)
	if err != nil {
		return Meta{}, fmt.Errorf("vaneserver: parse meta %q: %w", path, err)
	}
	return meta, nil
}

// ParseMeta decodes and validates a VaneServer metadata JSON payload.
func ParseMeta(data []byte) (Meta, error) {
	var m Meta
	if err := json.Unmarshal(data, &m); err != nil {
		return Meta{}, fmt.Errorf("vaneserver: decode meta json: %w", err)
	}
	if err := m.Validate(); err != nil {
		return Meta{}, err
	}
	return m, nil
}

// Validate checks that m defines a valid, 16 KiB-aligned, non-overlapping
// ping-pong SHM_SLOT layout and consistent input/output tensor byte sums.
func (m Meta) Validate() error {
	if m.Stages < 0 {
		return fmt.Errorf("vaneserver: invalid stages %d (must be >= 0)", m.Stages)
	}
	if m.NumSlots < 2 {
		return fmt.Errorf("vaneserver: invalid num_slots %d (must be >= 2)", m.NumSlots)
	}
	if uint64(m.NumSlots) > math.MaxUint32 {
		return fmt.Errorf("vaneserver: invalid num_slots %d (exceeds uint32 max)", m.NumSlots)
	}
	if m.InBytes <= 0 {
		return fmt.Errorf("vaneserver: invalid in_bytes %d (must be > 0)", m.InBytes)
	}
	if m.OutBytes <= 0 {
		return fmt.Errorf("vaneserver: invalid out_bytes %d (must be > 0)", m.OutBytes)
	}
	if m.SlotStride <= 0 {
		return fmt.Errorf("vaneserver: invalid slot_stride %d (must be > 0)", m.SlotStride)
	}
	if m.TotalSize <= 0 {
		return fmt.Errorf("vaneserver: invalid total_size %d (must be > 0)", m.TotalSize)
	}
	if m.TotalSize%PageSize16K != 0 {
		return fmt.Errorf("vaneserver: total_size %d is not a multiple of %d", m.TotalSize, PageSize16K)
	}
	if m.InOffset < 0 {
		return fmt.Errorf("vaneserver: invalid in_offset %d (must be >= 0)", m.InOffset)
	}
	if m.OutOffset < 0 {
		return fmt.Errorf("vaneserver: invalid out_offset %d (must be >= 0)", m.OutOffset)
	}
	if m.InOffset > m.SlotStride || m.InBytes > m.SlotStride-m.InOffset {
		return fmt.Errorf("vaneserver: input window [%d, %d) exceeds slot_stride %d",
			m.InOffset, uint64(m.InOffset)+uint64(m.InBytes), m.SlotStride)
	}
	if m.OutOffset > m.SlotStride || m.OutBytes > m.SlotStride-m.OutOffset {
		return fmt.Errorf("vaneserver: output window [%d, %d) exceeds slot_stride %d",
			m.OutOffset, uint64(m.OutOffset)+uint64(m.OutBytes), m.SlotStride)
	}
	inEnd := m.InOffset + m.InBytes
	outEnd := m.OutOffset + m.OutBytes
	if inEnd > m.OutOffset && outEnd > m.InOffset {
		return fmt.Errorf("vaneserver: input window [%d, %d) overlaps output window [%d, %d)",
			m.InOffset, inEnd, m.OutOffset, outEnd)
	}
	if m.NumSlots > m.TotalSize/m.SlotStride {
		return fmt.Errorf("vaneserver: num_slots (%d) * slot_stride (%d) exceeds total_size (%d)",
			m.NumSlots, m.SlotStride, m.TotalSize)
	}
	if err := validateTensorList("inputs", m.Inputs, m.InBytes); err != nil {
		return err
	}
	if err := validateTensorList("outputs", m.Outputs, m.OutBytes); err != nil {
		return err
	}
	return nil
}

func validateTensorList(kind string, tensors []TensorMeta, expectedTotal int) error {
	if len(tensors) == 0 {
		return nil
	}
	sum := 0
	for i, t := range tensors {
		if t.Bytes <= 0 {
			return fmt.Errorf("vaneserver: %s[%d] (%q) has non-positive bytes %d", kind, i, t.Name, t.Bytes)
		}
		if t.Bytes > math.MaxInt-sum {
			return fmt.Errorf("vaneserver: %s total bytes overflows int", kind)
		}
		sum += t.Bytes
	}
	if sum != expectedTotal {
		return fmt.Errorf("vaneserver: sum of %s bytes (%d) != expected (%d)", kind, sum, expectedTotal)
	}
	return nil
}

func cloneMeta(m Meta) Meta {
	out := m
	if m.Inputs != nil {
		out.Inputs = make([]TensorMeta, len(m.Inputs))
		copy(out.Inputs, m.Inputs)
	}
	if m.Outputs != nil {
		out.Outputs = make([]TensorMeta, len(m.Outputs))
		copy(out.Outputs, m.Outputs)
	}
	return out
}

type tensorSlice struct {
	name   string
	offset int
	size   int
}

type ioLayout struct {
	inputs  []tensorSlice
	outputs []tensorSlice
}

func buildIOLayout(m Meta) ioLayout {
	var inSlices []tensorSlice
	if len(m.Inputs) > 0 {
		inSlices = make([]tensorSlice, len(m.Inputs))
		off := m.InOffset
		for i, t := range m.Inputs {
			inSlices[i] = tensorSlice{name: t.Name, offset: off, size: t.Bytes}
			off += t.Bytes
		}
	} else {
		inSlices = []tensorSlice{{name: "", offset: m.InOffset, size: m.InBytes}}
	}

	var outSlices []tensorSlice
	if len(m.Outputs) > 0 {
		outSlices = make([]tensorSlice, len(m.Outputs))
		off := m.OutOffset
		for i, t := range m.Outputs {
			outSlices[i] = tensorSlice{name: t.Name, offset: off, size: t.Bytes}
			off += t.Bytes
		}
	} else {
		outSlices = []tensorSlice{{name: "", offset: m.OutOffset, size: m.OutBytes}}
	}

	return ioLayout{inputs: inSlices, outputs: outSlices}
}
