package vaneserver

import (
	"errors"
	"fmt"
	"sync"
)

// MockClient is a portable, in-memory ping-pong SHM_SLOT implementation of
// Client for deterministic unit tests without Linux memfd or ANE hardware.
type MockClient struct {
	mu     sync.Mutex
	meta   Meta
	layout ioLayout
	shm    []byte
	stepFn func(slot int, inputs, outputs [][]byte) error
	reqID  uint64
	closed bool
}

var _ Client = (*MockClient)(nil)

// NewMockClient constructs an in-memory Client backed by a zero-initialized
// SHM_SLOT buffer of size meta.TotalSize. On each RunSlot(slot) call, stepFn
// receives direct zero-copy slices into that slot's input and output tensors.
// Returning a *ServerError from stepFn simulates an in-band TAG_ERR while
// keeping the MockClient open and usable.
func NewMockClient(meta Meta, stepFn func(slot int, inputs, outputs [][]byte) error) (*MockClient, error) {
	if err := meta.Validate(); err != nil {
		return nil, err
	}
	cloned := cloneMeta(meta)
	return &MockClient{
		meta:   cloned,
		layout: buildIOLayout(cloned),
		shm:    make([]byte, cloned.TotalSize),
		stepFn: stepFn,
	}, nil
}

// Meta returns a deep copy of the client's server metadata.
func (m *MockClient) Meta() Meta {
	return cloneMeta(m.meta)
}

// InputCount returns the number of logical graph input tensors.
func (m *MockClient) InputCount() int {
	return len(m.layout.inputs)
}

// OutputCount returns the number of logical graph output tensors.
func (m *MockClient) OutputCount() int {
	return len(m.layout.outputs)
}

// InputName returns the name of input tensor idx.
func (m *MockClient) InputName(idx int) (string, bool) {
	if idx < 0 || idx >= len(m.layout.inputs) {
		return "", false
	}
	return m.layout.inputs[idx].name, true
}

// OutputName returns the name of output tensor idx.
func (m *MockClient) OutputName(idx int) (string, bool) {
	if idx < 0 || idx >= len(m.layout.outputs) {
		return "", false
	}
	return m.layout.outputs[idx].name, true
}

// InputSize returns the byte length of input tensor idx.
func (m *MockClient) InputSize(idx int) (int, bool) {
	if idx < 0 || idx >= len(m.layout.inputs) {
		return 0, false
	}
	return m.layout.inputs[idx].size, true
}

// OutputSize returns the byte length of output tensor idx.
func (m *MockClient) OutputSize(idx int) (int, bool) {
	if idx < 0 || idx >= len(m.layout.outputs) {
		return 0, false
	}
	return m.layout.outputs[idx].size, true
}

// SlotInput returns a direct zero-copy slice into slot's input tensor idx.
func (m *MockClient) SlotInput(slot, idx int) ([]byte, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.closed {
		return nil, false
	}
	return sliceTensor(m.shm, m.meta, m.layout.inputs, slot, idx)
}

// SlotOutput returns a direct zero-copy slice into slot's output tensor idx.
func (m *MockClient) SlotOutput(slot, idx int) ([]byte, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.closed {
		return nil, false
	}
	return sliceTensor(m.shm, m.meta, m.layout.outputs, slot, idx)
}

// RunSlot invokes stepFn on slot's direct input and output slices.
func (m *MockClient) RunSlot(slot int) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.runSlotLocked(slot)
}

func (m *MockClient) runSlotLocked(slot int) error {
	if m.closed {
		return ErrClosed
	}
	if slot < 0 || slot >= m.meta.NumSlots {
		return fmt.Errorf("%w: %d (num_slots=%d)", ErrInvalidSlot, slot, m.meta.NumSlots)
	}
	m.reqID++
	reqID := m.reqID
	if m.stepFn == nil {
		return nil
	}
	ins := make([][]byte, len(m.layout.inputs))
	for i := range m.layout.inputs {
		s, ok := sliceTensor(m.shm, m.meta, m.layout.inputs, slot, i)
		if !ok {
			return ErrClosed
		}
		ins[i] = s
	}
	outs := make([][]byte, len(m.layout.outputs))
	for i := range m.layout.outputs {
		s, ok := sliceTensor(m.shm, m.meta, m.layout.outputs, slot, i)
		if !ok {
			return ErrClosed
		}
		outs[i] = s
	}
	err := m.stepFn(slot, ins, outs)
	if err != nil {
		var se *ServerError
		if errors.As(err, &se) && se.ReqID == 0 {
			return &ServerError{ReqID: reqID, Code: se.Code}
		}
		return err
	}
	return nil
}

// StepInto runs one synchronous step using slot 0, skipping copies whenever a
// caller slice already aliases SlotInput(0, i) or SlotOutput(0, i).
func (m *MockClient) StepInto(inputs, outputs [][]byte) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.closed {
		return ErrClosed
	}
	return stepIntoLocked(m.shm, m.meta, m.layout, inputs, outputs, m.runSlotLocked)
}

// Close marks the MockClient closed and releases its backing buffer. Idempotent.
func (m *MockClient) Close() error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.closed {
		return nil
	}
	m.closed = true
	m.shm = nil
	return nil
}
