package vaneserver

import (
	"errors"
	"fmt"
	"unsafe"
)

var (
	// ErrClosed is returned when an operation is attempted on a closed client.
	ErrClosed = errors.New("vaneserver: client is closed")
	// ErrInvalidSlot is returned when a caller specifies a slot index outside [0, meta.NumSlots).
	ErrInvalidSlot = errors.New("vaneserver: invalid slot index")
	// ErrAliasedBuffer is returned by StepInto when a caller slice partially overlaps
	// or cross-aliases the slot-0 SHM_SLOT input or output window instead of either
	// being disjoint or exactly aliasing its own tensor slice.
	ErrAliasedBuffer = errors.New("vaneserver: caller buffer aliases conflicting SHM_SLOT region")
)

// Client is the interface implemented by both a live Linux VaneServer *Process
// and the portable in-memory *MockClient.
//
// Zero-copy SHM_SLOT lifetime & synchronization contract:
//   - Slices returned by SlotInput and SlotOutput directly alias the underlying
//     shared SHM_SLOT memory (an mmap(2) region in *Process).
//   - Close unmaps SHM_SLOT and permanently invalidates all previously returned
//     slices; dereferencing a slice after Close on a live *Process will fault.
//   - Callers must NOT read or write SlotInput(slot, ...) or SlotOutput(slot, ...)
//     concurrently with RunSlot(slot), StepInto (which exclusively uses slot 0),
//     or Close.
//   - On a live *Process, mmap memory lies outside Go's managed heap, so Go's
//     -race detector cannot observe data races on SHM_SLOT bytes between
//     goroutines or between Go code and the child process.
type Client interface {
	Meta() Meta
	InputCount() int
	OutputCount() int
	InputName(idx int) (string, bool)
	OutputName(idx int) (string, bool)
	InputSize(idx int) (int, bool)
	OutputSize(idx int) (int, bool)

	// SlotInput returns a direct zero-copy slice into SHM_SLOT[slot]'s input tensor idx.
	// The returned slice is invalidated by Close and must not be accessed concurrently
	// with RunSlot(slot), StepInto (for slot 0), or Close.
	SlotInput(slot, idx int) ([]byte, bool)

	// SlotOutput returns a direct zero-copy slice into SHM_SLOT[slot]'s output tensor idx.
	// The returned slice is invalidated by Close and must not be accessed concurrently
	// with RunSlot(slot), StepInto (for slot 0), or Close.
	SlotOutput(slot, idx int) ([]byte, bool)

	RunSlot(slot int) error
	StepInto(inputs, outputs [][]byte) error

	// Close shuts down the server and releases SHM_SLOT. All slices previously returned
	// by SlotInput or SlotOutput are permanently invalidated once Close is called.
	Close() error
}

func sliceTensor(shm []byte, meta Meta, tensors []tensorSlice, slot, idx int) ([]byte, bool) {
	if shm == nil || slot < 0 || slot >= meta.NumSlots || idx < 0 || idx >= len(tensors) {
		return nil, false
	}
	t := tensors[idx]
	start := slot*meta.SlotStride + t.offset
	end := start + t.size
	if start < 0 || end > len(shm) {
		return nil, false
	}
	return shm[start:end:end], true
}

func sameBacking(a, b []byte) bool {
	if len(a) != len(b) {
		return false
	}
	return len(a) == 0 || &a[0] == &b[0]
}

func slicesOverlap(a, b []byte) bool {
	if len(a) == 0 || len(b) == 0 {
		return false
	}
	aStart := uintptr(unsafe.Pointer(&a[0]))
	aEnd := aStart + uintptr(len(a))
	bStart := uintptr(unsafe.Pointer(&b[0]))
	bEnd := bStart + uintptr(len(b))
	return aStart < bEnd && bStart < aEnd
}

// stepIntoLocked executes one synchronous inference step on slot 0 while the
// caller holds the client's mutex. All input and output slice lengths and
// non-conflicting aliasing invariants are validated before any SHM bytes are
// mutated. Copies are skipped when inputs[i] or outputs[i] exactly alias
// SlotInput(0, i) / SlotOutput(0, i).
func stepIntoLocked(
	shm []byte,
	meta Meta,
	layout ioLayout,
	inputs, outputs [][]byte,
	runSlot func(slot int) error,
) error {
	if shm == nil {
		return ErrClosed
	}
	if len(inputs) != len(layout.inputs) {
		return fmt.Errorf("vaneserver: expected %d inputs, got %d", len(layout.inputs), len(inputs))
	}
	if len(outputs) != len(layout.outputs) {
		return fmt.Errorf("vaneserver: expected %d outputs, got %d", len(layout.outputs), len(outputs))
	}

	slotInWin := shm[meta.InOffset : meta.InOffset+meta.InBytes : meta.InOffset+meta.InBytes]
	slotOutWin := shm[meta.OutOffset : meta.OutOffset+meta.OutBytes : meta.OutOffset+meta.OutBytes]

	// Phase 1: Validate all input and output lengths and aliasing invariants
	// up front so no SHM bytes are partially mutated on error.
	slotIns := make([][]byte, len(inputs))
	for i, in := range inputs {
		slotIn, ok := sliceTensor(shm, meta, layout.inputs, 0, i)
		if !ok {
			return ErrClosed
		}
		if len(in) != len(slotIn) {
			return fmt.Errorf("vaneserver: input[%d] length %d != expected %d", i, len(in), len(slotIn))
		}
		if !sameBacking(slotIn, in) && slicesOverlap(in, slotInWin) {
			return fmt.Errorf("%w: input[%d] overlaps slot 0 input window", ErrAliasedBuffer, i)
		}
		slotIns[i] = slotIn
	}

	slotOuts := make([][]byte, len(outputs))
	for i, out := range outputs {
		slotOut, ok := sliceTensor(shm, meta, layout.outputs, 0, i)
		if !ok {
			return ErrClosed
		}
		if len(out) != len(slotOut) {
			return fmt.Errorf("vaneserver: output[%d] length %d != expected %d", i, len(out), len(slotOut))
		}
		if !sameBacking(slotOut, out) && slicesOverlap(out, slotOutWin) {
			return fmt.Errorf("%w: output[%d] overlaps slot 0 output window", ErrAliasedBuffer, i)
		}
		slotOuts[i] = slotOut
	}

	// Phase 2: Copy non-aliasing inputs into slot 0.
	for i, in := range inputs {
		if !sameBacking(slotIns[i], in) {
			copy(slotIns[i], in)
		}
	}

	// Phase 3: Execute slot 0.
	if err := runSlot(0); err != nil {
		return err
	}

	// Phase 4: Copy non-aliasing outputs out of slot 0.
	for i, out := range outputs {
		if !sameBacking(slotOuts[i], out) {
			copy(out, slotOuts[i])
		}
	}
	return nil
}
