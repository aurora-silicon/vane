//go:build !linux

package vaneserver

import (
	"context"
	"errors"
)

// ErrUnsupportedPlatform is returned when attempting to spawn a Linux
// VaneServer ELF64 process on a non-Linux operating system.
var ErrUnsupportedPlatform = errors.New("vaneserver: live server process requires linux")

// Process is a stub on non-Linux platforms; use MockClient for portable tests.
type Process struct{}

var _ Client = (*Process)(nil)

// Open returns ErrUnsupportedPlatform on non-Linux operating systems.
func Open(elfPath string, meta Meta) (*Process, error) {
	return nil, ErrUnsupportedPlatform
}

// OpenWithMetaFile returns ErrUnsupportedPlatform on non-Linux operating systems.
func OpenWithMetaFile(elfPath, metaPath string) (*Process, error) {
	return nil, ErrUnsupportedPlatform
}

// OpenWithWeights returns ErrUnsupportedPlatform on non-Linux operating systems.
func OpenWithWeights(elfPath string, meta Meta, weightsPath string) (*Process, error) {
	return nil, ErrUnsupportedPlatform
}

func (p *Process) Meta() Meta                              { return Meta{} }
func (p *Process) InputCount() int                         { return 0 }
func (p *Process) OutputCount() int                        { return 0 }
func (p *Process) InputName(idx int) (string, bool)        { return "", false }
func (p *Process) OutputName(idx int) (string, bool)       { return "", false }
func (p *Process) InputSize(idx int) (int, bool)           { return 0, false }
func (p *Process) OutputSize(idx int) (int, bool)          { return 0, false }
func (p *Process) SlotInput(slot, idx int) ([]byte, bool)  { return nil, false }
func (p *Process) SlotOutput(slot, idx int) ([]byte, bool) { return nil, false }
func (p *Process) RunSlot(slot int) error                  { return ErrUnsupportedPlatform }
func (p *Process) RunSlotContext(ctx context.Context, slot int) error {
	return ErrUnsupportedPlatform
}
func (p *Process) StepInto(inputs, outputs [][]byte) error { return ErrUnsupportedPlatform }
func (p *Process) StepIntoContext(ctx context.Context, inputs, outputs [][]byte) error {
	return ErrUnsupportedPlatform
}
func (p *Process) Stderr() string { return "" }
func (p *Process) Close() error   { return nil }
