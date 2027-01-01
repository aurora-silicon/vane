//go:build linux

package vaneserver

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"sync"
	"syscall"
	"time"
	"unsafe"
)

const (
	mfdCloexec              = 0x0001
	maxStderrBytes          = 4096
	defaultCloseGracePeriod = 2 * time.Second
)

type limitedBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
	max int
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	rem := b.max - b.buf.Len()
	if rem > 0 {
		if len(p) > rem {
			_, _ = b.buf.Write(p[:rem])
		} else {
			_, _ = b.buf.Write(p)
		}
	}
	return len(p), nil
}

func (b *limitedBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

// Process manages a live Linux persistent VaneServer child process, its shared
// ping-pong SHM_SLOT mmap region (passed to the child on fd 3), and framed
// stdin/stdout RPC calls.
//
// Zero-copy mmap slice lifetime & synchronization:
//   - Slices returned by SlotInput and SlotOutput alias the live MAP_SHARED
//     SHM_SLOT mapping directly.
//   - Close unmaps SHM_SLOT and permanently invalidates every previously returned
//     slice; accessing any such slice after Close will cause a memory fault.
//   - Callers must not access SlotInput(slot, ...) or SlotOutput(slot, ...)
//     concurrently with RunSlot(slot), StepInto (slot 0), or Close.
//   - Because mmap memory is outside Go's heap, Go's -race detector cannot catch
//     unsynchronized accesses to SHM_SLOT slices.
type Process struct {
	mu     sync.Mutex
	meta   Meta
	layout ioLayout
	cmd    *exec.Cmd
	// stdin and stdout are the parent's ends of explicit os.Pipes assigned to
	// cmd.Stdin/cmd.Stdout (never cmd.StdinPipe/StdoutPipe), so blocked
	// writes/reads can be interrupted on ctx cancellation via
	// SetWriteDeadline/SetReadDeadline and cmd.Wait never races an active pipe.
	stdin            *os.File
	stdout           *os.File
	stderr           *limitedBuffer
	shmFile          *os.File
	shm              []byte
	reqID            uint64
	brokenErr        error
	closed           bool
	weightsPath      string
	closeGracePeriod time.Duration
}

var _ Client = (*Process)(nil)

func memfdCreate(name string) (int, error) {
	if sysMemfdCreate == 0 {
		return -1, syscall.ENOSYS
	}
	nameBytes, err := syscall.BytePtrFromString(name)
	if err != nil {
		return -1, err
	}
	fd, _, errno := syscall.Syscall(
		sysMemfdCreate,
		uintptr(unsafe.Pointer(nameBytes)),
		uintptr(mfdCloexec),
		0,
	)
	if errno != 0 {
		return -1, errno
	}
	return int(fd), nil
}

func createShmFile(size int) (*os.File, error) {
	var f *os.File
	fd, err := memfdCreate("vane-shm")
	if err == nil {
		f = os.NewFile(uintptr(fd), "vane-shm")
	} else if errors.Is(err, syscall.ENOSYS) {
		tmp, tmpErr := os.CreateTemp("", "vane-shm-*")
		if tmpErr != nil {
			return nil, fmt.Errorf("vaneserver: create shm temp fallback: %w", tmpErr)
		}
		_ = os.Remove(tmp.Name())
		f = tmp
	} else {
		return nil, fmt.Errorf("vaneserver: memfd_create: %w", err)
	}

	if err := f.Truncate(int64(size)); err != nil {
		_ = f.Close()
		return nil, fmt.Errorf("vaneserver: truncate shm (%d bytes): %w", size, err)
	}
	return f, nil
}

// Open spawns a persistent VaneServer static ELF64 binary at elfPath with an
// anonymous shared SHM_SLOT region matching meta inherited on child fd 3.
func Open(elfPath string, meta Meta) (*Process, error) {
	return openInternal(elfPath, meta, "")
}

// OpenWithWeights is Open, additionally opening weightsPath read-only
// and passing it to the child as inherited fd 4 (used by persistent
// LLM servers for their external weights bundle; see
// Vane/Elf/LlmServerEmit.lean). The parent closes its copy of the
// weights fd after Start; fd 3 remains the SHM_SLOT region. An empty
// weightsPath behaves exactly like Open.
func OpenWithWeights(elfPath string, meta Meta, weightsPath string) (*Process, error) {
	return openInternal(elfPath, meta, weightsPath)
}

func openInternal(elfPath string, meta Meta, weightsPath string) (*Process, error) {
	if elfPath == "" {
		return nil, errors.New("vaneserver: elf path is required")
	}
	if err := meta.Validate(); err != nil {
		return nil, err
	}
	cloned := cloneMeta(meta)

	shmFile, err := createShmFile(cloned.TotalSize)
	if err != nil {
		return nil, err
	}

	shm, err := syscall.Mmap(
		int(shmFile.Fd()),
		0,
		cloned.TotalSize,
		syscall.PROT_READ|syscall.PROT_WRITE,
		syscall.MAP_SHARED,
	)
	runtime.KeepAlive(shmFile)
	if err != nil {
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: mmap shm (%d bytes): %w", cloned.TotalSize, err)
	}

	// Open the weights file (child fd 4) before creating any pipes so
	// it is closed on every subsequent setup error.
	var weightsFile *os.File
	if weightsPath != "" {
		wf, err := os.OpenFile(weightsPath, os.O_RDONLY, 0)
		if err != nil {
			_ = syscall.Munmap(shm)
			_ = shmFile.Close()
			return nil, fmt.Errorf("vaneserver: open weights %q (fd 4): %w", weightsPath, err)
		}
		weightsFile = wf
	}
	cmd := exec.Command(elfPath)
	// Explicit stdin pipe so blocked writes can be interrupted on ctx
	// cancellation via SetWriteDeadline.
	stdinR, stdinW, err := os.Pipe()
	if err != nil {
		if weightsFile != nil {
			_ = weightsFile.Close()
		}
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: stdin pipe: %w", err)
	}
	cmd.Stdin = stdinR
	// Explicit stdout pipe: cmd.StdoutPipe's contract forbids calling cmd.Wait
	// while a Read from the pipe is in flight, and gives no way to interrupt a
	// blocked read on ctx cancellation.
	stdoutR, stdoutW, err := os.Pipe()
	if err != nil {
		_ = stdinR.Close()
		_ = stdinW.Close()
		if weightsFile != nil {
			_ = weightsFile.Close()
		}
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: stdout pipe: %w", err)
	}
	cmd.Stdout = stdoutW
	stderrBuf := &limitedBuffer{max: maxStderrBytes}
	cmd.Stderr = stderrBuf
	if weightsFile != nil {
		// ExtraFiles[0] -> child fd 3 (SHM), ExtraFiles[1] -> child fd 4.
		cmd.ExtraFiles = []*os.File{shmFile, weightsFile}
	} else {
		cmd.ExtraFiles = []*os.File{shmFile}
	}

	if err := cmd.Start(); err != nil {
		_ = stdoutW.Close()
		_ = stdoutR.Close()
		_ = stdinR.Close()
		_ = stdinW.Close()
		if weightsFile != nil {
			_ = weightsFile.Close()
		}
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: start %q: %w", elfPath, err)
	}
	// The child holds its own dups of stdinR, stdoutW, and (when set) fd 4 now.
	_ = stdinR.Close()
	_ = stdoutW.Close()
	if weightsFile != nil {
		_ = weightsFile.Close()
	}

	return &Process{
		meta:             cloned,
		layout:           buildIOLayout(cloned),
		cmd:              cmd,
		stdin:            stdinW,
		stdout:           stdoutR,
		stderr:           stderrBuf,
		shmFile:          shmFile,
		shm:              shm,
		weightsPath:      weightsPath,
		closeGracePeriod: defaultCloseGracePeriod,
	}, nil
}

// OpenWithMetaFile loads and validates metaPath, then spawns elfPath via Open.
func OpenWithMetaFile(elfPath, metaPath string) (*Process, error) {
	meta, err := LoadMeta(metaPath)
	if err != nil {
		return nil, err
	}
	return Open(elfPath, meta)
}

// Meta returns a deep copy of the server's validated metadata.
func (p *Process) Meta() Meta {
	return cloneMeta(p.meta)
}

// InputCount returns the number of logical graph input tensors.
func (p *Process) InputCount() int {
	return len(p.layout.inputs)
}

// OutputCount returns the number of logical graph output tensors.
func (p *Process) OutputCount() int {
	return len(p.layout.outputs)
}

// InputName returns the name of input tensor idx.
func (p *Process) InputName(idx int) (string, bool) {
	if idx < 0 || idx >= len(p.layout.inputs) {
		return "", false
	}
	return p.layout.inputs[idx].name, true
}

// OutputName returns the name of output tensor idx.
func (p *Process) OutputName(idx int) (string, bool) {
	if idx < 0 || idx >= len(p.layout.outputs) {
		return "", false
	}
	return p.layout.outputs[idx].name, true
}

// InputSize returns the byte length of input tensor idx.
func (p *Process) InputSize(idx int) (int, bool) {
	if idx < 0 || idx >= len(p.layout.inputs) {
		return 0, false
	}
	return p.layout.inputs[idx].size, true
}

// OutputSize returns the byte length of output tensor idx.
func (p *Process) OutputSize(idx int) (int, bool) {
	if idx < 0 || idx >= len(p.layout.outputs) {
		return 0, false
	}
	return p.layout.outputs[idx].size, true
}

// SlotInput returns a direct zero-copy slice into SHM_SLOT[slot]'s input tensor idx.
// The returned slice aliases the MAP_SHARED mmap region, is permanently invalidated
// by Close, and must not be accessed concurrently with RunSlot(slot), StepInto
// (for slot 0), or Close. Go's -race detector does not instrument mmap memory.
func (p *Process) SlotInput(slot, idx int) ([]byte, bool) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return nil, false
	}
	return sliceTensor(p.shm, p.meta, p.layout.inputs, slot, idx)
}

// SlotOutput returns a direct zero-copy slice into SHM_SLOT[slot]'s output tensor idx.
// The returned slice aliases the MAP_SHARED mmap region, is permanently invalidated
// by Close, and must not be accessed concurrently with RunSlot(slot), StepInto
// (for slot 0), or Close. Go's -race detector does not instrument mmap memory.
func (p *Process) SlotOutput(slot, idx int) ([]byte, bool) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return nil, false
	}
	return sliceTensor(p.shm, p.meta, p.layout.outputs, slot, idx)
}

// Stderr returns the bounded stderr output captured from the server process so far.
func (p *Process) Stderr() string {
	if p.stderr == nil {
		return ""
	}
	return p.stderr.String()
}

func (p *Process) writeContext(ctx context.Context, buf []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if ctx.Done() == nil {
		return writeFull(p.stdin, buf)
	}
	done := make(chan error, 1)
	go func() { done <- writeFull(p.stdin, buf) }()
	select {
	case err := <-done:
		return err
	case <-ctx.Done():
		_ = p.stdin.SetWriteDeadline(time.Unix(1, 0))
		<-done
		return ctx.Err()
	}
}

func (p *Process) readContext(ctx context.Context, buf []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if ctx.Done() == nil {
		return readFull(p.stdout, buf)
	}
	done := make(chan error, 1)
	go func() { done <- readFull(p.stdout, buf) }()
	select {
	case err := <-done:
		return err
	case <-ctx.Done():
		_ = p.stdout.SetReadDeadline(time.Unix(1, 0))
		<-done
		return ctx.Err()
	}
}

// RunSlot sends a 20-byte TAG_RUN_SLOT request for slot and waits for the
// matching 20-byte response. Returns *ServerError on TAG_ERR (leaving the
// server alive for subsequent requests) or a transport/protocol error otherwise.
func (p *Process) RunSlot(slot int) error {
	return p.RunSlotContext(context.Background(), slot)
}

// RunSlotContext is RunSlot honoring ctx cancellation and deadlines via pipe
// I/O deadlines. A pre-cancelled ctx returns ctx.Err() without breaking the
// process; a mid-I/O cancellation marks the process broken so Close kills and
// reaps it cleanly.
func (p *Process) RunSlotContext(ctx context.Context, slot int) error {
	if ctx == nil {
		return errors.New("vaneserver: nil context")
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.runSlotLocked(ctx, slot)
}

func (p *Process) runSlotLocked(ctx context.Context, slot int) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if p.closed {
		return ErrClosed
	}
	if p.brokenErr != nil {
		return p.brokenErr
	}
	if slot < 0 || slot >= p.meta.NumSlots {
		return fmt.Errorf("%w: %d (num_slots=%d)", ErrInvalidSlot, slot, p.meta.NumSlots)
	}

	p.reqID++
	reqID := p.reqID
	reqBuf := EncodeRunSlot(reqID, uint32(slot))
	if err := p.writeContext(ctx, reqBuf[:]); err != nil {
		wrapped := fmt.Errorf("vaneserver: write TAG_RUN_SLOT (req %d, slot %d): %w", reqID, slot, err)
		p.brokenErr = wrapped
		return wrapped
	}

	var respBuf [RespPacketSize]byte
	if err := p.readContext(ctx, respBuf[:]); err != nil {
		wrapped := fmt.Errorf("vaneserver: read response (req %d, slot %d): %w", reqID, slot, err)
		p.brokenErr = wrapped
		return wrapped
	}

	resp := DecodeResponse(respBuf)
	if resp.ReqID != reqID {
		err := fmt.Errorf("vaneserver: response reqId mismatch: got %d, want %d", resp.ReqID, reqID)
		p.brokenErr = err
		return err
	}
	switch resp.Tag {
	case TagSlotDone:
		if resp.Flags != 0 {
			err := fmt.Errorf("vaneserver: unexpected non-zero TAG_SLOT_DONE flags 0x%x (req %d)", resp.Flags, reqID)
			p.brokenErr = err
			return err
		}
		if resp.Payload != uint32(slot) {
			err := fmt.Errorf("vaneserver: TAG_SLOT_DONE slot mismatch: got %d, want %d (req %d)",
				resp.Payload, slot, reqID)
			p.brokenErr = err
			return err
		}
		return nil
	case TagErr:
		if resp.Flags != 0 {
			err := fmt.Errorf("vaneserver: unexpected non-zero TAG_ERR flags 0x%x (req %d)", resp.Flags, reqID)
			p.brokenErr = err
			return err
		}
		return &ServerError{ReqID: resp.ReqID, Code: resp.Payload}
	default:
		err := fmt.Errorf("vaneserver: unexpected response tag 0x%x (req %d)", resp.Tag, reqID)
		p.brokenErr = err
		return err
	}
}

// StepInto runs one synchronous step using slot 0, skipping copies whenever a
// caller slice already aliases SlotInput(0, i) or SlotOutput(0, i).
func (p *Process) StepInto(inputs, outputs [][]byte) error {
	return p.StepIntoContext(context.Background(), inputs, outputs)
}

// StepIntoContext is StepInto honoring ctx cancellation and deadlines.
func (p *Process) StepIntoContext(ctx context.Context, inputs, outputs [][]byte) error {
	if ctx == nil {
		return errors.New("vaneserver: nil context")
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if err := ctx.Err(); err != nil {
		return err
	}
	if p.closed {
		return ErrClosed
	}
	if p.brokenErr != nil {
		return p.brokenErr
	}
	return stepIntoLocked(p.shm, p.meta, p.layout, inputs, outputs, func(slot int) error {
		return p.runSlotLocked(ctx, slot)
	})
}

// Close shuts down the VaneServer cleanly in strict LIFO order: closes stdin
// (triggering clean EOF exit 0), waits for child exit up to a bounded grace
// period (killing and reaping the child if it is broken or ignores EOF),
// unmaps SHM_SLOT, and closes the SHM file descriptor. All slices previously
// returned by SlotInput or SlotOutput are permanently invalidated once Close
// is called. Close is idempotent.
func (p *Process) Close() error {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return nil
	}
	p.closed = true

	var errs []error
	if p.stdin != nil {
		if err := p.stdin.Close(); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: close stdin: %w", err))
		}
		p.stdin = nil
	}
	if p.cmd != nil {
		cmd := p.cmd
		proc := cmd.Process
		var waitErr error
		if p.brokenErr != nil {
			if p.stdout != nil {
				_ = p.stdout.Close()
				p.stdout = nil
			}
			if proc != nil {
				_ = proc.Kill()
			}
			waitErr = cmd.Wait()
		} else {
			grace := p.closeGracePeriod
			if grace <= 0 {
				grace = defaultCloseGracePeriod
			}
			waitCh := make(chan error, 1)
			go func() {
				waitCh <- cmd.Wait()
			}()
			timer := time.NewTimer(grace)
			select {
			case waitErr = <-waitCh:
				timer.Stop()
			case <-timer.C:
				if p.stdout != nil {
					_ = p.stdout.Close()
					p.stdout = nil
				}
				if proc != nil {
					_ = proc.Kill()
				}
				waitErr = <-waitCh
				if waitErr == nil {
					waitErr = errors.New("server did not exit before close grace period")
				}
			}
		}
		p.cmd = nil
		if p.stdout != nil {
			_ = p.stdout.Close()
			p.stdout = nil
		}
		if waitErr != nil {
			stderrMsg := strings.TrimSpace(p.stderr.String())
			if stderrMsg != "" {
				errs = append(errs, fmt.Errorf("vaneserver: server exit: %w (stderr: %s)", waitErr, stderrMsg))
			} else {
				errs = append(errs, fmt.Errorf("vaneserver: server exit: %w", waitErr))
			}
		}
	} else if p.stdout != nil {
		_ = p.stdout.Close()
		p.stdout = nil
	}
	if p.shm != nil {
		if err := syscall.Munmap(p.shm); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: munmap shm: %w", err))
		}
		p.shm = nil
	}
	if p.shmFile != nil {
		if err := p.shmFile.Close(); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: close shm fd: %w", err))
		}
		p.shmFile = nil
	}
	return errors.Join(errs...)
}

func writeFull(w io.Writer, b []byte) error {
	for len(b) > 0 {
		n, err := w.Write(b)
		b = b[n:]
		if err != nil {
			if errors.Is(err, syscall.EINTR) {
				continue
			}
			return err
		}
		if n == 0 {
			return io.ErrShortWrite
		}
	}
	return nil
}

func readFull(r io.Reader, b []byte) error {
	totalRead := 0
	for len(b) > 0 {
		n, err := r.Read(b)
		totalRead += n
		b = b[n:]
		if err != nil {
			if errors.Is(err, syscall.EINTR) {
				continue
			}
			if errors.Is(err, io.EOF) {
				if len(b) == 0 {
					return nil
				}
				if totalRead > 0 {
					return io.ErrUnexpectedEOF
				}
				return io.EOF
			}
			return err
		}
		if n == 0 {
			return io.ErrUnexpectedEOF
		}
	}
	return nil
}
