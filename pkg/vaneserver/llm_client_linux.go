//go:build linux

package vaneserver

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"syscall"
	"time"
)

// llmProcessTransport is the real Linux transport: fd 3 = SHM_SLOT
// memfd, fd 4 = weights bundle opened read-only (closed in the parent
// after Start, as the child holds its own dup).
type llmProcessTransport struct {
	cmd *exec.Cmd
	// stdin and stdout are the parent's ends of explicit os.Pipes
	// assigned to cmd.Stdin/cmd.Stdout (never cmd.StdinPipe/StdoutPipe),
	// so blocked writes/reads can be interrupted on ctx cancellation via
	// SetWriteDeadline/SetReadDeadline and cmd.Wait never races an active
	// pipe goroutine.
	stdin    *os.File
	stdout   *os.File
	stderr   *limitedBuffer
	shmFile  *os.File
	shmBytes []byte
}

func startLlmTransport(ctx context.Context, elfPath, bundlePath string, meta LlmServerMeta) (llmTransport, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	shmFile, err := createShmFile(meta.ShmSlotLayout.TotalSize)
	if err != nil {
		return nil, err
	}
	shm, err := syscall.Mmap(int(shmFile.Fd()), 0, meta.ShmSlotLayout.TotalSize,
		syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED)
	runtime.KeepAlive(shmFile)
	if err != nil {
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: llm mmap shm (%d bytes): %w", meta.ShmSlotLayout.TotalSize, err)
	}
	weightsFile, err := os.OpenFile(bundlePath, os.O_RDONLY, 0)
	if err != nil {
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: llm open weights bundle %q (fd 4): %w", bundlePath, err)
	}
	cmd := exec.Command(elfPath)
	// Explicit stdin pipe so blocked writes can be interrupted on ctx
	// cancellation via SetWriteDeadline.
	stdinR, stdinW, err := os.Pipe()
	if err != nil {
		_ = weightsFile.Close()
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: llm stdin pipe: %w", err)
	}
	cmd.Stdin = stdinR
	// Explicit stdout pipe: cmd.StdoutPipe's contract forbids calling
	// cmd.Wait while a Read from the pipe is in flight, and it gives
	// no way to interrupt a blocked read on ctx cancellation.
	stdoutR, stdoutW, err := os.Pipe()
	if err != nil {
		_ = stdinR.Close()
		_ = stdinW.Close()
		_ = weightsFile.Close()
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: llm stdout pipe: %w", err)
	}
	cmd.Stdout = stdoutW
	stderrBuf := &limitedBuffer{max: maxStderrBytes}
	cmd.Stderr = stderrBuf
	// ExtraFiles[0] becomes child fd 3 (SHM), ExtraFiles[1] becomes fd 4.
	cmd.ExtraFiles = []*os.File{shmFile, weightsFile}
	if err := cmd.Start(); err != nil {
		_ = stdoutW.Close()
		_ = stdoutR.Close()
		_ = stdinR.Close()
		_ = stdinW.Close()
		_ = weightsFile.Close()
		_ = syscall.Munmap(shm)
		_ = shmFile.Close()
		return nil, fmt.Errorf("vaneserver: llm start %q: %w", elfPath, err)
	}
	// The child owns its dups of stdinR, stdoutW, and the weights fd now;
	// the parent keeps only stdinW and stdoutR.
	_ = stdinR.Close()
	_ = stdoutW.Close()
	_ = weightsFile.Close()
	return &llmProcessTransport{
		cmd:      cmd,
		stdin:    stdinW,
		stdout:   stdoutR,
		stderr:   stderrBuf,
		shmFile:  shmFile,
		shmBytes: shm,
	}, nil
}

func (t *llmProcessTransport) write(ctx context.Context, p []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if ctx.Done() == nil {
		return writeFull(t.stdin, p)
	}
	done := make(chan error, 1)
	go func() { done <- writeFull(t.stdin, p) }()
	select {
	case err := <-done:
		return err
	case <-ctx.Done():
		_ = t.stdin.SetWriteDeadline(time.Unix(1, 0))
		<-done
		return ctx.Err()
	}
}

func (t *llmProcessTransport) readFull(ctx context.Context, p []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if ctx.Done() == nil {
		return readFull(t.stdout, p)
	}
	// Read in a goroutine so ctx cancellation can interrupt the
	// blocked read. On cancellation, force the read end's deadline
	// into the past (unblocking the reader with a deadline error),
	// then drain the goroutine before returning: the caller marks
	// the client broken, and close() can never race the reader or
	// call cmd.Wait while it is still reading.
	done := make(chan error, 1)
	go func() { done <- readFull(t.stdout, p) }()
	select {
	case err := <-done:
		return err
	case <-ctx.Done():
		_ = t.stdout.SetReadDeadline(time.Unix(1, 0))
		<-done
		return ctx.Err()
	}
}

func (t *llmProcessTransport) shm() []byte { return t.shmBytes }

// close closes stdin (clean EOF shutdown, exit 0), waits for the child,
// and unmaps SHM. When kill is true (transport is broken or wedged),
// stdout is closed and the child process is killed before Wait so Close
// never hangs on an unresponsive child. Idempotent via the caller's
// closed flag.
func (t *llmProcessTransport) close(kill bool) error {
	var errs []error
	if t.stdin != nil {
		if err := t.stdin.Close(); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: llm close stdin: %w", err))
		}
		t.stdin = nil
	}
	if t.cmd != nil {
		// No reader/writer goroutine can be in flight here: LlmClient
		// serializes requests, and ctx-cancelled I/O drains its
		// goroutine before returning.
		if kill {
			if t.stdout != nil {
				_ = t.stdout.Close()
				t.stdout = nil
			}
			if t.cmd.Process != nil {
				_ = t.cmd.Process.Kill()
			}
		}
		waitErr := t.cmd.Wait()
		t.cmd = nil
		if t.stdout != nil {
			_ = t.stdout.Close()
			t.stdout = nil
		}
		if waitErr != nil {
			if msg := strings.TrimSpace(t.stderr.String()); msg != "" {
				errs = append(errs, fmt.Errorf("vaneserver: llm server exit: %w (stderr: %s)", waitErr, msg))
			} else {
				errs = append(errs, fmt.Errorf("vaneserver: llm server exit: %w", waitErr))
			}
		}
	}
	if t.shmBytes != nil {
		if err := syscall.Munmap(t.shmBytes); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: llm munmap shm: %w", err))
		}
		t.shmBytes = nil
	}
	if t.shmFile != nil {
		if err := t.shmFile.Close(); err != nil {
			errs = append(errs, fmt.Errorf("vaneserver: llm close shm fd: %w", err))
		}
		t.shmFile = nil
	}
	return errors.Join(errs...)
}
