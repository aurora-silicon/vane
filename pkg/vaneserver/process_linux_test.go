//go:build linux

package vaneserver

import (
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// TestHelperProcess emulates a persistent VaneServer binary over fd 0 (stdin),
// fd 1 (stdout), and fd 3 (inherited memfd SHM_SLOT) when
// GO_WANT_VANESERVER_HELPER=1 is set in the environment.
func TestHelperProcess(t *testing.T) {
	if os.Getenv("GO_WANT_VANESERVER_HELPER") != "1" {
		return
	}

	switch os.Getenv("VANE_HELPER_MODE") {
	case "fail_exit":
		_, _ = fmt.Fprintln(os.Stderr, "simulated accel0 open failure")
		os.Exit(3)
	case "flood_stderr":
		// Write > 4 KiB (16 KiB) to stderr to verify bounded capture never blocks pipe.
		chunk := strings.Repeat("E", 1024) + "\n"
		for i := 0; i < 16; i++ {
			_, _ = fmt.Fprint(os.Stderr, chunk)
		}
		os.Exit(3)
	case "ignore_eof":
		// Ignore stdin completely and sleep forever to verify Close kills after grace period.
		time.Sleep(time.Hour)
		os.Exit(0)
	}

	mustEnvInt := func(k string) int {
		v, err := strconv.Atoi(os.Getenv(k))
		if err != nil {
			_, _ = fmt.Fprintf(os.Stderr, "bad env %s: %v\n", k, err)
			os.Exit(3)
		}
		return v
	}

	numSlots := mustEnvInt("VANE_HELPER_NUM_SLOTS")
	inOffset := mustEnvInt("VANE_HELPER_IN_OFFSET")
	inBytes := mustEnvInt("VANE_HELPER_IN_BYTES")
	outOffset := mustEnvInt("VANE_HELPER_OUT_OFFSET")
	outBytes := mustEnvInt("VANE_HELPER_OUT_BYTES")
	slotStride := mustEnvInt("VANE_HELPER_SLOT_STRIDE")
	totalSize := mustEnvInt("VANE_HELPER_TOTAL_SIZE")
	reqNonNaN := os.Getenv("VANE_HELPER_REQ_NON_NAN") == "1"
	reqNeNorm := os.Getenv("VANE_HELPER_REQ_NE_NORM") == "1"
	badErrFlags := os.Getenv("VANE_HELPER_MODE") == "bad_err_flags"
	badErrFlagsWedged := os.Getenv("VANE_HELPER_MODE") == "bad_err_flags_wedged"
	truncatedResp := os.Getenv("VANE_HELPER_MODE") == "truncated_resp"
	hangResp := os.Getenv("VANE_HELPER_MODE") == "hang_resp"

	// Map inherited SHM_SLOT on fd 3, matching Vane/Elf/ServerEmit.lean.
	shm, err := syscall.Mmap(3, 0, totalSize, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED)
	if err != nil {
		_, _ = fmt.Fprintf(os.Stderr, "mmap fd 3 failed: %v\n", err)
		os.Exit(3)
	}
	defer func() { _ = syscall.Munmap(shm) }()

	writeResp := func(pkt [RespPacketSize]byte, chunked bool) {
		if chunked {
			// Exercise partial-write / client readFull reassembly.
			for off := 0; off < len(pkt); off += 4 {
				if err := writeFull(os.Stdout, pkt[off:off+4]); err != nil {
					os.Exit(3)
				}
			}
			return
		}
		if err := writeFull(os.Stdout, pkt[:]); err != nil {
			os.Exit(3)
		}
	}

	reqNum := 0
	for {
		var hdrBuf [HeaderSize]byte
		got := 0
		for got < HeaderSize {
			n, err := os.Stdin.Read(hdrBuf[got:])
			got += n
			if err != nil {
				if errors.Is(err, io.EOF) {
					if got == 0 {
						// Clean EOF at byte 0 -> exit 0.
						_ = syscall.Munmap(shm)
						os.Exit(0)
					}
					// Truncated header -> exit 1.
					_ = syscall.Munmap(shm)
					os.Exit(1)
				}
				_ = syscall.Munmap(shm)
				os.Exit(1)
			}
		}

		reqNum++
		chunked := (reqNum % 2) == 1
		hdr := DecodeHeader(hdrBuf)
		if hdr.Tag != TagRunSlot {
			writeResp(EncodeResponse(TagErr, hdr.ReqID, ErrBadTag), chunked)
			continue
		}

		var slotBuf [4]byte
		if _, err := io.ReadFull(os.Stdin, slotBuf[:]); err != nil {
			_ = syscall.Munmap(shm)
			os.Exit(1)
		}
		slot := int(binary.LittleEndian.Uint32(slotBuf[:]))
		if slot < 0 || slot >= numSlots {
			writeResp(EncodeResponse(TagErr, hdr.ReqID, ErrBadSlot), chunked)
			continue
		}

		if badErrFlags || badErrFlagsWedged {
			pkt := EncodeResponse(TagErr, hdr.ReqID, ErrFP16NaN)
			binary.LittleEndian.PutUint32(pkt[4:8], 0xdeadbeef)
			writeResp(pkt, false)
			if badErrFlagsWedged {
				// Simulate a broken binary that ignores stdin EOF and blocks forever.
				select {}
			}
			continue
		}
		if truncatedResp {
			// Write only 8 of 20 bytes then exit to exercise io.ErrUnexpectedEOF.
			pkt := EncodeResponse(TagSlotDone, hdr.ReqID, uint32(slot))
			_ = writeFull(os.Stdout, pkt[:8])
			_ = syscall.Munmap(shm)
			os.Exit(0)
		}
		if hangResp {
			// Never reply; wait for stdin EOF and exit 0 cleanly when closed.
			continue
		}

		slotBase := slot * slotStride
		inSlice := shm[slotBase+inOffset : slotBase+inOffset+inBytes]
		outSlice := shm[slotBase+outOffset : slotBase+outOffset+outBytes]

		// Pass 1: reqNonNaN guard (exact match to ServerEmit.lean).
		if reqNonNaN {
			hasNaN := false
			for off := 0; off+2 <= len(inSlice); off += 2 {
				bits := binary.LittleEndian.Uint16(inSlice[off : off+2])
				if (bits & 0x7fff) > 0x7c00 {
					hasNaN = true
					break
				}
			}
			if hasNaN {
				writeResp(EncodeResponse(TagErr, hdr.ReqID, ErrFP16NaN), chunked)
				continue
			}
		}

		// Pass 2: reqNeNorm guard (exact match to ServerEmit.lean).
		if reqNeNorm {
			hasBad := false
			for off := 0; off+2 <= len(inSlice); off += 2 {
				bits := binary.LittleEndian.Uint16(inSlice[off : off+2])
				if bits == 0x8000 || (bits&0x7fff) > 0x7c00 {
					hasBad = true
					break
				}
			}
			if hasBad {
				writeResp(EncodeResponse(TagErr, hdr.ReqID, ErrFP16NeNorm), chunked)
				continue
			}
		}

		// Deterministic transform combining BOTH ends of inSlice (covering both in0 and in1)
		// strictly within this slot's output window.
		for i := range outSlice {
			revIdx := len(inSlice) - 1 - (i % len(inSlice))
			outSlice[i] = inSlice[i%len(inSlice)] ^ inSlice[revIdx] ^ byte(slot+1) ^ 0x5a
		}
		writeResp(EncodeResponse(TagSlotDone, hdr.ReqID, uint32(slot)), chunked)
	}
}

func expectedHelperOutByte(in0, in1 []byte, outIdx, slot int) byte {
	combined := make([]byte, 0, len(in0)+len(in1))
	combined = append(combined, in0...)
	combined = append(combined, in1...)
	revIdx := len(combined) - 1 - (outIdx % len(combined))
	return combined[outIdx%len(combined)] ^ combined[revIdx] ^ byte(slot+1) ^ 0x5a
}

func writeHelperWrapper(t *testing.T, meta Meta, mode string) string {
	t.Helper()
	testBin, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	boolInt := func(b bool) int {
		if b {
			return 1
		}
		return 0
	}
	script := fmt.Sprintf(`#!/bin/sh
export GO_WANT_VANESERVER_HELPER=1
export VANE_HELPER_MODE='%s'
export VANE_HELPER_NUM_SLOTS=%d
export VANE_HELPER_IN_OFFSET=%d
export VANE_HELPER_IN_BYTES=%d
export VANE_HELPER_OUT_OFFSET=%d
export VANE_HELPER_OUT_BYTES=%d
export VANE_HELPER_SLOT_STRIDE=%d
export VANE_HELPER_TOTAL_SIZE=%d
export VANE_HELPER_REQ_NON_NAN=%d
export VANE_HELPER_REQ_NE_NORM=%d
exec '%s' -test.run='^TestHelperProcess$'
`,
		mode,
		meta.NumSlots,
		meta.InOffset,
		meta.InBytes,
		meta.OutOffset,
		meta.OutBytes,
		meta.SlotStride,
		meta.TotalSize,
		boolInt(meta.ReqNonNaN),
		boolInt(meta.ReqNeNorm),
		strings.ReplaceAll(testBin, "'", "'\\''"),
	)
	wrapperPath := filepath.Join(t.TempDir(), "fake-vane-server")
	if err := os.WriteFile(wrapperPath, []byte(script), 0o755); err != nil {
		t.Fatalf("write wrapper script: %v", err)
	}
	return wrapperPath
}

func TestProcessLinuxEndToEnd(t *testing.T) {
	meta := sampleMultiIOMeta()
	wrapperPath := writeHelperWrapper(t, meta, "normal")

	metaBytes, err := json.Marshal(meta)
	if err != nil {
		t.Fatalf("marshal meta: %v", err)
	}
	metaPath := filepath.Join(t.TempDir(), "server.meta.json")
	if err := os.WriteFile(metaPath, metaBytes, 0o600); err != nil {
		t.Fatalf("write meta file: %v", err)
	}

	proc, err := OpenWithMetaFile(wrapperPath, metaPath)
	if err != nil {
		t.Fatalf("OpenWithMetaFile: %v", err)
	}
	defer func() { _ = proc.Close() }()

	if proc.InputCount() != 2 || proc.OutputCount() != 2 {
		t.Fatalf("unexpected io counts: in=%d out=%d", proc.InputCount(), proc.OutputCount())
	}
	if nm, ok := proc.InputName(0); !ok || nm != "x" {
		t.Fatalf("InputName(0) = (%q, %v)", nm, ok)
	}
	if nm, ok := proc.OutputName(1); !ok || nm != "state_out" {
		t.Fatalf("OutputName(1) = (%q, %v)", nm, ok)
	}

	fillU16 := func(buf []byte, val uint16) {
		for off := 0; off+2 <= len(buf); off += 2 {
			binary.LittleEndian.PutUint16(buf[off:off+2], val)
		}
	}
	s0In0, ok := proc.SlotInput(0, 0)
	if !ok {
		t.Fatalf("SlotInput(0, 0) failed")
	}
	s0In1, _ := proc.SlotInput(0, 1)
	s1In0, _ := proc.SlotInput(1, 0)
	s1In1, _ := proc.SlotInput(1, 1)

	fillU16(s0In0, 0x3c00)
	fillU16(s0In1, 0x3801)
	fillU16(s1In0, 0x4002)
	fillU16(s1In1, 0x4203)

	// Run slot 0; verify slot 0 output combines BOTH s0In0 and s0In1, and slot 1 is untouched.
	if err := proc.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0): %v", err)
	}
	s0Out0, _ := proc.SlotOutput(0, 0)
	s0Out1, _ := proc.SlotOutput(0, 1)
	s1Out0, _ := proc.SlotOutput(1, 0)
	wantS0B0 := expectedHelperOutByte(s0In0, s0In1, 0, 0)
	wantS0B1 := expectedHelperOutByte(s0In0, s0In1, 1, 0)
	if s0Out0[0] != wantS0B0 || s0Out0[1] != wantS0B1 {
		t.Fatalf("slot 0 out[0] mismatch: got %x %x, want %x %x", s0Out0[0], s0Out0[1], wantS0B0, wantS0B1)
	}
	if s1Out0[0] != 0 || s1Out0[1] != 0 {
		t.Fatalf("slot 1 output mutated during RunSlot(0): %x %x", s1Out0[0], s1Out0[1])
	}

	// Mutate ONLY s0In1 and re-run slot 0 to prove s0In1 genuinely propagates to output.
	fillU16(s0In1, 0x3a05)
	if err := proc.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0) after s0In1 update: %v", err)
	}
	wantUpdatedB0 := expectedHelperOutByte(s0In0, s0In1, 0, 0)
	if s0Out0[0] != wantUpdatedB0 || s0Out0[0] == wantS0B0 {
		t.Fatalf("s0In1 update did not propagate: got %x, want %x (prev %x)", s0Out0[0], wantUpdatedB0, wantS0B0)
	}

	// Run slot 1; verify slot 1 output and slot 0 preservation.
	if err := proc.RunSlot(1); err != nil {
		t.Fatalf("RunSlot(1): %v", err)
	}
	wantS1B0 := expectedHelperOutByte(s1In0, s1In1, 0, 1)
	wantS1B1 := expectedHelperOutByte(s1In0, s1In1, 1, 1)
	if s1Out0[0] != wantS1B0 || s1Out0[1] != wantS1B1 {
		t.Fatalf("slot 1 out[0] mismatch: got %x %x, want %x %x", s1Out0[0], s1Out0[1], wantS1B0, wantS1B1)
	}
	if s0Out0[0] != wantUpdatedB0 {
		t.Fatalf("slot 0 output mutated during RunSlot(1): got %x", s0Out0[0])
	}

	// Trigger TAG_ERR (ERR_FP16_NAN) on slot 0 -> server must survive (brokenErr stays nil)!
	binary.LittleEndian.PutUint16(s0In0[0:2], 0x7e00)
	err = proc.RunSlot(0)
	var se *ServerError
	if !errors.As(err, &se) || se.Code != ErrFP16NaN || se.ReqID != 4 {
		t.Fatalf("expected ServerError(req=4, ERR_FP16_NAN), got %v", err)
	}

	// Trigger TAG_ERR (ERR_FP16_NENORM, -0.0) on slot 1 -> server must survive!
	binary.LittleEndian.PutUint16(s1In0[0:2], 0x8000)
	err = proc.RunSlot(1)
	if !errors.As(err, &se) || se.Code != ErrFP16NeNorm || se.ReqID != 5 {
		t.Fatalf("expected ServerError(req=5, ERR_FP16_NENORM), got %v", err)
	}

	// Recover with valid input on slot 0.
	fillU16(s0In0, 0x4400)
	if err := proc.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0) after TAG_ERR survival failed: %v", err)
	}
	if want := expectedHelperOutByte(s0In0, s0In1, 1, 0); s0Out0[1] != want {
		t.Fatalf("post-recovery output mismatch: got %x, want %x", s0Out0[1], want)
	}

	// StepInto zero-copy mode (caller aliases SlotInput(0, i) / SlotOutput(0, i)).
	fillU16(s0In0, 0x4801)
	fillU16(s0In1, 0x4802)
	if err := proc.StepInto([][]byte{s0In0, s0In1}, [][]byte{s0Out0, s0Out1}); err != nil {
		t.Fatalf("StepInto zero-copy: %v", err)
	}
	if want := expectedHelperOutByte(s0In0, s0In1, 0, 0); s0Out0[0] != want {
		t.Fatalf("StepInto zero-copy output mismatch: got %x, want %x", s0Out0[0], want)
	}

	// StepInto copy mode (distinct caller slices).
	copyIn0 := bytes.Repeat([]byte{0x01, 0x4c}, 64)
	copyIn1 := bytes.Repeat([]byte{0x03, 0x4e}, 32)
	copyOut0 := make([]byte, 64)
	copyOut1 := make([]byte, 64)
	if err := proc.StepInto([][]byte{copyIn0, copyIn1}, [][]byte{copyOut0, copyOut1}); err != nil {
		t.Fatalf("StepInto copy: %v", err)
	}
	if want := expectedHelperOutByte(copyIn0, copyIn1, 0, 0); copyOut0[0] != want {
		t.Fatalf("StepInto copy out[0] mismatch: got %x, want %x", copyOut0[0], want)
	}
	if want := expectedHelperOutByte(copyIn0, copyIn1, 64, 0); copyOut1[0] != want {
		t.Fatalf("StepInto copy out[1] mismatch: got %x, want %x", copyOut1[0], want)
	}

	// Clean EOF shutdown -> exit 0 and empty stderr.
	if err := proc.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if got := proc.Stderr(); got != "" {
		t.Fatalf("expected empty stderr on clean exit, got %q", got)
	}
	// Idempotent second Close.
	if err := proc.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if err := proc.RunSlot(0); !errors.Is(err, ErrClosed) {
		t.Fatalf("RunSlot after Close = %v, want ErrClosed", err)
	}
}

func TestProcessLinuxStartupFailureAndNonZeroExit(t *testing.T) {
	meta := sampleMultiIOMeta()

	// Startup failure cleans up memfd/mmap/pipes cleanly.
	if _, err := Open(filepath.Join(t.TempDir(), "does-not-exist"), meta); err == nil {
		t.Fatalf("expected Open error for missing binary")
	}

	// Child exits non-zero on startup -> RunSlot(0) fails and sticks brokenErr, Close surfaces stderr.
	failWrapper := writeHelperWrapper(t, meta, "fail_exit")
	proc, err := Open(failWrapper, meta)
	if err != nil {
		t.Fatalf("Open failing helper: %v", err)
	}
	runErr1 := proc.RunSlot(0)
	if runErr1 == nil {
		t.Fatalf("expected RunSlot(0) error against exit-3 child")
	}
	// Subsequent RunSlot(0) fails fast with the exact sticky brokenErr.
	runErr2 := proc.RunSlot(0)
	if runErr2 != runErr1 {
		t.Fatalf("expected sticky brokenErr (%v), got %v", runErr1, runErr2)
	}
	closeErr := proc.Close()
	if closeErr == nil {
		t.Fatalf("expected Close error for child exiting with code 3")
	}
	if !strings.Contains(closeErr.Error(), "simulated accel0 open failure") {
		t.Fatalf("Close error missing stderr context: %v", closeErr)
	}

	// Child floods > 4 KiB to stderr -> bounded capture never blocks pipe and caps at maxStderrBytes.
	floodWrapper := writeHelperWrapper(t, meta, "flood_stderr")
	floodProc, err := Open(floodWrapper, meta)
	if err != nil {
		t.Fatalf("Open flood_stderr helper: %v", err)
	}
	floodCloseErr := floodProc.Close()
	if floodCloseErr == nil {
		t.Fatalf("expected Close error for flood_stderr child")
	}
	if got := len(floodProc.Stderr()); got != maxStderrBytes {
		t.Fatalf("bounded stderr len = %d, want %d", got, maxStderrBytes)
	}
}

func TestProcessLinuxProtocolErrorsAreSticky(t *testing.T) {
	meta := sampleMultiIOMeta()

	// Non-zero flags on TAG_ERR must be rejected as a sticky protocol error (not *ServerError).
	badFlagsWrapper := writeHelperWrapper(t, meta, "bad_err_flags")
	proc, err := Open(badFlagsWrapper, meta)
	if err != nil {
		t.Fatalf("Open bad_err_flags helper: %v", err)
	}
	defer func() { _ = proc.Close() }()

	err1 := proc.RunSlot(0)
	if err1 == nil {
		t.Fatalf("expected protocol error for non-zero TAG_ERR flags")
	}
	var se *ServerError
	if errors.As(err1, &se) {
		t.Fatalf("non-zero TAG_ERR flags must not return *ServerError, got %v", err1)
	}
	if err2 := proc.RunSlot(0); err2 != err1 {
		t.Fatalf("expected sticky brokenErr on second RunSlot, got %v (want %v)", err2, err1)
	}
	if err3 := proc.StepInto(
		[][]byte{make([]byte, 128), make([]byte, 64)},
		[][]byte{make([]byte, 64), make([]byte, 64)},
	); err3 != err1 {
		t.Fatalf("expected sticky brokenErr on StepInto, got %v (want %v)", err3, err1)
	}

	// Truncated response (8 of 20 bytes before EOF) must yield io.ErrUnexpectedEOF and stick.
	truncWrapper := writeHelperWrapper(t, meta, "truncated_resp")
	truncProc, err := Open(truncWrapper, meta)
	if err != nil {
		t.Fatalf("Open truncated_resp helper: %v", err)
	}
	defer func() { _ = truncProc.Close() }()

	tErr := truncProc.RunSlot(0)
	if !errors.Is(tErr, io.ErrUnexpectedEOF) {
		t.Fatalf("expected io.ErrUnexpectedEOF on truncated response, got %v", tErr)
	}
	if tErr2 := truncProc.RunSlot(0); tErr2 != tErr {
		t.Fatalf("expected sticky brokenErr after truncated response, got %v", tErr2)
	}

	// Broken child that ignores stdin EOF must be killed on Close instead of hanging.
	wedgedWrapper := writeHelperWrapper(t, meta, "bad_err_flags_wedged")
	wedgedProc, err := Open(wedgedWrapper, meta)
	if err != nil {
		t.Fatalf("Open bad_err_flags_wedged helper: %v", err)
	}
	if wErr := wedgedProc.RunSlot(0); wErr == nil {
		t.Fatalf("expected protocol error from bad_err_flags_wedged child")
	}
	if cErr := wedgedProc.Close(); cErr == nil {
		t.Fatalf("expected Close error for killed wedged child")
	}
}

func TestProcessLinuxContextCancellation(t *testing.T) {
	meta := sampleMultiIOMeta()
	hangWrapper := writeHelperWrapper(t, meta, "hang_resp")
	proc, err := Open(hangWrapper, meta)
	if err != nil {
		t.Fatalf("Open hang_resp helper: %v", err)
	}

	// Nil context is rejected cleanly.
	if err := proc.RunSlotContext(nil, 0); err == nil {
		t.Fatal("expected error for nil context")
	}

	// Pre-cancelled context must fail without breaking the process.
	preCanceled, cancelPre := context.WithCancel(context.Background())
	cancelPre()
	if err := proc.RunSlotContext(preCanceled, 0); !errors.Is(err, context.Canceled) {
		t.Fatalf("pre-cancelled RunSlotContext = %v, want context.Canceled", err)
	}
	if err := proc.StepIntoContext(preCanceled,
		[][]byte{make([]byte, 128), make([]byte, 64)},
		[][]byte{make([]byte, 64), make([]byte, 64)},
	); !errors.Is(err, context.Canceled) {
		t.Fatalf("pre-cancelled StepIntoContext = %v, want context.Canceled", err)
	}

	// Mid-request cancellation interrupts a hung child via pipe read deadline
	// and releases p.mu so Close completes promptly without deadlock.
	ctx, cancel := context.WithTimeout(context.Background(), 150*time.Millisecond)
	defer cancel()
	runErr := proc.RunSlotContext(ctx, 0)
	if !errors.Is(runErr, context.DeadlineExceeded) {
		t.Fatalf("RunSlotContext against hung child = %v, want context.DeadlineExceeded", runErr)
	}

	closeDone := make(chan error, 1)
	go func() { closeDone <- proc.Close() }()
	select {
	case <-closeDone:
	case <-time.After(2 * time.Second):
		t.Fatal("Close after RunSlotContext cancellation hung > 2s")
	}
	if proc.shm != nil || proc.shmFile != nil {
		t.Fatalf("SHM leaked after Close: shm=%v shmFile=%v", proc.shm != nil, proc.shmFile != nil)
	}
}

func TestProcessLinuxCloseGracePeriodKillsHungChild(t *testing.T) {
	meta := sampleMultiIOMeta()
	// Child ignores stdin EOF even when brokenErr == nil (no prior failed request).
	hungWrapper := writeHelperWrapper(t, meta, "ignore_eof")
	proc, err := Open(hungWrapper, meta)
	if err != nil {
		t.Fatalf("Open ignore_eof helper: %v", err)
	}
	proc.closeGracePeriod = 150 * time.Millisecond

	start := time.Now()
	closeDone := make(chan error, 1)
	go func() { closeDone <- proc.Close() }()
	select {
	case closeErr := <-closeDone:
		if closeErr == nil {
			t.Fatal("expected non-nil Close error after killing EOF-ignoring child")
		}
		if elapsed := time.Since(start); elapsed >= 2*time.Second {
			t.Fatalf("Close took %v, expected < 2s", elapsed)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("Close deadlocked > 2s on child that ignores stdin EOF")
	}
	if proc.shm != nil || proc.shmFile != nil {
		t.Fatalf("SHM leaked after Close on hung child: shm=%v shmFile=%v", proc.shm != nil, proc.shmFile != nil)
	}
	// Second Close is idempotent.
	if err := proc.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
}
