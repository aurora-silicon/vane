//go:build linux

package vaneserver

import (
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

// TestLlmFd4HelperProcess verifies inherited fd 4 (weights bundle) and
// fd 3 (SHM_SLOT) when GO_WANT_VANESERVER_LLM_FD4_HELPER=1, then serves
// TAG_RUN_SLOT requests like the generic helper.
func TestLlmFd4HelperProcess(t *testing.T) {
	if os.Getenv("GO_WANT_VANESERVER_LLM_FD4_HELPER") != "1" {
		return
	}
	// fd 4 must be the weights file opened read-only by the parent.
	fd4 := os.NewFile(4, "weights-fd4")
	if fd4 == nil {
		fmt.Fprintln(os.Stderr, "fd 4 is not open")
		os.Exit(3)
	}
	magic := os.Getenv("VANE_HELPER_FD4_MAGIC")
	buf := make([]byte, len(magic))
	if _, err := io.ReadFull(fd4, buf); err != nil || string(buf) != magic {
		fmt.Fprintf(os.Stderr, "fd 4 content mismatch: got %q err=%v, want %q\n", buf, err, magic)
		os.Exit(3)
	}
	totalSize, err := strconv.Atoi(os.Getenv("VANE_HELPER_TOTAL_SIZE"))
	if err != nil {
		fmt.Fprintln(os.Stderr, "bad VANE_HELPER_TOTAL_SIZE")
		os.Exit(3)
	}
	if _, err := syscall.Mmap(3, 0, totalSize, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED); err != nil {
		fmt.Fprintf(os.Stderr, "mmap fd 3 failed: %v\n", err)
		os.Exit(3)
	}
	for {
		var hdrBuf [HeaderSize]byte
		if _, err := io.ReadFull(os.Stdin, hdrBuf[:]); err != nil {
			if errors.Is(err, io.EOF) {
				os.Exit(0)
			}
			os.Exit(1)
		}
		hdr := DecodeHeader(hdrBuf)
		if hdr.Tag != TagRunSlot {
			pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadTag)
			_, _ = os.Stdout.Write(pkt[:])
			continue
		}
		var slotBuf [4]byte
		if _, err := io.ReadFull(os.Stdin, slotBuf[:]); err != nil {
			os.Exit(1)
		}
		pkt := EncodeResponse(TagSlotDone, hdr.ReqID, binary.LittleEndian.Uint32(slotBuf[:]))
		if _, err := os.Stdout.Write(pkt[:]); err != nil {
			os.Exit(1)
		}
	}
}

func TestOpenWithWeightsFD4(t *testing.T) {
	meta := sampleMultiIOMeta()
	magic := "VANE-FD4-WEIGHTS-MAGIC"
	weightsPath := filepath.Join(t.TempDir(), "model.bundle")
	if err := os.WriteFile(weightsPath, []byte(magic+strings.Repeat("\x00", 256)), 0o600); err != nil {
		t.Fatal(err)
	}
	testBin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	script := fmt.Sprintf(`#!/bin/sh
export GO_WANT_VANESERVER_LLM_FD4_HELPER=1
export VANE_HELPER_FD4_MAGIC='%s'
export VANE_HELPER_TOTAL_SIZE=%d
exec '%s' -test.run='^TestLlmFd4HelperProcess$'
`, magic, meta.TotalSize, strings.ReplaceAll(testBin, "'", "'\\''"))
	wrapper := filepath.Join(t.TempDir(), "fake-llm-server")
	if err := os.WriteFile(wrapper, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	proc, err := OpenWithWeights(wrapper, meta, weightsPath)
	if err != nil {
		t.Fatalf("OpenWithWeights: %v", err)
	}
	defer func() { _ = proc.Close() }()
	if err := proc.RunSlot(0); err != nil {
		t.Fatalf("RunSlot(0) against fd-4 helper: %v", err)
	}
	if err := proc.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	// Missing weights file fails before spawn.
	if _, err := OpenWithWeights(wrapper, meta, filepath.Join(t.TempDir(), "missing.bundle")); err == nil {
		t.Fatal("expected error for missing weights file")
	}
	// Empty weightsPath behaves like Open.
	proc2, err := OpenWithWeights(wrapper, meta, "")
	if err != nil {
		t.Fatalf("OpenWithWeights empty path: %v", err)
	}
	_ = proc2.Close()
}

// TestLlmHelperProcess emulates a persistent vaneserver-llm server over
// stdin/stdout and fd 3 (SHM_SLOT), with geometry from the environment.
func TestLlmHelperProcess(t *testing.T) {
	if os.Getenv("GO_WANT_VANESERVER_LLM_HELPER") != "1" {
		return
	}
	envInt := func(k string) int {
		v, err := strconv.Atoi(os.Getenv(k))
		if err != nil {
			fmt.Fprintf(os.Stderr, "bad env %s: %v\n", k, err)
			os.Exit(3)
		}
		return v
	}
	maxSlots := envInt("VANE_LLM_MAX_SLOTS")
	topK := envInt("VANE_LLM_TOP_K")
	totalSize := envInt("VANE_LLM_TOTAL_SIZE")
	slotStride := envInt("VANE_LLM_SLOT_STRIDE")
	outOffset := envInt("VANE_LLM_OUT_OFFSET")
	outBytes := envInt("VANE_LLM_OUT_BYTES")
	vocabSize := envInt("VANE_LLM_VOCAB")
	ctxLen := envInt("VANE_LLM_CTX_LEN")
	maxPrefill := envInt("VANE_LLM_MAX_PREFILL")

	shm, err := syscall.Mmap(3, 0, totalSize, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_SHARED)
	if err != nil {
		fmt.Fprintf(os.Stderr, "mmap fd 3 failed: %v\n", err)
		os.Exit(3)
	}
	defer func() { _ = syscall.Munmap(shm) }()
	positions := make([]uint32, maxSlots)
	meta := LlmServerMeta{VocabSize: vocabSize, TopK: topK}

	readExact := func(p []byte) bool {
		_, err := io.ReadFull(os.Stdin, p)
		return err == nil
	}
	writeAll := func(p []byte) {
		if _, err := os.Stdout.Write(p); err != nil {
			os.Exit(1)
		}
	}
	for {
		var hdrBuf [HeaderSize]byte
		_, err := io.ReadFull(os.Stdin, hdrBuf[:])
		if err != nil {
			if errors.Is(err, io.EOF) {
				os.Exit(0) // clean EOF shutdown
			}
			os.Exit(1)
		}
		hdr := DecodeHeader(hdrBuf)
		switch hdr.Tag {
		case TagPrefillChunk:
			var fixed [12]byte
			if !readExact(fixed[:]) {
				os.Exit(1)
			}
			slot, pos, count := binary.LittleEndian.Uint32(fixed[0:4]), binary.LittleEndian.Uint32(fixed[4:8]), binary.LittleEndian.Uint32(fixed[8:12])
			if count > uint32(maxPrefill) {
				os.Exit(1) // real ELF: shutdown_trunc
			}
			toks := make([]uint32, count)
			for i := range toks {
				var b [4]byte
				if !readExact(b[:]) {
					os.Exit(1)
				}
				toks[i] = binary.LittleEndian.Uint32(b[:])
			}
			if slot >= uint32(maxSlots) {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadSlot)
				writeAll(pkt[:])
				continue
			}
			if count == 0 || pos != positions[slot] || uint64(pos)+uint64(count) > uint64(ctxLen) {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadPos)
				writeAll(pkt[:])
				continue
			}
			bad := false
			for _, tok := range toks {
				if tok >= uint32(vocabSize) {
					bad = true
				}
			}
			if bad {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadPos)
				writeAll(pkt[:])
				continue
			}
			positions[slot] = pos + count
			writeAll(EncodePrefillOK(hdr.ReqID, slot, pos+count))
		case TagDecodeBatch:
			var fixed [16]byte
			if !readExact(fixed[:]) {
				os.Exit(1)
			}
			count := binary.LittleEndian.Uint32(fixed[0:4])
			seed := binary.LittleEndian.Uint64(fixed[8:16])
			_ = seed
			type item struct{ slot, pos, tok, flags uint32 }
			items := make([]item, count)
			for i := range items {
				var b [16]byte
				if !readExact(b[:]) {
					os.Exit(1)
				}
				items[i] = item{binary.LittleEndian.Uint32(b[0:4]), binary.LittleEndian.Uint32(b[4:8]), binary.LittleEndian.Uint32(b[8:12]), binary.LittleEndian.Uint32(b[12:16])}
			}
			badSlot, badPos := false, false
			seen := map[uint32]bool{}
			for _, it := range items {
				if it.slot >= uint32(maxSlots) || seen[it.slot] {
					badSlot = true
				}
				seen[it.slot] = true
			}
			if !badSlot {
				for _, it := range items {
					if it.pos != positions[it.slot] || it.pos >= uint32(ctxLen) || it.tok >= uint32(vocabSize) {
						badPos = true
					}
				}
			}
			if badSlot {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadSlot)
				writeAll(pkt[:])
				continue
			}
			if badPos {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadPos)
				writeAll(pkt[:])
				continue
			}
			toks := make([]uint32, count)
			for i, it := range items {
				if it.flags&DecodeFlagNoLogits != 0 {
					positions[it.slot] = it.pos + 1
					toks[i] = 0
					continue
				}
				entries := mockTopKEntries(meta, it.tok)
				win := EncodeSlotTopKBytes(topK, entries, false, 0, 0)
				copy(shm[int(it.slot)*slotStride+outOffset:int(it.slot)*slotStride+outOffset+outBytes], win)
				positions[it.slot] = it.pos + 1
				toks[i] = entries[0].TokenID
			}
			writeAll(EncodeDecodeTokens(hdr.ReqID, toks))
		case TagFreeSlot:
			var b [4]byte
			if !readExact(b[:]) {
				os.Exit(1)
			}
			slot := binary.LittleEndian.Uint32(b[:])
			if slot >= uint32(maxSlots) {
				pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadSlot)
				writeAll(pkt[:])
				continue
			}
			positions[slot] = 0
			pkt := EncodeFreeOK(hdr.ReqID, slot)
			writeAll(pkt[:])
		default:
			pkt := EncodeResponse(TagErr, hdr.ReqID, ErrBadTag)
			writeAll(pkt[:])
		}
	}
}

func TestStartLlmEndToEndLinux(t *testing.T) {
	dir := t.TempDir()
	maxSlots, topK, vocab, ctxLen, maxPrefill := 2, 4, 128, 64, 16
	lay, err := CanonicalLlmShmLayout(maxSlots, topK)
	if err != nil {
		t.Fatal(err)
	}
	testBin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	script := fmt.Sprintf(`#!/bin/sh
export GO_WANT_VANESERVER_LLM_HELPER=1
export VANE_LLM_MAX_SLOTS=%d
export VANE_LLM_TOP_K=%d
export VANE_LLM_TOTAL_SIZE=%d
export VANE_LLM_SLOT_STRIDE=%d
export VANE_LLM_OUT_OFFSET=%d
export VANE_LLM_OUT_BYTES=%d
export VANE_LLM_VOCAB=%d
export VANE_LLM_CTX_LEN=%d
export VANE_LLM_MAX_PREFILL=%d
exec '%s' -test.run='^TestLlmHelperProcess$'
`, maxSlots, topK, lay.TotalSize, lay.SlotStride, lay.OutOffset, lay.OutBytes, vocab, ctxLen, maxPrefill,
		strings.ReplaceAll(testBin, "'", "'\\''"))
	elfPath := filepath.Join(dir, "model.elf")
	if err := os.WriteFile(elfPath, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	elfInfo, err := os.Stat(elfPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "model.bundle"), make([]byte, 16384), 0o600); err != nil {
		t.Fatal(err)
	}
	meta := LlmServerMeta{
		Version: 1, Format: "vaneserver-llm", Arch: "qwen2",
		ElfPath: "model.elf", BundlePath: "model.bundle", TokenizerPath: "tokenizer.json",
		ElfBytes: int(elfInfo.Size()), BundleBytes: 16384, NumProgs: 1,
		HiddenSize: 128, NumLayers: 1, NumHeads: 4, NumKVHeads: 2, HeadDim: 32,
		VocabSize: vocab, CtxLen: ctxLen, PrefillLen: 0, MaxSlots: maxSlots, TopK: topK,
		MaxPrefillTokens: maxPrefill, RopeTheta: 10000, MaskValue: -65504, MaskFP16: 0xfbff,
		BosTokenID: -1, EosTokenIDs: []int{2}, ShmSlotLayout: lay,
	}
	data, err := json.Marshal(meta)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "server_meta.json"), data, 0o600); err != nil {
		t.Fatal(err)
	}

	ctx := context.Background()
	c, err := StartLlm(ctx, dir, &LlmClientOptions{Seed: 7})
	if err != nil {
		t.Fatalf("StartLlm: %v", err)
	}
	if c.ShmTotalBytes() != lay.TotalSize {
		t.Fatalf("ShmTotalBytes = %d, want %d", c.ShmTotalBytes(), lay.TotalSize)
	}
	res, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2, 3, 4})
	if err != nil {
		t.Fatalf("PrefillChunk: %v", err)
	}
	if res.NewPos != 4 {
		t.Fatalf("NewPos = %d", res.NewPos)
	}
	results, err := c.DecodeBatch(ctx, []DecodeItem{
		{SlotID: 0, Pos: 4, TokenID: 5},
		{SlotID: 1, Pos: 0, TokenID: 6},
	})
	if err != nil {
		t.Fatalf("DecodeBatch: %v", err)
	}
	if len(results) != 2 || len(results[0].Entries) != topK || results[0].Token != (5*31+7)%128 {
		t.Fatalf("unexpected real-server results: %+v", results)
	}
	if err := c.FreeSlot(ctx, 1); err != nil {
		t.Fatalf("FreeSlot: %v", err)
	}
	if err := c.Close(); err != nil {
		t.Fatalf("Close (clean EOF shutdown): %v", err)
	}
	if err := c.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	// Non-.json meta file path must load directly via os.Stat without assuming a directory.
	txtMetaPath := filepath.Join(dir, "server_meta.txt")
	if err := os.WriteFile(txtMetaPath, data, 0o600); err != nil {
		t.Fatal(err)
	}
	cTxt, err := StartLlm(ctx, txtMetaPath, nil)
	if err != nil {
		t.Fatalf("StartLlm(server_meta.txt): %v", err)
	}
	if err := cTxt.Close(); err != nil {
		t.Fatalf("cTxt.Close: %v", err)
	}
	// A directory whose name ends in ".json" must still be treated as a model directory.
	jsonDir := filepath.Join(t.TempDir(), "model.json")
	if err := os.Mkdir(jsonDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(jsonDir, "model.elf"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(jsonDir, "model.bundle"), make([]byte, 16384), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(jsonDir, "server_meta.json"), data, 0o600); err != nil {
		t.Fatal(err)
	}
	cJsonDir, err := StartLlm(ctx, jsonDir, nil)
	if err != nil {
		t.Fatalf("StartLlm(model.json dir): %v", err)
	}
	if err := cJsonDir.Close(); err != nil {
		t.Fatalf("cJsonDir.Close: %v", err)
	}
	// Bundle size mismatch is rejected before spawn.
	if err := os.WriteFile(filepath.Join(dir, "model.bundle"), make([]byte, 8192), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := StartLlm(ctx, dir, nil); err == nil {
		t.Fatal("expected error for bundle size mismatch")
	}
}

// TestLlmHangHelperProcess reads exactly one request header and then
// blocks on the next read (never replying). Clean stdin EOF exits 0.
func TestLlmHangHelperProcess(t *testing.T) {
	if os.Getenv("GO_WANT_VANESERVER_LLM_HANG_HELPER") != "1" {
		return
	}
	var hdrBuf [HeaderSize]byte
	if _, err := io.ReadFull(os.Stdin, hdrBuf[:]); err != nil {
		if errors.Is(err, io.EOF) {
			os.Exit(0)
		}
		os.Exit(1)
	}
	// Never reply; wait for the next request (or EOF on Close).
	for {
		if _, err := io.ReadFull(os.Stdin, hdrBuf[:]); err != nil {
			if errors.Is(err, io.EOF) {
				os.Exit(0)
			}
			os.Exit(1)
		}
	}
}

// TestStartLlmCtxCancelThenClose races a mid-read ctx cancellation
// against an immediate Close under -race: the cancelled read must drain
// its goroutine, and Close must reap the child without touching stdout
// concurrently.
func TestStartLlmCtxCancelThenClose(t *testing.T) {
	dir := t.TempDir()
	maxSlots, topK, vocab, ctxLen, maxPrefill := 2, 4, 128, 64, 16
	lay, err := CanonicalLlmShmLayout(maxSlots, topK)
	if err != nil {
		t.Fatal(err)
	}
	testBin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	script := fmt.Sprintf(`#!/bin/sh
export GO_WANT_VANESERVER_LLM_HANG_HELPER=1
exec '%s' -test.run='^TestLlmHangHelperProcess$'
`, strings.ReplaceAll(testBin, "'", "'\\''"))
	elfPath := filepath.Join(dir, "model.elf")
	if err := os.WriteFile(elfPath, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	elfInfo, err := os.Stat(elfPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "model.bundle"), make([]byte, 16384), 0o600); err != nil {
		t.Fatal(err)
	}
	meta := LlmServerMeta{
		Version: 1, Format: "vaneserver-llm", Arch: "qwen2",
		ElfPath: "model.elf", BundlePath: "model.bundle", TokenizerPath: "tokenizer.json",
		ElfBytes: int(elfInfo.Size()), BundleBytes: 16384, NumProgs: 1,
		HiddenSize: 128, NumLayers: 1, NumHeads: 4, NumKVHeads: 2, HeadDim: 32,
		VocabSize: vocab, CtxLen: ctxLen, PrefillLen: 0, MaxSlots: maxSlots, TopK: topK,
		MaxPrefillTokens: maxPrefill, RopeTheta: 10000, MaskValue: -65504, MaskFP16: 0xfbff,
		BosTokenID: -1, EosTokenIDs: []int{2}, ShmSlotLayout: lay,
	}
	data, err := json.Marshal(meta)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "server_meta.json"), data, 0o600); err != nil {
		t.Fatal(err)
	}

	c, err := StartLlm(context.Background(), dir, nil)
	if err != nil {
		t.Fatalf("StartLlm: %v", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 300*time.Millisecond)
	defer cancel()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("expected context.DeadlineExceeded, got %v", err)
	}
	closeDone := make(chan error, 1)
	go func() { closeDone <- c.Close() }()
	select {
	case <-closeDone:
		// Close kills a broken child before Wait, so exit status may be signal: killed or 0.
	case <-time.After(2 * time.Second):
		t.Fatal("Close after ctx cancel hung > 2s")
	}
	if err := c.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
}

// TestLlmWedgedHelperProcess ignores stdin EOF completely (simulating a
// wedged child that never exits on EOF) so TestStartLlmWedgedChildClose
// verifies LlmClient.Close kills and reaps it promptly.
func TestLlmWedgedHelperProcess(t *testing.T) {
	if os.Getenv("GO_WANT_VANESERVER_LLM_WEDGED_HELPER") != "1" {
		return
	}
	time.Sleep(time.Hour)
	os.Exit(0)
}

func TestStartLlmWedgedChildClose(t *testing.T) {
	dir := t.TempDir()
	maxSlots, topK, vocab, ctxLen, maxPrefill := 2, 4, 128, 64, 16
	lay, err := CanonicalLlmShmLayout(maxSlots, topK)
	if err != nil {
		t.Fatal(err)
	}
	testBin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	script := fmt.Sprintf(`#!/bin/sh
export GO_WANT_VANESERVER_LLM_WEDGED_HELPER=1
exec '%s' -test.run='^TestLlmWedgedHelperProcess$'
`, strings.ReplaceAll(testBin, "'", "'\\''"))
	elfPath := filepath.Join(dir, "model.elf")
	if err := os.WriteFile(elfPath, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	elfInfo, err := os.Stat(elfPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "model.bundle"), make([]byte, 16384), 0o600); err != nil {
		t.Fatal(err)
	}
	meta := LlmServerMeta{
		Version: 1, Format: "vaneserver-llm", Arch: "qwen2",
		ElfPath: "model.elf", BundlePath: "model.bundle", TokenizerPath: "tokenizer.json",
		ElfBytes: int(elfInfo.Size()), BundleBytes: 16384, NumProgs: 1,
		HiddenSize: 128, NumLayers: 1, NumHeads: 4, NumKVHeads: 2, HeadDim: 32,
		VocabSize: vocab, CtxLen: ctxLen, PrefillLen: 0, MaxSlots: maxSlots, TopK: topK,
		MaxPrefillTokens: maxPrefill, RopeTheta: 10000, MaskValue: -65504, MaskFP16: 0xfbff,
		BosTokenID: -1, EosTokenIDs: []int{2}, ShmSlotLayout: lay,
	}
	data, err := json.Marshal(meta)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "server_meta.json"), data, 0o600); err != nil {
		t.Fatal(err)
	}

	c, err := StartLlm(context.Background(), dir, nil)
	if err != nil {
		t.Fatalf("StartLlm: %v", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
	defer cancel()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("expected context.DeadlineExceeded, got %v", err)
	}
	start := time.Now()
	closeDone := make(chan error, 1)
	go func() { closeDone <- c.Close() }()
	select {
	case closeErr := <-closeDone:
		if closeErr == nil {
			t.Fatal("expected non-nil Close error after killing wedged child")
		}
		if elapsed := time.Since(start); elapsed >= 2*time.Second {
			t.Fatalf("Close took %v, expected < 2s", elapsed)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("Close hung > 2s on wedged child that ignores stdin EOF")
	}
}
