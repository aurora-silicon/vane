package vaneserver

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sync"
)

// LlmClientOptions configures StartLlm.
type LlmClientOptions struct {
	// Seed is the deterministic sampling seed sent with every
	// TAG_DECODE_BATCH request.
	Seed uint64
	// ElfPath overrides meta.elf_path (resolved against the model dir).
	ElfPath string
	// BundlePath overrides meta.bundle_path (resolved against the model dir).
	BundlePath string
	// MetaPath overrides the meta file location when the first argument
	// is a directory.
	MetaPath string
}

// llmTransport is the byte-pipe + SHM abstraction behind LlmClient.
// Implementations must write SHM before returning a response (the real
// ELF does exactly this), so reading SHM after the response is safe.
type llmTransport interface {
	write(ctx context.Context, p []byte) error
	readFull(ctx context.Context, p []byte) error
	shm() []byte
	close(kill bool) error
}

// LlmClient drives one persistent vaneserver-llm server: fd 3 carries
// the SHM_SLOT Top-K region and fd 4 carries the weights bundle. All
// methods are safe for concurrent use; request/response framing is
// serialized by an internal mutex. Per-slot positions are tracked
// client-side and validated before any bytes are sent, because the
// real ELF exits (shutdown_trunc) on a prefill count above
// maxPrefillTokens and answers TAG_ERR on other bad requests.
type LlmClient struct {
	mu        sync.Mutex
	meta      LlmServerMeta
	transport llmTransport
	seed      uint64
	reqID     uint64
	positions []uint32
	brokenErr error
	closed    bool
	// mockState is non-nil only for clients from NewMockLlmClient
	// (default fake server), allowing fault injection in tests.
	mockState *mockLlmServerState
}

// StartLlm loads server_meta.json from dirOrMetaPath (a model directory
// or a direct path to server_meta.json), resolves model.elf and
// model.bundle, allocates SHM of exactly shm_slot_layout.total_size,
// and spawns the server with fd 3 = SHM and fd 4 = weights bundle
// (read-only). On non-Linux platforms it returns ErrUnsupportedPlatform.
func StartLlm(ctx context.Context, dirOrMetaPath string, opts *LlmClientOptions) (*LlmClient, error) {
	if ctx == nil {
		return nil, errors.New("vaneserver: StartLlm: nil context")
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if dirOrMetaPath == "" {
		return nil, errors.New("vaneserver: StartLlm: path is required")
	}
	var o LlmClientOptions
	if opts != nil {
		o = *opts
	}
	metaPath := dirOrMetaPath
	dir := filepath.Dir(dirOrMetaPath)
	if info, err := os.Stat(dirOrMetaPath); err == nil && info.IsDir() {
		dir = dirOrMetaPath
		if o.MetaPath != "" {
			metaPath = o.MetaPath
			if !filepath.IsAbs(metaPath) {
				metaPath = filepath.Join(dir, metaPath)
			}
		} else {
			metaPath = filepath.Join(dir, "server_meta.json")
		}
	}
	meta, err := LoadLlmMeta(metaPath)
	if err != nil {
		return nil, err
	}
	meta.ShmSlotLayout.TopK = meta.TopK
	elfRel, bundleRel := meta.ElfPath, meta.BundlePath
	if o.ElfPath != "" {
		elfRel = o.ElfPath
	}
	if o.BundlePath != "" {
		bundleRel = o.BundlePath
	}
	elfPath := resolveModelPath(dir, elfRel)
	bundlePath := resolveModelPath(dir, bundleRel)
	if st, err := os.Stat(elfPath); err != nil {
		return nil, fmt.Errorf("vaneserver: StartLlm: stat elf %q: %w", elfPath, err)
	} else if st.Size() != int64(meta.ElfBytes) {
		return nil, fmt.Errorf("vaneserver: StartLlm: elf %q size %d != meta elf_bytes %d", elfPath, st.Size(), meta.ElfBytes)
	}
	if st, err := os.Stat(bundlePath); err != nil {
		return nil, fmt.Errorf("vaneserver: StartLlm: stat bundle %q: %w", bundlePath, err)
	} else if st.Size() != int64(meta.BundleBytes) {
		return nil, fmt.Errorf("vaneserver: StartLlm: bundle %q size %d != meta bundle_bytes %d", bundlePath, st.Size(), meta.BundleBytes)
	}
	tr, err := startLlmTransport(ctx, elfPath, bundlePath, meta)
	if err != nil {
		return nil, err
	}
	return &LlmClient{
		meta:      meta,
		transport: tr,
		seed:      o.Seed,
		positions: make([]uint32, meta.MaxSlots),
	}, nil
}

func resolveModelPath(dir, rel string) string {
	if filepath.IsAbs(rel) {
		return rel
	}
	return filepath.Join(dir, rel)
}

// NewMockLlmClient returns an LlmClient backed by an in-memory fake
// server implementing the LlmServer.lean semantics (position tracking,
// TAG_ERR validation, per-slot NaN auto-reset writing SHM Top-K headers,
// FreeSlot resets). No process or hardware is required.
func NewMockLlmClient(meta LlmServerMeta) (*LlmClient, error) {
	return NewMockLlmClientWithHandler(meta, nil)
}

// NewMockLlmClientWithHandler is NewMockLlmClient with a custom request
// handler (req bytes, shm image) -> response bytes. A nil handler uses
// the default fake server.
func NewMockLlmClientWithHandler(meta LlmServerMeta, handler LlmMockHandler) (*LlmClient, error) {
	if err := meta.Validate(); err != nil {
		return nil, err
	}
	meta.ShmSlotLayout.TopK = meta.TopK
	var state *mockLlmServerState
	if handler == nil {
		handler, state = newMockLlmServerHandler(meta)
	}
	tr := &mockLlmTransport{
		shmBytes: make([]byte, meta.ShmSlotLayout.TotalSize),
		handler:  handler,
	}
	return &LlmClient{
		meta:      meta,
		transport: tr,
		positions: make([]uint32, meta.MaxSlots),
		mockState: state,
	}, nil
}

// LlmMockHandler processes one encoded request against the mock SHM
// image and returns the encoded response. It must write SHM before
// returning a decode response.
type LlmMockHandler func(req []byte, shm []byte) ([]byte, error)

// Meta returns a deep copy of the client's validated server metadata.
func (c *LlmClient) Meta() LlmServerMeta { return c.meta.Clone() }

// Layout returns the canonical SHM_SLOT layout.
func (c *LlmClient) Layout() LlmShmSlotLayout { return c.meta.ShmSlotLayout }

// ShmTotalBytes returns the exact SHM allocation size in bytes.
func (c *LlmClient) ShmTotalBytes() int { return c.meta.ShmSlotLayout.TotalSize }

// Positions returns a snapshot of the client-tracked per-slot positions.
func (c *LlmClient) Positions() []uint32 {
	c.mu.Lock()
	defer c.mu.Unlock()
	out := make([]uint32, len(c.positions))
	copy(out, c.positions)
	return out
}

func (c *LlmClient) checkLocked(ctx context.Context) error {
	if ctx == nil {
		return errors.New("vaneserver: llm: nil context")
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if c.closed {
		return ErrClosed
	}
	if c.brokenErr != nil {
		return c.brokenErr
	}
	return nil
}

func (c *LlmClient) nextReqIDLocked() uint64 {
	c.reqID++
	if c.reqID == 0 {
		c.reqID = 1
	}
	return c.reqID
}

func (c *LlmClient) failLocked(err error) error {
	if c.brokenErr == nil {
		c.brokenErr = err
	}
	return c.brokenErr
}

func (c *LlmClient) writeLocked(ctx context.Context, p []byte) error {
	if err := c.transport.write(ctx, p); err != nil {
		return c.failLocked(fmt.Errorf("vaneserver: llm write: %w", err))
	}
	return nil
}

func (c *LlmClient) readLocked(ctx context.Context, p []byte) error {
	if err := c.transport.readFull(ctx, p); err != nil {
		return c.failLocked(fmt.Errorf("vaneserver: llm read: %w", err))
	}
	return nil
}

// readHeaderLocked reads and validates a 16-byte response header.
func (c *LlmClient) readHeaderLocked(ctx context.Context, reqID uint64) (PacketHeader, error) {
	var buf [HeaderSize]byte
	if err := c.readLocked(ctx, buf[:]); err != nil {
		return PacketHeader{}, err
	}
	hdr := DecodeHeader(buf)
	if hdr.ReqID != reqID {
		return PacketHeader{}, c.failLocked(fmt.Errorf("vaneserver: llm response reqId mismatch: got %d, want %d", hdr.ReqID, reqID))
	}
	if hdr.Flags != 0 {
		return PacketHeader{}, c.failLocked(fmt.Errorf("vaneserver: llm unexpected non-zero response flags 0x%x (req %d)", hdr.Flags, reqID))
	}
	return hdr, nil
}

// readErrLocked reads a TAG_ERR payload and returns *ServerError
// (in-band: the server stays alive).
func (c *LlmClient) readErrLocked(ctx context.Context, reqID uint64) error {
	var buf [4]byte
	if err := c.readLocked(ctx, buf[:]); err != nil {
		return err
	}
	return &ServerError{ReqID: reqID, Code: binary.LittleEndian.Uint32(buf[:])}
}

// PrefillChunk prefills tokens into slot at pos and returns a TopKResult
// carrying the TAG_PREFILL_OK newPos. Prefill never mutates SHM_SLOT.
// A NaN fault returns the result with Poisoned/NaNDetected set plus a
// *SlotNaNError; the server stays alive and the slot auto-resets to
// pos 0. All validation is client-side (the real ELF exits on a count
// above maxPrefillTokens), and decode-only servers
// (max_prefill_tokens == 0) return ErrPrefillUnsupported without
// sending anything.
func (c *LlmClient) PrefillChunk(ctx context.Context, slotID int, pos uint32, tokenIDs []uint32) (TopKResult, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if err := c.checkLocked(ctx); err != nil {
		return TopKResult{}, err
	}
	if slotID < 0 || slotID >= c.meta.MaxSlots {
		return TopKResult{}, fmt.Errorf("%w: %d (max_slots=%d)", ErrInvalidSlot, slotID, c.meta.MaxSlots)
	}
	if c.meta.MaxPrefillTokens == 0 {
		return TopKResult{}, ErrPrefillUnsupported
	}
	if len(tokenIDs) == 0 {
		return TopKResult{}, fmt.Errorf("vaneserver: llm prefill: empty token list")
	}
	if len(tokenIDs) > c.meta.MaxPrefillTokens {
		return TopKResult{}, fmt.Errorf("vaneserver: llm prefill: %d tokens exceeds max_prefill_tokens %d", len(tokenIDs), c.meta.MaxPrefillTokens)
	}
	if pos != c.positions[slotID] {
		return TopKResult{}, fmt.Errorf("vaneserver: llm prefill: pos %d != tracked slot %d position %d", pos, slotID, c.positions[slotID])
	}
	if uint64(pos)+uint64(len(tokenIDs)) > uint64(c.meta.CtxLen) {
		return TopKResult{}, fmt.Errorf("vaneserver: llm prefill: pos %d + %d tokens exceeds ctx_len %d", pos, len(tokenIDs), c.meta.CtxLen)
	}
	for i, tok := range tokenIDs {
		if tok >= uint32(c.meta.VocabSize) {
			return TopKResult{}, fmt.Errorf("vaneserver: llm prefill: token[%d] %d >= vocab_size %d", i, tok, c.meta.VocabSize)
		}
	}
	reqID := c.nextReqIDLocked()
	if err := c.writeLocked(ctx, EncodePrefillChunk(reqID, uint32(slotID), pos, tokenIDs)); err != nil {
		return TopKResult{}, err
	}
	hdr, err := c.readHeaderLocked(ctx, reqID)
	if err != nil {
		return TopKResult{}, err
	}
	if hdr.Tag == TagErr {
		return TopKResult{}, c.readErrLocked(ctx, reqID)
	}
	if hdr.Tag != TagPrefillOK {
		return TopKResult{}, c.failLocked(fmt.Errorf("vaneserver: llm unexpected prefill response tag 0x%x (req %d)", hdr.Tag, reqID))
	}
	var payload [8]byte
	if err := c.readLocked(ctx, payload[:]); err != nil {
		return TopKResult{}, err
	}
	respSlot := binary.LittleEndian.Uint32(payload[0:4])
	newPos := binary.LittleEndian.Uint32(payload[4:8])
	if respSlot != uint32(slotID) {
		return TopKResult{}, c.failLocked(fmt.Errorf("vaneserver: llm TAG_PREFILL_OK slot mismatch: got %d, want %d (req %d)", respSlot, slotID, reqID))
	}
	res := TopKResult{SlotID: slotID, Pos: pos, NewPos: newPos}
	if newPos == PosPoisoned {
		res.Poisoned = true
		res.NaNDetected = true
		res.NextPos = 0
		c.positions[slotID] = 0
		return res, &SlotNaNError{SlotID: slotID, Poisoned: true}
	}
	if want := pos + uint32(len(tokenIDs)); newPos != want {
		return TopKResult{}, c.failLocked(fmt.Errorf("vaneserver: llm TAG_PREFILL_OK newPos %d != pos %d + %d tokens (req %d)", newPos, pos, len(tokenIDs), reqID))
	}
	res.NextPos = newPos
	c.positions[slotID] = newPos
	return res, nil
}

// DecodeBatch decodes one step per item and returns one TopKResult per
// item, parsed from the SHM_SLOT Top-K header + entries after the
// TAG_DECODE_TOKENS response. Items must target distinct slots at their
// tracked positions. A NaN-faulted slot yields a result with
// NaNDetected set and a *SlotNaNError for the first such slot, while
// every other result is still returned intact and the server stays
// alive. DECODE_FLAG_NO_LOGITS items (token != TokenInvalid) skip the
// SHM read because the server leaves SHM untouched for them.
func (c *LlmClient) DecodeBatch(ctx context.Context, items []DecodeItem) ([]TopKResult, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if err := c.checkLocked(ctx); err != nil {
		return nil, err
	}
	if len(items) == 0 {
		return nil, fmt.Errorf("vaneserver: llm decode batch: empty item list")
	}
	if len(items) > c.meta.MaxSlots {
		return nil, fmt.Errorf("vaneserver: llm decode batch: %d items exceeds max_slots %d", len(items), c.meta.MaxSlots)
	}
	seen := make(map[uint32]bool, len(items))
	for i, it := range items {
		if it.SlotID >= uint32(c.meta.MaxSlots) {
			return nil, fmt.Errorf("%w: %d (max_slots=%d)", ErrInvalidSlot, it.SlotID, c.meta.MaxSlots)
		}
		if seen[it.SlotID] {
			return nil, fmt.Errorf("vaneserver: llm decode batch: duplicate slot %d", it.SlotID)
		}
		seen[it.SlotID] = true
		if it.Pos != c.positions[it.SlotID] {
			return nil, fmt.Errorf("vaneserver: llm decode batch: item[%d] pos %d != tracked slot %d position %d", i, it.Pos, it.SlotID, c.positions[it.SlotID])
		}
		if uint64(it.Pos) >= uint64(c.meta.CtxLen) {
			return nil, fmt.Errorf("vaneserver: llm decode batch: item[%d] pos %d >= ctx_len %d", i, it.Pos, c.meta.CtxLen)
		}
		if it.TokenID >= uint32(c.meta.VocabSize) {
			return nil, fmt.Errorf("vaneserver: llm decode batch: item[%d] token %d >= vocab_size %d", i, it.TokenID, c.meta.VocabSize)
		}
		if it.Flags&^DecodeFlagNoLogits != 0 {
			return nil, fmt.Errorf("vaneserver: llm decode batch: item[%d] has unsupported flags 0x%x", i, it.Flags)
		}
	}
	reqID := c.nextReqIDLocked()
	if err := c.writeLocked(ctx, EncodeDecodeBatch(reqID, c.seed, items)); err != nil {
		return nil, err
	}
	hdr, err := c.readHeaderLocked(ctx, reqID)
	if err != nil {
		return nil, err
	}
	if hdr.Tag == TagErr {
		return nil, c.readErrLocked(ctx, reqID)
	}
	if hdr.Tag != TagDecodeTokens {
		return nil, c.failLocked(fmt.Errorf("vaneserver: llm unexpected decode response tag 0x%x (req %d)", hdr.Tag, reqID))
	}
	var countBuf [4]byte
	if err := c.readLocked(ctx, countBuf[:]); err != nil {
		return nil, err
	}
	count := binary.LittleEndian.Uint32(countBuf[:])
	if uint64(count) != uint64(len(items)) {
		return nil, c.failLocked(fmt.Errorf("vaneserver: llm TAG_DECODE_TOKENS count %d != batch size %d (req %d)", count, len(items), reqID))
	}
	toks := make([]uint32, len(items))
	for i := range toks {
		var buf [4]byte
		if err := c.readLocked(ctx, buf[:]); err != nil {
			return nil, err
		}
		toks[i] = binary.LittleEndian.Uint32(buf[:])
	}
	results := make([]TopKResult, len(items))
	var firstNaN *SlotNaNError
	for i, it := range items {
		tok := toks[i]
		noLogits := it.Flags&DecodeFlagNoLogits != 0
		if noLogits && tok != TokenInvalid {
			if tok != 0 {
				return nil, c.failLocked(fmt.Errorf("vaneserver: llm decode slot %d: no-logits TAG_DECODE_TOKENS token %d != 0 (req %d)", it.SlotID, tok, reqID))
			}
			// SHM untouched on success: report the response token only.
			results[i] = TopKResult{SlotID: int(it.SlotID), Pos: it.Pos, NextPos: it.Pos + 1, Token: tok, NoLogits: true}
			continue
		}
		parsed, err := DecodeSlotTopK(c.transport.shm(), c.meta.ShmSlotLayout, int(it.SlotID))
		if err != nil {
			return nil, c.failLocked(err)
		}
		parsed.Pos = it.Pos
		parsed.NoLogits = noLogits
		if parsed.NaNDetected {
			if tok != TokenInvalid {
				return nil, c.failLocked(fmt.Errorf("vaneserver: llm decode slot %d: SHM NaN-reset but TAG_DECODE_TOKENS token %d != TOKEN_INVALID (req %d)", it.SlotID, tok, reqID))
			}
			parsed.Token = TokenInvalid
			parsed.NextPos = 0
			if firstNaN == nil {
				firstNaN = &SlotNaNError{SlotID: int(it.SlotID), FaultStage: parsed.FaultStage, FaultOffset: parsed.FaultOffset}
			}
		} else {
			if tok == TokenInvalid {
				return nil, c.failLocked(fmt.Errorf("vaneserver: llm decode slot %d: TAG_DECODE_TOKENS token is TOKEN_INVALID but SHM status is OK (req %d)", it.SlotID, reqID))
			}
			if parsed.Token != tok {
				return nil, c.failLocked(fmt.Errorf("vaneserver: llm decode slot %d: SHM top token %d != TAG_DECODE_TOKENS token %d (req %d)", it.SlotID, parsed.Token, tok, reqID))
			}
			parsed.NextPos = it.Pos + 1
		}
		results[i] = parsed
	}
	for i, it := range items {
		c.positions[it.SlotID] = results[i].NextPos
	}
	if firstNaN != nil {
		return results, firstNaN
	}
	return results, nil
}

// FreeSlot resets one KV slot and validates the TAG_FREE_OK reply.
func (c *LlmClient) FreeSlot(ctx context.Context, slotID int) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if err := c.checkLocked(ctx); err != nil {
		return err
	}
	if slotID < 0 || slotID >= c.meta.MaxSlots {
		return fmt.Errorf("%w: %d (max_slots=%d)", ErrInvalidSlot, slotID, c.meta.MaxSlots)
	}
	reqID := c.nextReqIDLocked()
	pkt := EncodeFreeSlot(reqID, uint32(slotID))
	if err := c.writeLocked(ctx, pkt[:]); err != nil {
		return err
	}
	hdr, err := c.readHeaderLocked(ctx, reqID)
	if err != nil {
		return err
	}
	if hdr.Tag == TagErr {
		return c.readErrLocked(ctx, reqID)
	}
	if hdr.Tag != TagFreeOK {
		return c.failLocked(fmt.Errorf("vaneserver: llm unexpected free-slot response tag 0x%x (req %d)", hdr.Tag, reqID))
	}
	var buf [4]byte
	if err := c.readLocked(ctx, buf[:]); err != nil {
		return err
	}
	if respSlot := binary.LittleEndian.Uint32(buf[:]); respSlot != uint32(slotID) {
		return c.failLocked(fmt.Errorf("vaneserver: llm TAG_FREE_OK slot mismatch: got %d, want %d (req %d)", respSlot, slotID, reqID))
	}
	c.positions[slotID] = 0
	return nil
}

// Close shuts the server down cleanly: the wire protocol has no
// shutdown opcode, so Close closes stdin (clean EOF at byte 0, exit 0)
// and the transport waits/reaps the child and unmaps SHM. Close is
// idempotent.
func (c *LlmClient) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return nil
	}
	c.closed = true
	if c.transport == nil {
		return nil
	}
	return c.transport.close(c.brokenErr != nil)
}

// mockLlmTransport is a synchronous in-memory llmTransport: write()
// stages one request, the next readFull() runs the handler (which
// writes SHM first) and streams its response back.
type mockLlmTransport struct {
	shmBytes []byte
	handler  LlmMockHandler
	pending  []byte
	resp     []byte
	closed   bool
}

func (t *mockLlmTransport) write(ctx context.Context, p []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if t.closed {
		return ErrClosed
	}
	t.pending = append([]byte(nil), p...)
	return nil
}

func (t *mockLlmTransport) readFull(ctx context.Context, p []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if t.closed {
		return ErrClosed
	}
	if len(t.resp) == 0 {
		if t.pending == nil {
			return io.ErrUnexpectedEOF
		}
		req := t.pending
		t.pending = nil
		resp, err := t.handler(req, t.shmBytes)
		if err != nil {
			return err
		}
		t.resp = append([]byte(nil), resp...)
	}
	if len(t.resp) < len(p) {
		// Truncated response: surface it instead of pretending the
		// caller got a full frame (which would parse garbage).
		t.resp = nil
		return io.ErrUnexpectedEOF
	}
	n := copy(p, t.resp)
	t.resp = t.resp[n:]
	return nil
}

func (t *mockLlmTransport) shm() []byte { return t.shmBytes }

func (t *mockLlmTransport) close(_ bool) error {
	t.closed = true
	t.pending = nil
	t.resp = nil
	t.shmBytes = nil
	return nil
}

// newMockLlmServerHandler returns a deterministic fake server. Slots
// flagged in nanSlots fault on decode (SHM NaN-reset header, token
// TOKEN_INVALID, position reset) and slots flagged in nanPrefillSlots
// fault on prefill (POS_POISONED). Tests reach these sets through
// mockLlmServerState.
type mockLlmServerState struct {
	positions       []uint32
	nanSlots        map[int]bool
	nanPrefillSlots map[int]bool
}

func newMockLlmServerHandler(meta LlmServerMeta) (LlmMockHandler, *mockLlmServerState) {
	st := &mockLlmServerState{
		positions:       make([]uint32, meta.MaxSlots),
		nanSlots:        make(map[int]bool),
		nanPrefillSlots: make(map[int]bool),
	}
	return func(req []byte, shm []byte) ([]byte, error) {
		if len(req) < HeaderSize {
			return nil, io.ErrUnexpectedEOF
		}
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		switch hdr.Tag {
		case TagPrefillChunk:
			if len(req) < LlmPrefillFixedBytes {
				return nil, io.ErrUnexpectedEOF
			}
			slot := binary.LittleEndian.Uint32(req[16:20])
			pos := binary.LittleEndian.Uint32(req[20:24])
			count := binary.LittleEndian.Uint32(req[24:28])
			if slot >= uint32(meta.MaxSlots) {
				return encodeErrResponse(hdr.ReqID, ErrBadSlot), nil
			}
			if count == 0 || count > uint32(meta.MaxPrefillTokens) || pos != st.positions[slot] ||
				uint64(pos)+uint64(count) > uint64(meta.CtxLen) || uint64(len(req)) < uint64(LlmPrefillFixedBytes)+4*uint64(count) {
				return encodeErrResponse(hdr.ReqID, ErrBadPos), nil
			}
			for i := uint32(0); i < count; i++ {
				if binary.LittleEndian.Uint32(req[LlmPrefillFixedBytes+4*i:]) >= uint32(meta.VocabSize) {
					return encodeErrResponse(hdr.ReqID, ErrBadPos), nil
				}
			}
			if st.nanPrefillSlots[int(slot)] {
				st.positions[slot] = 0
				return EncodePrefillOK(hdr.ReqID, slot, PosPoisoned), nil
			}
			st.positions[slot] = pos + count
			return EncodePrefillOK(hdr.ReqID, slot, pos+count), nil
		case TagDecodeBatch:
			if len(req) < LlmDecodeBatchFixedBytes {
				return nil, io.ErrUnexpectedEOF
			}
			count := binary.LittleEndian.Uint32(req[16:20])
			if count == 0 || count > uint32(meta.MaxSlots) ||
				uint64(len(req)) < uint64(LlmDecodeBatchFixedBytes)+uint64(LlmDecodeBatchItemBytes)*uint64(count) {
				return encodeErrResponse(hdr.ReqID, ErrBadSlot), nil
			}
			type item struct{ slot, pos, tok, flags uint32 }
			items := make([]item, count)
			seen := make(map[uint32]bool)
			for i := range items {
				off := LlmDecodeBatchFixedBytes + LlmDecodeBatchItemBytes*i
				items[i] = item{
					slot:  binary.LittleEndian.Uint32(req[off : off+4]),
					pos:   binary.LittleEndian.Uint32(req[off+4 : off+8]),
					tok:   binary.LittleEndian.Uint32(req[off+8 : off+12]),
					flags: binary.LittleEndian.Uint32(req[off+12 : off+16]),
				}
				if items[i].slot >= uint32(meta.MaxSlots) || seen[items[i].slot] {
					return encodeErrResponse(hdr.ReqID, ErrBadSlot), nil
				}
				seen[items[i].slot] = true
			}
			for _, it := range items {
				if it.pos != st.positions[it.slot] || it.pos >= uint32(meta.CtxLen) ||
					it.tok >= uint32(meta.VocabSize) || it.flags&^DecodeFlagNoLogits != 0 {
					return encodeErrResponse(hdr.ReqID, ErrBadPos), nil
				}
			}
			toks := make([]uint32, count)
			for i, it := range items {
				if st.nanSlots[int(it.slot)] {
					win := EncodeSlotTopKBytes(meta.TopK, nil, true, LlmFaultStageLMHead, it.tok)
					copy(shm[int(it.slot)*meta.ShmSlotLayout.SlotStride+meta.ShmSlotLayout.OutOffset:], win)
					st.positions[it.slot] = 0
					toks[i] = TokenInvalid
					continue
				}
				if it.flags&DecodeFlagNoLogits != 0 {
					st.positions[it.slot] = it.pos + 1
					toks[i] = 0
					continue
				}
				entries := mockTopKEntries(meta, it.tok)
				win := EncodeSlotTopKBytes(meta.TopK, entries, false, 0, 0)
				copy(shm[int(it.slot)*meta.ShmSlotLayout.SlotStride+meta.ShmSlotLayout.OutOffset:], win)
				st.positions[it.slot] = it.pos + 1
				toks[i] = entries[0].TokenID
			}
			return EncodeDecodeTokens(hdr.ReqID, toks), nil
		case TagFreeSlot:
			if len(req) < RespPacketSize {
				return nil, io.ErrUnexpectedEOF
			}
			slot := binary.LittleEndian.Uint32(req[16:20])
			if slot >= uint32(meta.MaxSlots) {
				return encodeErrResponse(hdr.ReqID, ErrBadSlot), nil
			}
			st.positions[slot] = 0
			pkt := EncodeFreeOK(hdr.ReqID, slot)
			return pkt[:], nil
		default:
			return encodeErrResponse(hdr.ReqID, ErrBadTag), nil
		}
	}, st
}

// mockTopKEntries builds deterministic descending-logit entries whose
// first token is a pure function of the consumed token.
func mockTopKEntries(meta LlmServerMeta, tok uint32) []TopKEntry {
	first := (tok*31 + 7) % uint32(meta.VocabSize)
	entries := make([]TopKEntry, meta.TopK)
	for i := range entries {
		entries[i] = TopKEntry{
			TokenID:   (first + uint32(i)) % uint32(meta.VocabSize),
			LogitFP16: uint16(0x3c00 - 0x40*i),
		}
	}
	return entries
}

// MockState returns the default fake server's state for fault
// injection (nanSlots, nanPrefillSlots), or nil for real servers and
// clients built with a custom handler.
func (c *LlmClient) MockState() *mockLlmServerState {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.mockState
}
