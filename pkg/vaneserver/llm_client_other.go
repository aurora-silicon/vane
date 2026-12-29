//go:build !linux

package vaneserver

import "context"

// startLlmTransport returns ErrUnsupportedPlatform on non-Linux
// platforms; use NewMockLlmClient for portable tests.
func startLlmTransport(ctx context.Context, elfPath, bundlePath string, meta LlmServerMeta) (llmTransport, error) {
	return nil, ErrUnsupportedPlatform
}
