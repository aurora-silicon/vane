//go:build linux && !amd64 && !arm64

package vaneserver

// Sentinel value that triggers the unlinked temporary-file fallback in createShmFile.
const sysMemfdCreate = 0
