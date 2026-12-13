# Agent and contributor rules: vane

**Rulebook:** follow the Aurora Silicon rulebook, https://github.com/aurora-silicon/agent-guidelines/blob/main/AGENTS.md. It applies to every agent and contributor, whoever runs them. This file adds the repo specifics.

## Repo notes

- Default branch: `main`. Open pull requests against it from `feat/`, `fix/`, `chore/`, or `wip/` branches.
- Reviews and merges: Core and repo code owners (https://github.com/aurora-silicon/agent-guidelines/blob/main/policy/access-tiers.md).
- License: MIT (`LICENSE`).

## Build and test

```sh
nix flake check
nix build .#vane .#vane-runner .#vane-runner-arm64
```

`nixpkgs` is pinned in `flake.lock`; update it deliberately with `nix flake update`, in its own commit.

`nix flake check` runs:

- `lean-tests`: `vane-test`, including the cross-target smoke matrix over `Target.all`.
- `proof-audit`: `vane-audit --selftest` runs built-in positive/negative self-tests; `vane-audit` loads the compiled `.olean`s and checks that every `Vane.*` + `Main` constant uses only `propext`, `Classical.choice` and `Quot.sound`, declares no `axiom`, `unsafe`, `implemented_by` or `extern`, verifies all named `requiredResults` and pinned `requiredClosureHashes` over spec and semantic-vocabulary definitions, enforces all compiled `.olean` boundary guards (import-all gate, `Vane.Proofs` isolation, 6-module verifier TCB, 0-legacy ONNX seal, CLI emit gate, no syntax/macro/elab/`bv_decide`), verifies `spec-pins.sha256` and `Vane/Spec/EVIDENCE.md`, runs the production-reachability dead-code check, and confirms `Vane.Proofs` has at least `requiredClosureHashes.length` user-declared theorems; `leanchecker Vane Vane.Proofs Main` replays every declaration through the independent Lean kernel.
- `tcb-check`: runs `vane-audit --selftest`, `vane-audit --tcb-and-pins` (keeping the `.olean` import closure of `Vane.Verify` inside the 6-module verifier TCB `Vane.Verify`, `Vane.Binary`, `Vane.TaskStream`, `Vane.Hwx`, `Vane.Register` and `Vane.Reach`, enforcing the import-all gate, `Vane.Proofs` isolation, 0-legacy ONNX seal, CLI emit gate, `Vane/Spec/EVIDENCE.md` against `Vane/Spec/Machine.lean`, and every file under `Vane/Spec/`, `Vane/Lut.lean`, `Vane/IR/{Graph,Semantics,Validate}.lean`, and `Vane/Frontend/Onnx.lean` against `spec-pins.sha256`), and cross-checks `sha256sum -c spec-pins.sha256`.
- `lake-shake`: verifies every `.lean` file in the repository is covered by the compiled `.olean` closure, runs `lake shake --force` across all three root groups (`Vane Vane.Proofs Main`, `Test.Main`, `Test.Audit`) with zero unused or overly wide imports, rejects any `shake: keep` annotation in `*.lean` files, and restricts `import all` strictly to private imports inside `Vane/Proofs/` (since `lake shake` preserves `import all` lines).
- `go-lint`: `gofmt`, `go vet`, and no `require` in `go.mod` / no `go.sum`.
- `go-tests`: `go test -race -v ./...` against the built `vane`.

Lean warnings are errors (`moreLeanArgs` in `lakefile.toml`).

Without Nix (Lean 4 + Go 1.22+):

```sh
lake build && lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --selftest
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --tcb-and-pins
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit
sha256sum -c spec-pins.sha256
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs Main
lake shake Vane Vane.Proofs Main && lake shake Test.Main && lake shake Test.Audit
gofmt -l . && go vet ./... && go test -race -v ./...
```

Every commit in a pull request needs a `Signed-off-by: Name <email>` trailer (`git commit -s`); the `dco` CI job checks it.

## Repo specifics

- **Prove universal (`∀`) properties, test concrete cases:** Reserve `Vane/Proofs/` for universally quantified theorems; test concrete regression witnesses (hangs, tamper cases, edge inputs) in `vane-test` instead of writing Lean kernel proofs of ground evaluations.
- **No backwards compatibility for internal formats:** Vane has no stable ABI yet — when a unified abstraction lands (`VerifiedUnifiedChain`, `compileOnnxBytes`, `chain.json` v2), **delete** superseded formats/paths/flags instead of carrying shims.
- **Enforce Lean invariants in Lean, never by regex-parsing `.lean` files:** Module, import, sealing, and TCB checks belong in Lean's type system (`private mk`, closed inductives) and compiled `.olean` inspection (`Test/Audit.lean` via `Lean.EnvironmentHeader` + `Expr` traversal).
- **Seal production, not execution:** `vane` must never *produce* unverified code; `cmd/vane-runner` stays a thin, simple executor (no runner-side security theater).
- `Vane/Verify.lean` is the independent static safety verifier (TCB); keep it independent from lowering/codegen/quantization/frontend modules (`Vane/Conv.lean`, `Vane/Graph.lean`, `Vane/Program.lean`, `Vane/Quant.lean`, `Vane/Frontend/`).
- All ONNX and SafeTensors compilation and lowering (`vane compile-onnx`, `vane inspect-safetensors`) lives in Lean 4 (`Vane/Frontend/`); `cmd/vane-runner` is strictly the device runner and numerical reference/vector harness.
- `Vane/Proofs.lean` must remain kernel-clean with zero `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` shortcuts.
- Every new verifier rejection rule must ship with both a positive test and a dedicated negative tamper test in the `Test/` suite modules (dispatched by `Test/Main.lean`).
- Changes touching HWX emission, register lowering, tiling/legality, `Vane/Verify.lean`, or `cmd/vane-runner` require on-device Linux `accel/ane` verification (with clean `dmesg`) at the PR head SHA.
