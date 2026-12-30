{
  description = "vane — Lean 4 compiler and safety verifier for Linux accel/ane";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    arm64-semantics = {
      url = "github:google-deepmind/code-verification/d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, arm64-semantics }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f system nixpkgs.legacyPackages.${system});

      fs = nixpkgs.lib.fileset;

      leanFileset = fs.unions [
        (fs.fileFilter (f: f.hasExt "lean") ./.)
        ./lakefile.toml
        (fs.maybeMissing ./lake-manifest.json)
        (fs.maybeMissing ./lean-toolchain)
      ];

      goFileset = fs.unions [
        ./go.mod
        (fs.maybeMissing ./go.sum)
        (fs.fileFilter (f: f.hasExt "go") ./.)
        ./cmd
        ./internal
        ./tests/models
      ];

      leanSrc = fs.toSource {
        root = ./.;
        fileset = leanFileset;
      };

      goSrc = fs.toSource {
        root = ./.;
        fileset = goFileset;
      };

      # Repo files inspected by vane-audit (--root) and sha256sum -c:
      # specs, 6-module TCB, pinned CLI/serializer/parser, governance files,
      # Go runner sources, pinned real ONNX models, and spec-pins.sha256.
      tcbSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./Vane
          ./Vane.lean
          ./Main.lean
          ./Test/Audit.lean
          ./lakefile.toml
          ./flake.nix
          ./flake.lock
          ./cmd/vane-runner
          ./internal/ane
          ./internal/fp16
          ./internal/ref
          ./tests/models
          ./tests/ort_diff_test.py
          ./spec-pins.sha256
        ];
      };

      exportSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./scripts/_export_common.py
          ./scripts/export_llm_decoder.py
          ./tests/test_export_llm_decoder.py
        ];
      };
    in
    {
      packages = forAllSystems (system: pkgs:
        let
          arm64-semantics-pkg = pkgs.stdenv.mkDerivation {
            pname = "arm64-semantics";
            version = "0.90.1";
            src = "${arm64-semantics}/arm64-semantics";

            nativeBuildInputs = [ pkgs.lean4 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              export LEAN_NUM_THREADS=2
              # Upstream lakefiles pin `-j4`; cap to 2 jobs to match
              # LEAN_NUM_THREADS=2 on shared hosts (see scripts/lean-mem-policy).
              sed -i 's/"-j4"/"-j2"/g' AsmCore/lakefile.toml Arm64/lakefile.toml
              TERM=dumb lake -d AsmCore build AsmCore AsmCore:static
              TERM=dumb lake -d Arm64 build Arm64 Arm64:static
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              mkdir -p "$out/lib/lean" "$out/lib/c"
              cp -rn AsmCore/.lake/build/lib/lean/* "$out/lib/lean/"
              cp -rn Arm64/.lake/build/lib/lean/* "$out/lib/lean/"
              find AsmCore/.lake/build/lib Arm64/.lake/build/lib -maxdepth 1 -type f -name '*.a' -exec cp -n {} "$out/lib/c/" \;
              runHook postInstall
            '';

            meta = with pkgs.lib; {
              description = "Trusted AArch64 ISA and Linux 7.3 process semantics (AsmCore + Arm64)";
              license = licenses.asl20;
              platforms = systems;
            };
          };

          # Untrusted ProofLib solver + Iris-free IPM/Sep/StructPack cores from
          # `ProofLib/Core/lakefile.toml`, built as a separate derivation so
          # `arm64-semantics-pkg` stays cached and minimal. `ProofLib/Core`
          # depends ONLY on `asm-core` (zero Mathlib, zero external binaries);
          # only the two `*Core` libs and the exact Iris-free/LinuxWorld-free
          # IPM/Sep/StructPack/MachineSemanticsCore modules are built, never
          # `Iris` or full `ProofLibCore`. Exposed ONLY to untrusted
          # `Vane/Proofs/` (see `checkProofLibImportsPure` in `Test/Audit.lean`).
          prooflib-solvers-pkg = pkgs.stdenv.mkDerivation {
            pname = "prooflib-solvers";
            version = "0.90.1";
            src = "${arm64-semantics}/arm64-semantics";

            nativeBuildInputs = [ pkgs.lean4 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              export LEAN_NUM_THREADS=2
              # Upstream lakefiles pin `-j4`; cap to 2 jobs to match
              # LEAN_NUM_THREADS=2 on shared hosts (see scripts/lean-mem-policy).
              sed -i 's/"-j4"/"-j2"/g' ProofLib/Core/lakefile.toml AsmCore/lakefile.toml
              TERM=dumb lake -d ProofLib/Core build \
                ProofLibSolversCore ProofLibBVCore \
                ProofLib.IPM.CorePkg \
                ProofLib.Sep.ArrayCore ProofLib.Sep.ArrayCore:dynlib \
                ProofLib.Sep.StackFrameCore ProofLib.Sep.StackFrameCore:dynlib \
                ProofLib.ABI.StructPack ProofLib.ABI.StructPack:dynlib \
                ProofLib.Core.MachineSemanticsCore
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              mkdir -p "$out/lib/lean"
              # Install ONLY the ProofLib solver/IPM/Sep cores. NEVER scoop up
              # the rebuilt `asm-core` path dependency (`AsmCore/` /
              # `*asm_x2dcore*.so`): the trusted `arm64-semantics-pkg` already
              # provides `AsmCore`, and a second copy here would overwrite
              # its symlinks in `lean4WithArm64`.
              cp -rn ProofLib/Core/.lake/build/lib/lean/ProofLib "$out/lib/lean/"
              find ProofLib/Core/.lake/build/lib/lean -maxdepth 1 -name '*prooflib_x2dcore*.so' -exec cp -n {} "$out/lib/lean/" \;
              runHook postInstall
            '';

            meta = with pkgs.lib; {
              description = "Untrusted ProofLib solver + Iris-free IPM/Sep/StructPack cores for Vane/Proofs only";
              license = licenses.asl20;
              platforms = systems;
            };
          };

          # Lean 4 toolchain overlay exposing prebuilt trusted AsmCore + Arm64
          # .oleans and static archives without rebuilding arm64-semantics per edit.
          lean4WithArm64 = pkgs.runCommand "lean4-with-arm64-semantics" {
            nativeBuildInputs = [ pkgs.makeWrapper ];
          } ''
            mkdir -p "$out/bin" "$out/lib/lean"
            ln -s ${pkgs.lean4}/include "$out/include"
            ln -s ${pkgs.lean4}/share "$out/share"
            for f in ${pkgs.lean4}/lib/*; do
              base="$(basename "$f")"
              if [ "$base" != "lean" ]; then
                ln -s "$f" "$out/lib/$base"
              fi
            done
            for f in ${pkgs.lean4}/lib/lean/*; do
              ln -s "$f" "$out/lib/lean/$(basename "$f")"
            done
            for f in ${arm64-semantics-pkg}/lib/lean/*; do
              ln -snf "$f" "$out/lib/lean/$(basename "$f")"
            done
            for f in ${prooflib-solvers-pkg}/lib/lean/*; do
              ln -snf "$f" "$out/lib/lean/$(basename "$f")"
            done
            for f in ${arm64-semantics-pkg}/lib/c/*.a; do
              ln -snf "$f" "$out/lib/lean/$(basename "$f")"
            done
            for f in ${pkgs.lean4}/bin/*; do
              base="$(basename "$f")"
              case "$base" in
                lean)
                  makeWrapper "$f" "$out/bin/lean" \
                    --suffix LEAN_PATH : "${arm64-semantics-pkg}/lib/lean:${prooflib-solvers-pkg}/lib/lean"
                  ;;
                lake)
                  makeWrapper "$f" "$out/bin/lake" \
                    --set LAKE_OVERRIDE_LEAN 1 \
                    --set LEAN_SYSROOT "$out" \
                    --set LEAN "$out/bin/lean" \
                    --set LEANC "$out/bin/leanc" \
                    --suffix LEAN_PATH : "${arm64-semantics-pkg}/lib/lean:${prooflib-solvers-pkg}/lib/lean"
                  ;;
                leanc)
                  makeWrapper "$f" "$out/bin/leanc" \
                    --set LEAN_SYSROOT "$out"
                  ;;
                leanchecker)
                  makeWrapper "$f" "$out/bin/leanchecker" \
                    --suffix LEAN_PATH : "${arm64-semantics-pkg}/lib/lean:${prooflib-solvers-pkg}/lib/lean"
                  ;;
                *)
                  ln -s "$f" "$out/bin/$base"
                  ;;
              esac
            done
          '';

          vane = pkgs.stdenv.mkDerivation {
            pname = "vane";
            version = "0.1.0";
            src = leanSrc;

            nativeBuildInputs = [ lean4WithArm64 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              # Fixed safe default for the Nix sandbox (no host-adaptive
              # input is available here, unlike `scripts/lean-mem-policy`
              # `--jobs` in a dev shell): cap Lake at 2 jobs, overridable
              # only by an explicit LEAN_NUM_THREADS in the build env.
              export LEAN_NUM_THREADS="''${LEAN_NUM_THREADS:-2}"
              lake build
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 .lake/build/bin/vane "$out/bin/vane"
              install -Dm755 .lake/build/bin/vane-test "$out/bin/vane-test"
              install -Dm755 .lake/build/bin/vane-audit "$out/bin/vane-audit"
              # Compiled .oleans, so vane-audit can inspect them without rebuilding.
              mkdir -p "$out/lib"
              cp -r .lake/build/lib/lean "$out/lib/lean"
              runHook postInstall
            '';

            meta = with pkgs.lib; {
              description = "Lean 4 compiler and safety verifier for Linux accel/ane";
              mainProgram = "vane";
              license = licenses.mit;
              platforms = systems;
            };
          };

          vane-runner = pkgs.buildGoModule {
            pname = "vane-runner";
            version = "0.1.0";
            src = goSrc;
            vendorHash = null;
            subPackages = [ "cmd/vane-runner" ];
            env.CGO_ENABLED = "0";
            doCheck = false;

            meta = with pkgs.lib; {
              description = "Zero-dependency Go device runner and reference harness for Linux accel/ane";
              mainProgram = "vane-runner";
              license = licenses.mit;
              platforms = systems;
            };
          };

          vane-runner-arm64 = pkgs.stdenv.mkDerivation {
            pname = "vane-runner-arm64";
            version = "0.1.0";
            src = goSrc;

            nativeBuildInputs = [ pkgs.go ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              export GOCACHE="$TMPDIR/go-cache"
              CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -o vane-runner ./cmd/vane-runner
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 vane-runner "$out/bin/vane-runner"
              runHook postInstall
            '';

            meta = with pkgs.lib; {
              description = "Static Linux arm64 device runner for Linux accel/ane";
              mainProgram = "vane-runner";
              license = licenses.mit;
              platforms = systems;
            };
          };
        in
        {
          default = vane;
          arm64-semantics = arm64-semantics-pkg;
          prooflib-solvers = prooflib-solvers-pkg;
          lean4-with-arm64 = lean4WithArm64;
          inherit vane vane-runner vane-runner-arm64;
        });

      devShells = forAllSystems (system: pkgs:
        let
          lean4Pkg = self.packages.${system}.lean4-with-arm64;
        in {
        default = pkgs.mkShell {
          packages = [
            lean4Pkg
            pkgs.go
          ];
          shellHook = ''
            if [ -n "''${LD_LIBRARY_PATH:-}" ]; then
              export LD_LIBRARY_PATH="${pkgs.stdenv.cc.cc.lib}/lib:$LD_LIBRARY_PATH"
            fi
            # Safe default on shared hosts: cap Lake parallelism at 2, but
            # only when LEAN_NUM_THREADS is unset. Setting
            # LEAN_SLOT_SET_NUM_THREADS to the same value marks this as a
            # slot default, so `scripts/lean-mem-policy --jobs` still
            # computes host-adaptive concurrency instead of honoring the
            # cap as a caller override. Per-process `lean -M` remains the
            # upstream lakefile default (12288 MiB); see
            # scripts/lean-mem-policy for the adaptive policy.
            if [ -z "''${LEAN_NUM_THREADS:-}" ]; then
              export LEAN_NUM_THREADS=2
              export LEAN_SLOT_SET_NUM_THREADS=2
            fi
          '';
        };
      });

      checks = forAllSystems (system: pkgs:
        let
          vanePkg = self.packages.${system}.vane;
          arm64Pkg = self.packages.${system}.arm64-semantics;
          prooflibPkg = self.packages.${system}.prooflib-solvers;
          lean4Pkg = self.packages.${system}.lean4-with-arm64;

          goCheck = name: src: script: pkgs.runCommandCC name {
            nativeBuildInputs = [ pkgs.go ];
          } ''
            cp -r ${src} work
            chmod -R u+w work
            cd work
            export HOME="$TMPDIR"
            export GOCACHE="$TMPDIR/go-cache"
            export GOPATH="$TMPDIR/go"
            export GOPROXY=off
            export GOTOOLCHAIN=local
            ${script}
            touch $out
          '';
        in
        {
          lean-tests = pkgs.runCommand "vane-lean-tests" { } ''
            cd ${tcbSrc}
            ${vanePkg}/bin/vane-test
            touch $out
          '';

          # Kernel-level audit of the compiled .olean closure (axioms, pinned
          # closure hashes, boundary/TCB/ONNX-seal/CLI-emit guards, repo pins,
          # and dead-code check), built-in self-tests, and full kernel replay
          # with leanchecker across Vane, Vane.Proofs, Main, and Arm64.
          # Replay is split across prefix-deduplicated leanchecker processes
          # (umbrella prefixes sequentially, single-module leaves at -P 2) so
          # each process exits and releases mmap'd .olean regions instead of
          # accumulating >16 GiB RSS in one long-lived process.
          proof-audit = pkgs.runCommand "vane-proof-audit" { } ''
            export LEAN_SYSROOT=${pkgs.lean4}
            export LEAN_PATH=${vanePkg}/lib/lean:${arm64Pkg}/lib/lean:${prooflibPkg}/lib/lean:${pkgs.lean4}/lib/lean
            ${vanePkg}/bin/vane-audit --selftest
            ${vanePkg}/bin/vane-audit --root ${tcbSrc}
            # Fail closed if umbrella roots ever gain declarations or cannot be read.
            rc=0
            grep -nEv '^(module[[:space:]]*(--.*)?|public import [A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*[[:space:]]*(--.*)?|[[:space:]]*(--.*)?)$' \
              ${tcbSrc}/Vane.lean ${tcbSrc}/Vane/Proofs.lean || rc=$?
            if [ "$rc" -ne 1 ]; then
              echo "ERROR: Vane.lean / Vane/Proofs.lean must remain pure public-import umbrellas (grep rc=$rc)" >&2
              exit 1
            fi
            all_mods="$(find ${vanePkg}/lib/lean -name '*.olean' \
              | sed "s|^${vanePkg}/lib/lean/||; s|\.olean$||; s|/|.|g" \
              | grep -E '^(Vane(\.|$)|Main$)' \
              | grep -Ev '^(Vane|Vane\.Proofs)$' \
              | sort)"
            if [ -z "$all_mods" ]; then
              echo "ERROR: no compiled Vane/Main .olean modules found under ${vanePkg}/lib/lean" >&2
              exit 1
            fi
            roots="$(printf '%s\n' "$all_mods" | awk '
              {
                keep = 1
                n = split($0, parts, ".")
                pref = parts[1]
                for (i = 1; i < n; i++) {
                  if (pref in seen) { keep = 0; break }
                  pref = pref "." parts[i + 1]
                }
                if (keep) { seen[$0] = 1; print $0 }
              }
            ')"
            # Partition minimal roots into sequential (-P 1) for prefix
            # umbrellas and high-RSS ELF layout/loader modules (~6.2 GiB peak)
            # vs parallel (-P 2) for all remaining single-module leaves.
            seq_roots="$(printf '%s\n' "$roots" | awk -v all="$all_mods" '
              BEGIN {
                n = split(all, a, "\n"); for (i = 1; i <= n; i++) m[a[i]] = 1
                heavy["Vane.Proofs.Elf.SpatialServerLayout"] = 1
                heavy["Vane.Proofs.Elf.SpatialServerLoader"] = 1
                heavy["Vane.Proofs.Elf.ServerLoader"] = 1
              }
              {
                pref = $0 "."
                has_child = 0
                for (k in m) {
                  if (index(k, pref) == 1) { has_child = 1; break }
                }
                if (has_child || ($0 in heavy)) print $0
              }
            ')"
            par_leaves="$(printf '%s\n' "$roots" | awk -v seq="$seq_roots" '
              BEGIN { n = split(seq, a, "\n"); for (i = 1; i <= n; i++) s[a[i]] = 1 }
              !($0 in s) { print $0 }
            ')"
            if [ -n "$seq_roots" ]; then
              printf '%s\n' "$seq_roots" | xargs -n 1 -P 1 ${pkgs.lean4}/bin/leanchecker
            fi
            if [ -n "$par_leaves" ]; then
              printf '%s\n' "$par_leaves" | xargs -n 1 -P 2 ${pkgs.lean4}/bin/leanchecker
            fi
            ${pkgs.lean4}/bin/leanchecker Arm64
            touch $out
          '';

          # Fast compiled-.olean boundary and repo-pin gate: 6-module Vane.Verify
          # TCB, import-all gate, Vane.Proofs isolation, 0-legacy ONNX seal, CLI
          # emit gate, no syntax/macro/elab/bv_decide, EVIDENCE.md, and
          # spec-pins.sha256 (cross-checked with sha256sum -c).
          tcb-check = pkgs.runCommand "vane-tcb-check" { } ''
            export LEAN_SYSROOT=${pkgs.lean4}
            export LEAN_PATH=${vanePkg}/lib/lean:${arm64Pkg}/lib/lean:${prooflibPkg}/lib/lean:${pkgs.lean4}/lib/lean
            ${vanePkg}/bin/vane-audit --selftest
            ${vanePkg}/bin/vane-audit --tcb-and-pins --root ${tcbSrc}
            (cd ${tcbSrc} && sha256sum -c spec-pins.sha256)
            touch $out
          '';

          # Keep Lean imports minimal across all three root groups (reusing the
          # prebuilt .olean closure from vanePkg without rebuilding) and ensure
          # every .lean file in the repo is covered by the compiled .olean set.
          lake-shake = pkgs.runCommand "vane-lake-shake" {
            nativeBuildInputs = [ lean4Pkg ];
          } ''
            cp -r ${leanSrc} work
            chmod -R u+w work
            mkdir -p work/.lake/build/lib
            ln -s ${vanePkg}/lib/lean work/.lake/build/lib/lean
            cd work
            export HOME="$TMPDIR"
            libs="$(awk '
              function flush() { if (sec == "lib") print (val != "" ? val : "<unnamed>"); val = "" }
              /^[[:space:]]*\[/ {
                flush()
                sec = ($0 ~ /^[[:space:]]*\[\[lean_lib\]\]([[:space:]]*(#.*)?)?$/) ? "lib" : ""
                next
              }
              sec == "lib" && /^[[:space:]]*name[[:space:]]*=/ {
                val = $0
                sub(/^[^=]*=[[:space:]]*["\047]/, "", val)
                sub(/["\047][[:space:]]*(#.*)?$/, "", val)
              }
              END { flush() }
            ' lakefile.toml | LC_ALL=C sort | paste -sd' ' -)"
            if [ "$libs" != "Test Vane" ]; then
              echo "lake-shake: unexpected [[lean_lib]] targets in lakefile.toml: '$libs' (expected 'Test Vane')" >&2
              exit 1
            fi
            exe_roots="$(awk '
              function flush() {
                if (sec == "exe") print (root != "" ? root : (name != "" ? name : "<unnamed>"))
                name = ""; root = ""
              }
              /^[[:space:]]*\[/ {
                flush()
                sec = ($0 ~ /^[[:space:]]*\[\[lean_exe\]\]([[:space:]]*(#.*)?)?$/) ? "exe" : ""
                next
              }
              sec == "exe" && /^[[:space:]]*root[[:space:]]*=/ {
                root = $0
                sub(/^[^=]*=[[:space:]]*["\047]/, "", root)
                sub(/["\047][[:space:]]*(#.*)?$/, "", root)
              }
              sec == "exe" && /^[[:space:]]*name[[:space:]]*=/ {
                name = $0
                sub(/^[^=]*=[[:space:]]*["\047]/, "", name)
                sub(/["\047][[:space:]]*(#.*)?$/, "", name)
              }
              END { flush() }
            ' lakefile.toml | LC_ALL=C sort | paste -sd' ' -)"
            if [ "$exe_roots" != "Main Test.Audit Test.Main" ]; then
              echo "lake-shake: unexpected [[lean_exe]] roots in lakefile.toml: '$exe_roots' (expected 'Main Test.Audit Test.Main')" >&2
              exit 1
            fi
            if grep -rnE --exclude-dir=.lake --include='*.lean' 'shake:[[:space:]]*keep' . >&2; then
              echo "lake-shake: forbidden shake bypass annotation (shake: keep)" >&2
              exit 1
            fi
            # lake shake unconditionally preserves `import all` lines; restrict
            # them strictly to private imports inside Vane/Proofs/.
            if grep -rnE --exclude-dir=.lake --include='*.lean' '^[[:space:]]*(public|meta)[[:space:]].*\bimport[[:space:]]+all\b' . >&2; then
              echo "lake-shake: forbidden public/meta import all (import all must be a private import inside Vane/Proofs/)" >&2
              exit 1
            fi
            if grep -rnE --exclude-dir=.lake --include='*.lean' '^[[:space:]]*(private[[:space:]]+)?import[[:space:]]+all\b' . | grep -v '^\./Vane/Proofs/' >&2; then
              echo "lake-shake: forbidden import all outside Vane/Proofs/" >&2
              exit 1
            fi
            missing=0
            while IFS= read -r f; do
              rel="''${f#./}"
              olean=".lake/build/lib/lean/''${rel%.lean}.olean"
              if [ ! -f "$olean" ]; then
                echo "lake-shake: orphaned Lean file not covered by build targets: $rel" >&2
                missing=1
              fi
            done < <(find . -path './.lake' -prune -o -name '*.lean' -print | sort)
            if [ "$missing" -ne 0 ]; then
              exit 1
            fi
            # --force is required because .lake/build/lib/lean is a read-only
            # Nix store symlink, and safe ONLY because vanePkg and lake-shake
            # are built from the identical leanSrc derivation input.
            rc=0
            lake shake --force Vane Vane.Proofs Main || rc=1
            lake shake --force Test.Main || rc=1
            lake shake --force Test.Audit || rc=1
            if [ "$rc" -ne 0 ]; then
              exit "$rc"
            fi
            touch $out
          '';

          go-lint = goCheck "vane-go-lint" goSrc ''
            unformatted="$(gofmt -l .)"
            if [ -n "$unformatted" ]; then
              echo "gofmt: these files need formatting (run gofmt -w .):" >&2
              echo "$unformatted" >&2
              gofmt -d . >&2
              exit 1
            fi
            if grep -Eq '^[[:space:]]*require([[:space:]]|\(|$)' go.mod; then
              echo "go.mod has a require directive; vane's Go code must have zero external dependencies" >&2
              exit 1
            fi
            if [ -e go.sum ]; then
              echo "go.sum exists; vane's Go code must have zero external dependencies" >&2
              exit 1
            fi
            go vet ./...
            echo "[PASS] go-lint: gofmt clean, go vet clean, zero external dependencies"
          '';

          go-tests = goCheck "vane-go-tests" goSrc ''
            CGO_ENABLED=1 VANE_BIN=${vanePkg}/bin/vane go test -race -v ./...
          '';

          ort-diff = pkgs.runCommand "vane-ort-diff" {
            nativeBuildInputs = [
              (pkgs.python3.withPackages (ps: [ ps.onnxruntime ps.numpy ]))
            ];
          } ''
            python3 ${tcbSrc}/tests/ort_diff_test.py --vane ${vanePkg}/bin/vane --repo-root ${tcbSrc}
            touch $out
          '';

          export-tests = pkgs.runCommand "vane-export-tests" {
            nativeBuildInputs = [
              (pkgs.python3.withPackages (ps: [ ps.onnxruntime ps.numpy ]))
            ];
          } ''
            cd ${exportSrc}
            export HOME="$TMPDIR"
            export PYTHONDONTWRITEBYTECODE=1
            export VANE_BIN=${vanePkg}/bin/vane
            python3 -m unittest -v tests/test_export_llm_decoder.py
            touch $out
          '';
        });
    };
}
