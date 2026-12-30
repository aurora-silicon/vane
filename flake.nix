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

      lakeConfigFileset = fs.unions [
        ./lakefile.toml
        (fs.maybeMissing ./lake-manifest.json)
        (fs.maybeMissing ./lean-toolchain)
      ];

      leanFileset = fs.unions [
        (fs.fileFilter (f: f.hasExt "lean") ./.)
        lakeConfigFileset
      ];

      # Layer 1: compiler, verifier, specs, and CLI (`Vane/**` minus `Vane/Proofs*`, plus `Main.lean`).
      vaneCliFileset = fs.unions [
        (fs.difference
          (fs.fileFilter (f: f.hasExt "lean") ./Vane)
          (fs.unions [ ./Vane/Proofs ./Vane/Proofs.lean ]))
        ./Main.lean
        lakeConfigFileset
      ];

      # Layer 2: Layer 1 + all non-ELF proofs (`Vane/Proofs/**` minus `Vane/Proofs/Elf`).
      vaneProofsBaseFileset = fs.unions [
        vaneCliFileset
        (fs.difference
          (fs.fileFilter (f: f.hasExt "lean") ./Vane/Proofs)
          ./Vane/Proofs/Elf)
      ];

      # Layer 3a (parallel with 3b): Layer 2 + `Test/**` minus `Test/Audit.lean`.
      # `Test/Verified/Hwx.lean` imports `Vane.Proofs.VerifiedHwx`, so seeding from
      # Layer 2 gives `vane-test` its full closure with zero dependency on `Vane/Proofs/Elf`.
      vaneTestFileset = fs.unions [
        vaneProofsBaseFileset
        (fs.difference
          (fs.fileFilter (f: f.hasExt "lean") ./Test)
          ./Test/Audit.lean)
      ];

      # Layer 3b (parallel with 3a): all `Vane/**`, umbrella roots, `Main.lean`, and `Test/Audit.lean`.
      vaneProofsElfFileset = fs.unions [
        (fs.fileFilter (f: f.hasExt "lean") ./Vane)
        ./Vane.lean
        ./Main.lean
        ./Test/Audit.lean
        lakeConfigFileset
      ];

      goFileset = fs.unions [
        ./go.mod
        (fs.maybeMissing ./go.sum)
        (fs.fileFilter (f: f.hasExt "go") ./.)
        ./pkg
      ];

      leanSrc = fs.toSource {
        root = ./.;
        fileset = leanFileset;
      };

      vaneCliSrc = fs.toSource {
        root = ./.;
        fileset = vaneCliFileset;
      };

      vaneProofsBaseSrc = fs.toSource {
        root = ./.;
        fileset = vaneProofsBaseFileset;
      };

      vaneTestSrc = fs.toSource {
        root = ./.;
        fileset = vaneTestFileset;
      };

      vaneProofsElfSrc = fs.toSource {
        root = ./.;
        fileset = vaneProofsElfFileset;
      };

      goSrc = fs.toSource {
        root = ./.;
        fileset = goFileset;
      };

      # Narrow source trees for `lean-tests` and `ort-diff` so edits to proofs
      # never invalidate their Nix derivations.
      leanTestSrc = fs.toSource {
        root = ./.;
        fileset = ./tests/models;
      };

      ortDiffSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./tests/models
          ./tests/ort_diff_test.py
        ];
      };

      # Repo files inspected by vane-audit (--root) and sha256sum -c:
      # specs, 6-module TCB, pinned CLI/serializer/parser, governance files,
      # pinned real ONNX models, and spec-pins.sha256.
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

      # Use up to 4 Nix build cores inside sandboxed Lean builds (matching 4-vCPU /
      # 16 GiB CI runners while keeping peak RSS bounded), overridable via an
      # explicit LEAN_NUM_THREADS in the build environment.
      setLeanThreads = ''
        if [ -z "''${LEAN_NUM_THREADS:-}" ]; then
          cores="''${NIX_BUILD_CORES:-0}"
          if [ "$cores" -eq 0 ] 2>/dev/null; then cores="$(nproc)"; fi
          if [ "$cores" -gt 4 ]; then cores=4; fi
          if [ "$cores" -lt 1 ]; then cores=1; fi
          export LEAN_NUM_THREADS="$cores"
        fi
      '';

      perSystem = forAllSystems (system: pkgs:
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

          # Layer 1: compiler, specs, verifier, and `vane` CLI binary.
          # Separate `lakeBuild` output keeps downstream cache seeding out of `out`.
          vaneCli = pkgs.stdenv.mkDerivation {
            pname = "vane-cli";
            version = "0.1.0";
            src = vaneCliSrc;
            outputs = [ "out" "lakeBuild" ];

            nativeBuildInputs = [ lean4WithArm64 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              ${setLeanThreads}
              mapfile -t vane_mods < <(find Vane -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)
              if [ "''${#vane_mods[@]}" -eq 0 ]; then
                echo "ERROR: no non-Proofs Vane/*.lean modules found" >&2
                exit 1
              fi
              lake build vane "''${vane_mods[@]}"
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 .lake/build/bin/vane "$out/bin/vane"
              rm -rf .lake/build/bin
              find .lake/build -name '*.setup.json' -delete
              mkdir -p "$lakeBuild"
              cp -r --reflink=auto .lake/build "$lakeBuild/lake-build"
              runHook postInstall
            '';
          };

          # Layer 2: all non-ELF proof modules (`Vane/Proofs/**` minus `Vane/Proofs/Elf`),
          # seeded from Layer 1's `.lake/build` so zero Layer 1 modules rebuild.
          vaneProofsBase = pkgs.stdenv.mkDerivation {
            pname = "vane-proofs-base";
            version = "0.1.0";
            src = vaneProofsBaseSrc;

            nativeBuildInputs = [ lean4WithArm64 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              ${setLeanThreads}
              mkdir -p .lake
              cp -r --reflink=auto ${vaneCli.lakeBuild}/lake-build .lake/build
              chmod -R u+w .lake/build
              mapfile -t proof_mods < <(find Vane/Proofs -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)
              if [ "''${#proof_mods[@]}" -eq 0 ]; then
                echo "ERROR: no non-ELF Vane/Proofs/*.lean modules found" >&2
                exit 1
              fi
              lake build "''${proof_mods[@]}"
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              find .lake/build -name '*.setup.json' -delete
              mkdir -p "$out"
              cp -r --reflink=auto .lake/build "$out/lake-build"
              runHook postInstall
            '';
          };

          # Layer 3a (parallel with 3b): `vane-test` binary and non-Audit `Test/**` .oleans,
          # seeded from Layer 2 so ELF proof edits never invalidate `vane-test` or `lean-tests`.
          vaneTestBin = pkgs.stdenv.mkDerivation {
            pname = "vane-test-bin";
            version = "0.1.0";
            src = vaneTestSrc;

            nativeBuildInputs = [ lean4WithArm64 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              ${setLeanThreads}
              mkdir -p .lake
              cp -r --reflink=auto ${vaneProofsBase}/lake-build .lake/build
              chmod -R u+w .lake/build
              lake build vane-test
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 .lake/build/bin/vane-test "$out/bin/vane-test"
              mkdir -p "$out/lib/lean"
              cp -r --reflink=auto .lake/build/lib/lean/Test "$out/lib/lean/Test"
              runHook postInstall
            '';
          };

          # Layer 3b (parallel with 3a): ELF proofs, umbrella roots (`Vane`, `Vane.Proofs`),
          # and `vane-audit` binary, seeded from Layer 2 so only ELF/umbrella/audit modules build.
          vaneProofsElf = pkgs.stdenv.mkDerivation {
            pname = "vane-proofs-elf";
            version = "0.1.0";
            src = vaneProofsElfSrc;

            nativeBuildInputs = [ lean4WithArm64 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              ${setLeanThreads}
              mkdir -p .lake
              cp -r --reflink=auto ${vaneProofsBase}/lake-build .lake/build
              chmod -R u+w .lake/build
              lake build Vane vane-audit
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 .lake/build/bin/vane-audit "$out/bin/vane-audit"
              mkdir -p "$out/lib"
              cp -r --reflink=auto .lake/build/lib/lean "$out/lib/lean"
              runHook postInstall
            '';
          };

          # Merged `vane` package exposing `bin/{vane,vane-test,vane-audit}` and the
          # complete `lib/lean` .olean tree via file-level symlinks (real directories)
          # so downstream tools (`find`, `lake shake`, `vane-audit`, `leanchecker`)
          # work identically without duplicating .oleans in /nix/store.
          vane = pkgs.runCommand "vane-0.1.0" {
            meta = with pkgs.lib; {
              description = "Lean 4 compiler and safety verifier for Linux accel/ane";
              mainProgram = "vane";
              license = licenses.mit;
              platforms = systems;
            };
          } ''
            mkdir -p "$out/bin" "$out/lib/lean"
            ln -s ${vaneCli}/bin/vane "$out/bin/vane"
            ln -s ${vaneTestBin}/bin/vane-test "$out/bin/vane-test"
            ln -s ${vaneProofsElf}/bin/vane-audit "$out/bin/vane-audit"
            cp -rs ${vaneProofsElf}/lib/lean/. "$out/lib/lean/"
            find "$out/lib/lean" -type d -exec chmod u+w {} +
            mkdir -p "$out/lib/lean/Test"
            cp -rs ${vaneTestBin}/lib/lean/Test/. "$out/lib/lean/Test/"
          '';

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
          packages = {
            default = vane;
            arm64-semantics = arm64-semantics-pkg;
            prooflib-solvers = prooflib-solvers-pkg;
            lean4-with-arm64 = lean4WithArm64;
            inherit vane;
          };

          devShells = {
            default = pkgs.mkShell {
              packages = [
                lean4WithArm64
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
          };

          checks = {
            lean-tests = pkgs.runCommand "vane-lean-tests" { } ''
              cd ${leanTestSrc}
              ${vaneTestBin}/bin/vane-test
              touch $out
            '';

            # Kernel-level audit of the compiled .olean closure (axioms, pinned
            # closure hashes, boundary/TCB/ONNX-seal/CLI-emit guards, repo pins,
            # and dead-code check), built-in self-tests, and full kernel replay
            # with leanchecker across Vane, Vane.Proofs, Main, and Arm64.
            # Replay is split across prefix-deduplicated leanchecker processes
            # (umbrella prefixes sequentially, single-module leaves at -P 4) so
            # each process exits and releases mmap'd .olean regions instead of
            # accumulating >16 GiB RSS in one long-lived process.
            proof-audit = pkgs.runCommand "vane-proof-audit" { } ''
              export LEAN_SYSROOT=${pkgs.lean4}
              export LEAN_PATH=${vaneProofsElf}/lib/lean:${arm64-semantics-pkg}/lib/lean:${prooflib-solvers-pkg}/lib/lean:${pkgs.lean4}/lib/lean
              ${vaneProofsElf}/bin/vane-audit --selftest
              ${vaneProofsElf}/bin/vane-audit --root ${tcbSrc}
              # Fail closed if umbrella roots ever gain declarations or cannot be read.
              rc=0
              grep -nEv '^(module[[:space:]]*(--.*)?|public import [A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*[[:space:]]*(--.*)?|[[:space:]]*(--.*)?)$' \
                ${tcbSrc}/Vane.lean ${tcbSrc}/Vane/Proofs.lean || rc=$?
              if [ "$rc" -ne 1 ]; then
                echo "ERROR: Vane.lean / Vane/Proofs.lean must remain pure public-import umbrellas (grep rc=$rc)" >&2
                exit 1
              fi
              all_mods="$(find ${vaneProofsElf}/lib/lean -name '*.olean' \
                | sed "s|^${vaneProofsElf}/lib/lean/||; s|\.olean$||; s|/|.|g" \
                | grep -E '^(Vane(\.|$)|Main$)' \
                | grep -Ev '^(Vane|Vane\.Proofs)$' \
                | sort)"
              if [ -z "$all_mods" ]; then
                echo "ERROR: no compiled Vane/Main .olean modules found under ${vaneProofsElf}/lib/lean" >&2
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
              # umbrellas vs parallel (-P 4) for single-module leaves.
              seq_roots="$(printf '%s\n' "$roots" | awk -v all="$all_mods" '
                BEGIN {
                  n = split(all, a, "\n"); for (i = 1; i <= n; i++) m[a[i]] = 1
                }
                {
                  pref = $0 "."
                  has_child = 0
                  for (k in m) {
                    if (index(k, pref) == 1) { has_child = 1; break }
                  }
                  if (has_child) print $0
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
                printf '%s\n' "$par_leaves" | xargs -n 1 -P 4 ${pkgs.lean4}/bin/leanchecker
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
              export LEAN_PATH=${vaneProofsElf}/lib/lean:${arm64-semantics-pkg}/lib/lean:${prooflib-solvers-pkg}/lib/lean:${pkgs.lean4}/lib/lean
              ${vaneProofsElf}/bin/vane-audit --selftest
              ${vaneProofsElf}/bin/vane-audit --tcb-and-pins --root ${tcbSrc}
              (cd ${tcbSrc} && sha256sum -c spec-pins.sha256)
              touch $out
            '';

            # Keep Lean imports minimal across all three root groups (reusing the
            # prebuilt .olean closure from vane without rebuilding) and ensure
            # every .lean file in the repo is covered by the compiled .olean set.
            lake-shake = pkgs.runCommand "vane-lake-shake" {
              nativeBuildInputs = [ lean4WithArm64 ];
            } ''
              cp -r ${leanSrc} work
              chmod -R u+w work
              mkdir -p work/.lake/build/lib
              ln -s ${vane}/lib/lean work/.lake/build/lib/lean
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
              # Nix store symlink, and safe ONLY because vane and lake-shake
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
              CGO_ENABLED=1 VANE_BIN=${vaneCli}/bin/vane go test -race -v ./...
            '';

            ort-diff = pkgs.runCommand "vane-ort-diff" {
              nativeBuildInputs = [
                (pkgs.python3.withPackages (ps: [ ps.onnxruntime ps.numpy ]))
              ];
            } ''
              python3 ${ortDiffSrc}/tests/ort_diff_test.py --vane ${vaneCli}/bin/vane --repo-root ${ortDiffSrc}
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
              export VANE_BIN=${vaneCli}/bin/vane
              python3 -m unittest -v tests/test_export_llm_decoder.py
              touch $out
            '';
          };
        });
    in
    {
      packages = forAllSystems (system: _: perSystem.${system}.packages);
      devShells = forAllSystems (system: _: perSystem.${system}.devShells);
      checks = forAllSystems (system: _: perSystem.${system}.checks);
    };
}
