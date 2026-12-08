{
  description = "vane — Lean 4 compiler and safety verifier for Linux accel/ane";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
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
      ];

      leanSrc = fs.toSource {
        root = ./.;
        fileset = leanFileset;
      };

      goSrc = fs.toSource {
        root = ./.;
        fileset = goFileset;
      };

      # cmd/lean-guard's TestRepoRootChecks runs `forbidden`, `tcb`, `evidence`,
      # `pins` and `legacy-ratchet` against the repository root, so go-tests needs
      # the Lean sources, every file under Vane/Spec/ (pinned whether Lean or not),
      # the spec pin table, and the legacy ONNX op ratchet list alongside Go.
      goTestSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          goFileset
          (fs.fileFilter (f: f.hasExt "lean") ./.)
          ./Vane/Spec
          ./spec-pins.sha256
          ./Vane/Frontend/legacy-onnx-ops.txt
        ];
      };

      # lean-guard tcb inspects Vane/Verify.lean and its allowlisted imports
      # under Vane/; evidence and pins read Vane/Spec/, the pinned IR semantic
      # vocabulary files under Vane/IR/, and the spec pin table; legacy-ratchet
      # checks Vane/Frontend/legacy-onnx-ops.txt against Vane/Frontend/ and
      # Vane/Proofs/VerifiedOp.lean.
      tcbSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./Vane
          ./Main.lean
          ./spec-pins.sha256
        ];
      };
    in
    {
      packages = forAllSystems (system: pkgs:
        let
          vane = pkgs.stdenv.mkDerivation {
            pname = "vane";
            version = "0.1.0";
            src = leanSrc;

            nativeBuildInputs = [ pkgs.lean4 ];
            dontConfigure = true;

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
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
          inherit vane vane-runner vane-runner-arm64;
        });

      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          packages = [
            pkgs.lean4
            pkgs.go
          ];
          shellHook = ''
            if [ -n "''${LD_LIBRARY_PATH:-}" ]; then
              export LD_LIBRARY_PATH="${pkgs.stdenv.cc.cc.lib}/lib:$LD_LIBRARY_PATH"
            fi
          '';
        };
      });

      checks = forAllSystems (system: pkgs:
        let
          vanePkg = self.packages.${system}.vane;

          leanGuard = pkgs.buildGoModule {
            pname = "lean-guard";
            version = "0.1.0";
            src = goSrc;
            vendorHash = null;
            subPackages = [ "cmd/lean-guard" ];
            env.CGO_ENABLED = "0";
            doCheck = false;
          };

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
            ${vanePkg}/bin/vane-test
            touch $out
          '';

          # Kernel-level audit of the compiled proofs, then a source scan for
          # proof and trust shortcuts, then full kernel replay with leanchecker.
          proof-audit = pkgs.runCommand "vane-proof-audit" { } ''
            export LEAN_SYSROOT=${pkgs.lean4}
            export LEAN_PATH=${vanePkg}/lib/lean:${pkgs.lean4}/lib/lean
            ${vanePkg}/bin/vane-audit
            ${leanGuard}/bin/lean-guard selftest
            ${leanGuard}/bin/lean-guard forbidden ${leanSrc}
            ${pkgs.lean4}/bin/leanchecker Vane Vane.Proofs
            touch $out
          '';

          # The verifier's import closure must stay inside the TCB allowlist, recorded
          # device evidence must match the current core machine model, every file
          # under Vane/Spec/ (the evidence ledger included) must match its pinned SHA-256,
          # and the legacy ONNX operator dispatch set must stay within the ratchet list.
          tcb-check = pkgs.runCommand "vane-tcb-check" { } ''
            ${leanGuard}/bin/lean-guard tcb ${tcbSrc}
            ${leanGuard}/bin/lean-guard evidence ${tcbSrc}
            ${leanGuard}/bin/lean-guard pins ${tcbSrc}
            ${leanGuard}/bin/lean-guard legacy-ratchet ${tcbSrc}
            ${leanGuard}/bin/lean-guard cli-gate ${tcbSrc}
            touch $out
          '';

          # Keep Lean imports minimal across all three root groups (reusing the
          # prebuilt .olean closure from vanePkg without rebuilding) and ensure
          # every .lean file in the repo is covered by the compiled .olean set.
          lake-shake = pkgs.runCommand "vane-lake-shake" {
            nativeBuildInputs = [ pkgs.lean4 ];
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

          go-tests = goCheck "vane-go-tests" goTestSrc ''
            CGO_ENABLED=1 VANE_BIN=${vanePkg}/bin/vane go test -race -v ./...
          '';
        });
    };
}
