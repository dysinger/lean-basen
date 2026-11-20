# Copyright 2026 Department of Code LLC.
# SPDX-License-Identifier: AGPL-3.0-or-later

{
  description = "basen — verified base-2/4/8/10/16/32/64 encodings in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    # The `codec` dependency, injected as a flake input (its source dir) so the
    # sandboxed `lake build` never `git clone`s it (the `require codec from
    # "<path>"` rewrite in default.nix resolves the dependency locally).
    codec.url = "github:dysinger/lean-codec";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
      treefmt-nix,
      codec,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };

        # The `codec` dependency's source dir (Lake builds it from source via
        # the `require codec from "<path>"` rewrite — no pre-built `.olean`
        # needed, no git clone).
        codecSrc = codec.outPath;

        # Lean package: the `default.nix` native derivation + proof check.
        _pkg = import ./default.nix {
          inherit (pkgs) lean4;
          inherit (pkgs) lib;
          inherit (pkgs) stdenv;
          inherit codecSrc;
        };

        treefmtModule = treefmt-nix.lib.evalModule pkgs ./treefmt.nix;
      in
      {
        # The default target builds the native library (`lake build` → `.olean`).
        packages.default = _pkg.native;
        packages.native = _pkg.native;

        # The byte-exact vector bench lane (`lake build bench` + run).  A
        # *package*, not a `checks` entry: it value-checks known vectors, which
        # is evidence, not a proof, so it must not fail the proof gate.  Its
        # `installPhase` runs the executable, so `nix build .#bench` verifies
        # the vectors as a build failure rather than merely producing a binary.
        packages.bench = _pkg.bench;

        # Lean proof validation: the same `lake build`, no `sorry` (the gate).
        checks.lean = _pkg.check;
        # Formatting check (treefmt).
        checks.formatting = treefmtModule.config.build.check self;

        # **The runtime bench gate** (`basen-varint-performance` §2, mirroring
        # `lean-codec`'s `checks.bench`).
        #
        # `packages.bench` only *builds* the lane; its compile-time `example`s fire while
        # Lake elaborates the module, and its `installPhase` runs the binary as a smoke
        # test. But the varint lane's checks are **runtime**: the C reference's value
        # check, both `burstLane` non-invariance assertions, and the hoist mutation probe
        # all run only when the binary executes, and each `throw`s on failure. Nothing in
        # the repo previously reached those, so a broken C reference or an invariant burst
        # row could not fail CI.
        #
        # So this check builds **and runs** the lane, fails on a non-zero exit, and pins
        # each printed line whose *absence* would be indistinguishable from a check that
        # was deleted — the defect class `AGENTS.md` records. `set -euo pipefail` is
        # load-bearing and its absence was a defect in the codec twin (a failing `grep -q`
        # is the whole point, and `runCommand`'s builder does not run its body under `set
        # -e`).
        #
        # The inputs are `lean4` and a C compiler: Lean's C backend compiles the exe and
        # links `cRefVarintO` (`BaseN/CRefVarint.c`). It is a `checks` entry rather than
        # merely `packages.bench` because a value check that cannot fail the gate is not a
        # check.
        checks.bench =
          pkgs.runCommand "basen-bench-check"
            {
              nativeBuildInputs = [
                _pkg.lean4
                pkgs.stdenv.cc
                pkgs.git
              ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              # Build in a writable copy: the flake source is a read-only store path, so
              # `lake build` cannot create `.lake/` there. Copying is also what makes the
              # check hermetic — it compiles the tree the flake pins.
              cp -r ${self} work
              chmod -R u+w work
              cd work
              rm -rf .lake
              # **Inject the `codec` dependency, exactly as default.nix does.** A bare
              # `cp -r ${self}` keeps the `require codec from git … @ "master"` line, and the
              # sandbox has no network — the first version of this check failed with
              # `SSL certificate … unable to get local issuer certificate` before it ever
              # compiled a line. The path form makes Lake resolve the flake's pinned
              # `codec` locally, which is also what makes the check hermetic.
              cp -r "${codecSrc}" ./codec-src
              chmod -R u+w ./codec-src
              substituteInPlace lakefile.lean \
                --replace-quiet \
                  'require codec from git "https://github.com/dysinger/lean-codec.git" @ "master"' \
                  'require codec from "./codec-src"'
              lake build bench
              ./.lake/build/bin/bench > bench.out 2>&1 || {
                echo "bench exited non-zero — a value check or an invariance assertion failed:"
                cat bench.out
                exit 1
              }
              cat bench.out
              # Every line here is a check whose silence would look exactly like a check
              # that was deleted. Pinning them makes the deletion a build failure.
              grep -q 'varint C reference value check: 6 of 8 vectors agree' bench.out
              grep -q 'varint C reference (hand-written)' bench.out
              grep -q 'varint varintValue (proved)' bench.out
              grep -q 'hoist probe OK (invariant measure rejected)' bench.out
              grep -q '^done$' bench.out
              # A burst row that printed nothing is a row that did not run.
              test "$(grep -c 'steps/burst' bench.out)" -ge 2
              touch "$out"
              runHook postBuild
            '';

        formatter = treefmtModule.config.build.wrapper;

        devShells.default = pkgs.mkShellNoCC {
          name = "basen";
          packages = [
            _pkg.lean4 # lean, lake, leanc, and the Lean 4 LSP (lean --server)
            pkgs.stdenv.cc # the Nix clang wrapper (provides cc/clang/c++ with libc++)
            pkgs.elan # toolchain manager
            pkgs.git
          ];
          shellHook = ''
            echo "basen dev shell — lean $(lean --version | head -1 | awk '{print $2}')"
            git config core.hooksPath "$PWD/.githooks"
          '';
        };
      }
    );
}
