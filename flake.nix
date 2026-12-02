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

    # **The Lean 4 toolchain's version is pinned here, as a flake input, and
    # nixpkgs supplies only the *derivation*.** Two measured reasons:
    #
    # 1. `pkgs.lean4` pins us to nixpkgs' *packaging* schedule, not the compiler's.
    #    Measured 2026-12-02: `v4.36.0` was released 2026-11-16, and no nixpkgs branch
    #    (`nixos-unstable`, `nixpkgs-unstable`, `master`) packaged it — while
    #    `nixos-unstable`'s own snapshot had already moved 2026-11-03 → 2026-12-01 and
    #    still shipped `4.35.0`.
    # 2. The lean4 repo's own flake is **not** usable as a dependency: it exposes
    #    `devShells` only (measured: `attrNames outputs` → `[ "devShells" ]`), and it
    #    carries `nixpkgs-old`/`nixpkgs-older` (nixos-19.03, nixos-18.03) inputs so it
    #    can build release tarballs against glibc 2.26/2.27. Those are none of our
    #    business and we would inherit them for nothing.
    #
    # So the input supplies `src` and `flake.nix` below hands it to nixpkgs' own
    # `lean4` derivation via `overrideAttrs` — the same shape `../xeno` uses for
    # `codec2`. **No `rev`, `sha256` or `fetchFromGitHub` appears in this file**: the
    # pin is the ref below, and the immutable rev+hash live in `flake.lock` where
    # `nix flake update lean4` maintains them.
    #
    # To move: change the ref, run `nix flake update lean4`, then the gates.
    lean4.url = "github:leanprover/lean4/v4.36.0";
    # The Lean flake's `nixpkgs` input is only used by its devShells, which we do not
    # consume; following ours keeps a single nixpkgs in the store either way.
    lean4.inputs.nixpkgs.follows = "nixpkgs";
    # **`nixpkgs-old` / `nixpkgs-older` are Lean's, not ours.** They are nixos-19.03 and
    # nixos-18.03, there so *their* release job can build tarballs against glibc
    # 2.26/2.27 for old Linux. We never touch a Lean dist tarball, so both are pointed
    # at our own `nixpkgs`: that keeps them out of the store and out of the lock's
    # fetch graph, while still satisfying the input Lean's flake declares (which we
    # cannot remove from *their* flake, only redirect from ours).
    lean4.inputs.nixpkgs-old.follows = "nixpkgs";
    lean4.inputs.nixpkgs-older.follows = "nixpkgs";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
      treefmt-nix,
      codec,
      lean4,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };

        # **The Lean 4 toolchain: nixpkgs' derivation, built from the pinned source.**
        # `lean4` (the output argument) is the flake input above — a source tree whose
        # immutable rev and hash `flake.lock` records. Taking `pkgs.lean4`'s
        # derivation keeps the build inputs (gmp, libuv, cctools, the `cadical` pin)
        # correct for this nixpkgs, so only the version and the source move.
        #
        # `version` is a *label* here, not the pin: the pin is `lean4`'s ref in
        # `inputs` above and its locked rev below. It is kept in step with that ref
        # because the string is what appears in the derivation name and in
        # `lean --version`'s banner — a stale label would be a sentence that disagrees
        # with the compiler, which is the defect class this repo records most often.
        #
        # **`v4.36.0` also needs cadical handed to CMake explicitly.** Its
        # `CMakeLists.txt` takes `CADICAL`, `CADICAL_LIB` and `CADICAL_INCLUDE_DIR`,
        # and when they are absent it falls through to `FetchContent`, which
        # `git clone`s `arminbiere/cadical` **at build time** — measured, in the
        # sandbox: `fatal: unable to access 'https://github.com/arminbiere/cadical/'`.
        # nixpkgs' 4.35.0 derivation passes the binary on `PATH` only, which was enough
        # for the older `find_program` path. So the three flags are supplied from
        # nixpkgs' own `cadical` (`lib` output for the static archive, `dev` for the
        # header) rather than re-fetched.

        # The cadical pin nixpkgs' own `lean4` derivation uses, named once here so the
        # three CMake flags below and the derivation's own build input cannot drift
        # apart. **2.1.3, not nixpkgs' default 3.0.1** — see `cmakeFlags` below.
        cadical' = pkgs.cadical.override { version = "2.1.3"; };

        lean4' = pkgs.lean4.overrideAttrs (o: {
          version = "4.36.0";
          src = lean4;
          # **cadical must be the 2.1.x line, not nixpkgs' default 3.0.1.** These
          # flags must point at the *same* `cadical'` the 4.35 derivation pins
          # (`cadical.override { version = "2.1.3"; }`), not bare `pkgs.cadical`.
          # Measured, and it is the failure the first attempt hit:
          #   src/runtime/cadical.cpp:172: no member named 'reserve' in 'CaDiCaL::Solver'
          # Lean's own comment beside that call says why:
          #   "`reserve` was renamed to `resize` (with unchanged semantics) in CaDiCaL 2.2."
          # so Lean 4.36.0 requires cadical <= 2.1.x, and 3.0.1 cannot link against it.
          cmakeFlags = (o.cmakeFlags or [ ]) ++ [
            (pkgs.lib.cmakeFeature "CADICAL" "${cadical'}/bin/cadical")
            (pkgs.lib.cmakeFeature "CADICAL_LIB" "${cadical'.lib}/lib/libcadical.a")
            (pkgs.lib.cmakeFeature "CADICAL_INCLUDE_DIR" "${cadical'.dev}/include")
          ];
        });

        # The `codec` dependency's source dir (Lake builds it from source via
        # the `require codec from "<path>"` rewrite — no pre-built `.olean`
        # needed, no git clone).
        codecSrc = codec.outPath;

        # Lean package: the `default.nix` native derivation + proof check.
        _pkg = import ./default.nix {
          lean4 = lean4';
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
