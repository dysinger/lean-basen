import Lake
open Lake DSL
open System

/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

package basen

/- `@ "master"` is the *floating* dev-loop ref, deliberately: `lake build` from
this checkout tracks the tip of `lean-codec`'s default branch (which really is
`master`, not the template's `main` — the template predates this repo and the
branch was never renamed). This ref is **not** the reproducibility anchor for a
Nix build: `flake.nix` pins `codec` as a flake input and `default.nix` rewrites
this `require` into `require codec from "./codec-src"`, so a Nix build uses the
locked revision in `flake.lock` and this line is never even read.

The two therefore disagree only outside Nix, which is exactly what is wanted: a
fast-moving dev loop here, a pinned revision there. Do not "pin" this line to a
commit SHA — that only makes `lake build` fail after a `flake.lock` bump (the
`bad import` symptom described in the sibling `lean-codec` AGENTS.md), without
adding reproducibility that `flake.lock` does not already provide. -/
require codec from git "https://github.com/dysinger/lean-codec.git" @ "master"

@[default_target]
lean_lib basen where
  roots := #[`BaseN]
  /- The proof gate, made real. `lake build` only *warns* on `sorry`
  (`declaration uses 'sorry'`), so a plain build goes green with an incomplete
  proof — verified in this repo by stubbing a theorem: exit 0 with a warning.
  `-DwarningAsError=true` promotes that warning to an error, making the
  **compiler** the authority instead of a parallel `sorry` lint that could drift
  (`admit`, a tactic-generated `sorryAx`, ...). This mirrors
  `lean-codec/lakefile.lean`, which does the same for `lean_lib codec`; the flag
  belongs on the *library* rather than on one consumer so every path that
  compiles `BaseN` inherits it (including `bench` and the sandboxed
  `nix build .#checks.lean`). This is what lets `AGENTS.md` and `README.md` call
  zero-`sorry` *enforced* rather than merely *observed*. -/
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib Axioms where
  roots := #[`Axioms]
  /- The same flag, for the same reason. `Axioms` is the `#guard_msgs` gate
  library, so a `sorry` reaching it must fail too — otherwise the gate could be
  satisfied by an unproven law. -/
  moreLeanArgs := #["-DwarningAsError=true"]

/-- Compile the **benchmark-only C reference parser** (`BaseN/CRefVarint.c`) into an
object file.

This is *not* a Layer-2 trust seam and is **not** part of the `#print axioms` gate:
nothing in the proven library calls it, it carries no `@[extern]` primitive in any
`BaseN/` module, and the library stays pure Lean. It exists only so the bench can
measure a hand-written C varint parser over the same bytes as `varintValue`, which
`AGENTS.md` names as the honest reference for a per-element codec (a `memcpy` ratio is
a category error). Linked into `bench` only.

`AGENTS.md`'s "one bench-only reference parser per package" rule names this file and
`lean-codec`'s `Codec/CRef.c`; the declaration that reaches it is `cRefVarintDecode` in
`Bench.lean`, exactly as `cRefByteMany` lives in `lean-codec`'s `Bench.lean` and never
in its library. -/
target cRefVarintO (pkg) : FilePath := do
  let oFile := pkg.buildDir / "CRefVarint.o"
  let srcFile := pkg.dir / "BaseN" / "CRefVarint.c"
  buildLeanO oFile (Job.pure srcFile)

/- The same flag again, for the same reason, and it was **missing** here until
`basen-radix`'s §8.8. `-DwarningAsError` on `lean_lib basen` rides on the modules *that
lib compiles*; `Bench.lean` is in neither `basen` nor `Axioms`, so a `sorry` in its own
theorems was a **warning** and `lake build bench` still went green. `lean-codec` fixed
exactly this shape in `codec-audit-round-nine` §1.8; the port to `basen` never happened,
so the "zero warnings" claim was *observed*, not *enforced*. Verified load-bearing: with
this flag, stubbing one of `Bench.lean`'s own `example`s to `sorry` fails the build. -/
lean_exe bench where
  root := `Bench
  moreLeanArgs := #["-DwarningAsError=true"]
  moreLinkObjs := #[cRefVarintO]
