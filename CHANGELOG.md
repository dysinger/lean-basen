# Changelog

All notable changes to `basen` (Lean package `basen`, module namespace `BaseN`).

Format: dated sections, newest first. This file records _what landed and why_;
the OpenSpec ledger in the sibling `lean-codec` repo
(`openspec/changes/lean-basen/`) records the task-level detail, and `AGENTS.md`
records the conventions.

## 2026-12-02 — Lean 4.36.0, and one `Classical.choice` regression it exposed

Toolchain: `lean4` 4.35.0 → **4.36.0**, pinned as a flake input on the upstream tag
(`lean4.url = "github:leanprover/lean4/v4.36.0"`) with nixpkgs supplying the
derivation via `overrideAttrs`; nixpkgs itself is updated to `c555305` (2026-12-01)
and still ships 4.35.0, so `pkgs.lean4` alone could not reach the new release. The
pin lives in `flake.lock`; no `rev`/`sha256` appears in any nix file. Same shape as
the `codec` change, which landed the mechanism first.

**4.36.0 needs cadical ≤ 2.1.x, and nixpkgs' default is 3.0.1.** Measured, not
assumed: supplying bare `pkgs.cadical` fails the build with
`src/runtime/cadical.cpp:172: no member named 'reserve' in 'CaDiCaL::Solver'`, and
Lean's own comment beside that call says _"`reserve` was renamed to `resize` … in
CaDiCaL 2.2"_. `reserve` is present in rel-2.1.2/rel-2.1.3 and absent in
rel-3.0.0/rel-3.0.1. The three CMake flags now point at the 2.1.3 pin nixpkgs'
derivation already used.

**The stdlib change that mattered: `String`'s `BEq` and `Nat`'s `beq` lemmas are now
classical.** 29 theorems started reporting `[propext, Classical.choice, Quot.sound]`.
Two distinct causes, both measured:

- `beq_iff_eq` and `beq_eq_false_iff_ne` _state_ `[propext]` and _use_
  `Classical.choice` at `Nat`. Replaced by `beq_true_iff_eq` / `beq_false_iff_ne`,
  which go through the definitional reduction `(a == b) = decide (a = b)` and then
  `decide_eq_true_eq` / `decide_eq_false_iff_not`. Both are `[propext]`-only, and
  `isZeroDigit_eq_true_iff` is now _stronger_ than before (`[propext]`, not
  `[propext, Quot.sound]`). This fixed 21 of the 29.
- **`allInstances_cover`'s Bool conjunct is inherently classical, and its docstring
  was lying.** `String`'s `BEq` is not `String.decEq` — it is built from
  `Std.LinearOrderPackage`, whose `le_total` is classical
  (`#print axioms String.instLinearOrderPackage` → `[propext, Classical.choice,
Quot.sound]`). So `runNames.all (fun n => !runThenTailNames.contains n) = true`
  carries `Classical.choice` **in its statement**, and no proof can remove it; the
  one bridge, `List.contains_eq_mem`, needs the same classical `LawfulBEq`. The old
  comment claimed `[propext, Quot.sound]`-only and that claim is now recorded as
  refuted. The law is **restated in `Prop`** — `∀ n, n ∈ runNames → n ∉
runThenTailNames` — which is **strictly stronger** (it states the real claim rather
  than a reduction of it) and `[propext, Quot.sound]`-only. Same reasoning as the
  `Perm` → append decision this law already records.

**The gate delta.** Six `eq_def` lemmas are no longer public
(`Base32.b32Split`, `b32Split_ofBytes`, `Base64.b64Split`, `b64Split_ofBytes`,
`Radix.natVal`, `Radix.toNat`) and are deleted from the allowlist; three theorems are
added (`beq_true_iff_eq`, `beq_false_iff_ne`, `cover_names_eq`) and pinned.

```
basen 761 = 707 + 54   (was 764 = 704 + 60)
defs  185 = 167 + 18   (unchanged)
```

`Classical.choice` appears nowhere, and all four gate arms are green.

## 2026-11-24 — A strict numeral reader, beside the lax fold

`basen-consumer-surface` §4. `BaseN/RadixCodec.lean` gains `isCanonical`, `isDigitsOnly`,
`numeralText` and nine pinned laws. All nine are `[propext, Quot.sound]`-only.

**`toNat` is unchanged.** It stays the lax fold: `toNat 10 "007" = some 7`. The reader
is added **beside** it, never over it — folding the two together would make the lax
path reject input it must accept.

```lean
def isCanonical (b : Nat) (ds : List UInt8) : Bool := decide (trimFor b ds = some ds)
def isDigitsOnly (b : Nat) (ds : List UInt8) : Bool := isCanonical b ds && !ds.any isBlank
def numeralText (b : Nat) (ds : List UInt8) : Option Nat :=
  if isDigitsOnly b ds then toNat b ds else none
```

**The contract is the `some`-form**, not the plan's original biconditional:

```lean
theorem numeralText_spec {b : Nat} {ds : List UInt8} {n : Nat} :
    numeralText b ds = some n ↔ isDigitsOnly b ds = true ∧ toNat b ds = some n
```

`numeralText b ds = toNat b ds ↔ trimFor b ds = some ds` is **false on `"007"`** (design
D3): the right side is false because `trimFor 10 "007" = some [0x37] ≠ some "007"`, so
the biconditional holds only by both sides happening to be false — and it breaks outright
on `" 7"`. The `some`-form names the number produced, which an `isSome` form cannot.

**A plan defect, found by measurement rather than by asking.** `design.md` D3's
parenthetical said `"007"` "**IS** canonical under `trimFor`", and `tasks.md` §4.2 listed
`isCanonical 10 "007" = true` and `isCanonical 10 " 7" = true`. All three are false —
of `isCanonical`'s own definition _and_ of the live spec, whose "Three spellings are one
value" scenario names `"007"` as a **variation presented** whose canonical numeral is
`"7"`. Measured:

```
#eval trimFor 10 (bs "007")                        -- some [55]
#eval (trimFor 10 (bs "007") == some (bs "007"))    -- false
#eval isCanonical 10 (bs "007")                     -- false
#eval isDigitsOnly 10 (bs "007")                    -- false
#eval isDigitsOnly 10 (bs " 7")                     -- false
#eval isDigitsOnly 10 (bs "7")                      -- true
```

`README.md`'s `[S7]` says the same thing in the same words — the quotient **reifies a
canonical representative**, so a canonical form is a fixed point of the normaliser and a
spelling that collapses into it is not one. The definition, `[S7]` and the spec agree;
the two expectations did not, and the expectations were the thing that was wrong. The
four literal witnesses now carry `isCanonical 10 "007" = false` with the reason in
their docstrings.

**The fork, stated without a ranking.** Neither predicate is "stricter" than the other —
`isCanonical` answers "is this the quotient's representative?", `isDigitsOnly` answers
"is it the representative, spelled from the alphabet only?". `basen`'s quotient says
`"  7"` denotes `7` (and `trimFor` proves it); a wire format's grammar says a blank is
not a digit. Both are right about what they are asked, and the relation between them is
the one-directional `isDigitsOnly_implies_isCanonical` — a converse would be false.

**Why not an `Iso`, and why the name does not mention RFC 3986.** Not an `Iso`: the
reader is not injective on raw syntax (`"007"` has no image), so its inverse law would be
the lax law plus a guard — weaker than `numeralIso`, which is already proved. And the
predicate is named for what it is rather than after a URI grammar: `isCanonical` already
rejects `"010"` (`trimFor 10 "010"` collapses to `"10"`), and "no whitespace in a
dec-octet" is a fact about RFC 3986's own production, which belongs to `lean-ip` when it
_chooses_ this predicate — not to a package that implements RFC 4648 plus its own
base-2/4/8/10 specs.

**Mutation-tested, both fail the build, neither committed:** changing `numeralText`'s body
to `toNat b ds` (the fall-through the reader exists to prevent) breaks `numeralText_spec`
and three of the four literal witnesses; deleting `numeralText_spec` from `gatedNames`
fails three gate arms naming it.

**Green at** (quoted from `nix develop --command lake build`, this commit):

```
info: basen axiom gate: 0 definitions dropped by the name classifier, all reason-recorded (52 listed)
info: basen axiom gate: 10 def-name patterns, each matching a recorded declaration
info: basen axiom gate: 704 pinned + 60 allowlisted = 764 of 764 public theorems (0 explicit exclusion(s))
info: basen axiom gate: 764 public theorems partitioned, 704 pinned and 60 allowlisted
info: basen axiom gate: header numbers verified (764 = 704 + 60); prose paragraph says 707 pins = 704 BaseN + 3 Codec
info: basen axiom gate: 187 public definitions covered, 169 mentioned and 18 allowlisted (mention proxy)
info: basen axiom gate: native_decide stated count verified (12 uses in Bench.lean, all bench-lane, none in the gate)
info: basen axiom gate: stated footprints verified against the environment (45 claim site(s))
Build completed successfully (31 jobs).
```

The theorem gate moved `755 = 695 + 60` → `764 = 704 + 60` (+9 laws) and the def table
`184 = 166 + 18` → `187 = 169 + 18` (+3 defs: `isCanonical`, `isDigitsOnly`,
`numeralText`, all three _mentioned_ by gated theorem types, so nothing new on the
allowlist). Footprints `559 + 87 + 49 = 695` → `568 + 87 + 49 = 704`: +9
`[propext, Quot.sound]`, **+0 axiom-free** — every new law is `decide`, `rfl`, `simp` or
a short rewrite, and every one reports `[propext, Quot.sound]`.

`Bench.lean` is untouched: nothing here is a performance claim.

## 2026-11-24 — `RunThenTail`: the padded pair's own run shape, proved equal to the committed decoders

`basen-consumer-surface` §3. §1–§2 (the five `Run` values and their enumeration) are
the section below; §4's strict numeral reader is separate and did not land here. The
OpenSpec delta lives in `../lean-codec/openspec/changes/basen-consumer-surface/`.

**Shape (b) — a `Run`-shaped value for the padded pair — was FALSIFIED, and by the
types rather than by preference.** `Run.decodeFull` is `Codec.decodeFull r.elem
r.step`, codomain `Option (List α)`. The padded bases' element is `Codec (List
UInt8)`, so a `Run (List UInt8)`'s whole-input decoder is **`Option (List (List
UInt8))`** — a list of blocks — while `decodeFullB64 : {n : Nat} → Bytes n →
Option (List UInt8)` returns a byte list. A structure _extending_ `Run` inherits the
projection unchanged (proved by `rfl` in the change's probe); overriding it would mean
overriding `decodeFull`, `encode` **and** `rel`, after which the value is a different
type wearing `Run`'s constructor.

**What landed instead: `BaseN.Common.RunThenTail`, shape (a).** `elem`, `step`, `tail`,
`htail`, `arity` — **flattened**, not a nested `blocks : Run α` field. A first attempt
held the block layer as a nested `Run` and the projections then do not reduce, so
neither `decodeFull r.blocks` nor `decodeFull r.tail` closes; flattening is what makes
the equality proofs go through. `RunThenTail.decodeFull` is the composition by
definition and returns `Option (List UInt8)` for `α = List UInt8`. `Common.Run` itself
was **not** edited.

**Two values and two equality laws, each `rfl` — one line of proof apiece:**

```lean
theorem b64ThenTail_decodeFull :
    ∀ (n : Nat) (s : Bytes n), RunThenTail.decodeFull b64ThenTail s = decodeFullB64 s := by
  intro n s; rfl
```

with the base32 twin against `decodeFullB32`. Both report `[propext, Quot.sound]`.
**Proof size: `intro n s; rfl` — one tactic line, per base, no helper lemmas.** Because
the composition _is_ the definition on both sides, a consumer holding `b64ThenTail` is
reading `decodeFullB64` itself, not a twin that could drift from it.

**The equality is not vacuous, and the mutation measures it.** Flipping
`b64ThenTail`'s `arity` from `1` to `2` makes `b64ThenTail_decodeFull` fail at
`Base64.lean:894` with `Tactic 'rfl' failed: The left-hand side b64ThenTail.decodeFull
s is not definitionally equal to the right-hand side decodeFullB64 s`. The two sides
are separate definitions whose bodies coincide; change one and the `rfl` refuses.

**The enumeration is now two asserted lists, and a cross-list law pays for it.**
`BaseN/RunInstances.lean` already carried `runInstances` (five `Run`). It now also
carries `runThenTailInstances : List (String × RunThenTail (List UInt8))` with
`_names`, `_length` (`= 2`) and `_members`, mirroring the five-list's three laws, and
`allInstances_cover` asserting the two name lists are **disjoint** and that their
concatenation **equals** the literal seven (`["bit", "quartet", "oct", "dig",
"hex", "b32", "b64"]`). `NamedRunThenTail` needed `Type 1`, not `Type` —
`RunThenTail` bundles `Codec` values — the same reason `NamedRun` did in §2.

**One defect found while writing it: `Perm` leaks `Classical.choice`.** The first
draft of `allInstances_cover` stated coverage as `(runNames ++ runThenTailNames).Perm
[...]`. `decide` closes it, and the result reports `[propext, **Classical.choice**,
Quot.sound]` — the dependent-inductive-over-a-list shape this repo's `Classical.choice`
trap catalogue records. Replaced with the concatenation equality, which has the same
force (and additionally pins the order, as `radixInstances_radices` does) and is
`[propext, Quot.sound]`-only. Measured on the very law before it shipped.

**Mutation-tested, all three fail the build, none committed:**

| mutation                                                  | caught by                                                                    |
| --------------------------------------------------------- | ---------------------------------------------------------------------------- |
| delete the `("b32", …)` entry from `runThenTailInstances` | `_names`, `_length`, `_members` (term construction) and `allInstances_cover` |
| change the asserted `_length` `2` → `3`                   | `runThenTailInstances_length`                                                |
| remove `"b64"` from the cross-list expected set           | `allInstances_cover` (`decide` proved the proposition false)                 |

Deleting the b32 entry is the case that would have been silent under one list updated
in the same edit — `_members`' remaining conjunct is still true and an editor changing
the literal to `1` would take the whole claim away. The cross-list law is what stops it.

**Green at** (quoted from `nix develop --command lake build`, this commit):

```
info: basen axiom gate: 0 definitions dropped by the name classifier, all reason-recorded (52 listed)
info: basen axiom gate: 10 def-name patterns, each matching a recorded declaration
info: basen axiom gate: 695 pinned + 60 allowlisted = 755 of 755 public theorems (0 explicit exclusion(s))
info: basen axiom gate: 755 public theorems partitioned, 695 pinned and 60 allowlisted
info: basen axiom gate: header numbers verified (755 = 695 + 60); prose paragraph says 698 pins = 695 BaseN + 3 Codec
info: basen axiom gate: 184 public definitions covered, 166 mentioned and 18 allowlisted (mention proxy)
info: basen axiom gate: native_decide stated count verified (12 uses in Bench.lean, all bench-lane, none in the gate)
info: basen axiom gate: stated footprints verified against the environment (45 claim site(s))
Build completed successfully (31 jobs).
```

The theorem gate moved `744 = 689 + 55` → `755 = 695 + 60` (+6 pinned: the two
`_decodeFull` equalities and the four enumeration laws; +5 allowlisted: the five
`RunThenTail` compiler-emitted/field-projection theorems) and the def table
`173 = 157 + 16` → `184 = 166 + 18`. The footprint distribution moved
`555 + 87 + 49 = 691` → `559 + 87 + 49 = 695`: the four new laws are all `rfl` or
`decide` over structures and all four report `[propext, Quot.sound]`, so the axiom-free
bucket is **+0** — the same lesson §1–§2 recorded, measured again.

Every number above came from the build in this commit. The §1–§2 section that follows
quotes the gate as it stood _then_ (`744 = 689 + 55`); it is history, not the current
line.

## 2026-11-24 — Five `Run` values, and an enumeration that cannot shrink silently

`basen-consumer-surface` §1–§2 (the change's own hard stop; §3's composed
`b32Run`/`b64Run` and §4's strict numeral reader are separate and did not land here).
The OpenSpec delta lives in `../lean-codec/openspec/changes/basen-consumer-surface/`.

**Four one-line records, zero new mathematics.** `BaseN.Base2.bitRun`,
`BaseN.Base4.quartetRun`, `BaseN.Base8.octRun` and `BaseN.Base10.digRun` join the
existing `BaseN.Base16.hexRun`, each `{ elem := {x}Elem, step := {x}ConsumesByte }`
over an element and a productivity witness that base had already proved. The gain is
shape, not content: `Run.decodeFull r n s` is now one call for every fixed-width base.
`Base16.lean` was **not** touched — a file move touches a proved module for no
behavioural gain.

**The enumeration is one list, and its scope is five, not seven.**
`BaseN/RunInstances.lean` (imported by `BaseN.lean`) carries
`runInstances : List (String × Sigma (fun α => Run α))` — the shape design D4
_preferred_; the `List Nat` + `∃ r : Run _` fallback was **not used**, because `Sigma`
lets `rfl` see through the projection and the list stays a literal. Three laws:
`runInstances_names` (the five names in order), `runInstances_length` (exactly 5) and
`runInstances_members` (the value at each index is _that_ base's `Run`, not merely
some `Run`). Base32/Base64 have no `Run` value yet, so the file states five and the
two literals change when the composed pair lands. Asserting seven here would have been
the completeness claim this file exists to prevent.

**Mutation-tested, all four fail the build, none committed:**

| mutation                                                               | caught by                                                                                                                    | message                                                                                                                                                                                                                                                       |
| ---------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| delete `("oct", …)` from `runInstances`                                | `runInstances_names`, `runInstances_length`, `runInstances_members`                                                          | `List.map (fun p => p.1) runInstances` is not definitionally equal to `["bit", "quartet", "oct", "dig", "hex"]`; `runInstances.length` is not definitionally equal to `5`; ``Tactic `decide` proved that the proposition `4 < runInstances.length` is false`` |
| rename `"oct"` → `"bogus"` (length and count unchanged)                | `runInstances_names` only                                                                                                    | the same not-definitionally-equal message, naming the expected literal — this is the case `runInstances_length` alone cannot catch                                                                                                                            |
| substitute `hexRun` → `bitRun` at index 4 (names and length unchanged) | **term construction** of `runInstances_members` — elaboration, `RunInstances.lean:106:23`; `_names` and `_length` stay green | `Application type mismatch: The argument rfl has type ?m = ?m but is expected to have type runInstances[4].snd = ⟨UInt8, Base16.hexRun⟩`                                                                                                                      |
| change the asserted length `5` → `6`                                   | `runInstances_length`                                                                                                        | `runInstances.length` is not definitionally equal to `6`                                                                                                                                                                                                      |

**One row's attribution was wrong and a reviewer caught it.** The substitution row
above originally said the failure was caught _by_ `runInstances_members`. It is not:
the law's proof term fails to elaborate, so the theorem is never created and no check
over it runs — the failure is at line 106, at the `rfl` inside the proof. That is a
real check (a mutated literal cannot be proved), but it is a _term-level_ one, and
"caught by `runInstances_members`" attributes it to a law that did not fire.

**And `runInstances_members` cannot catch a mutation made inside a `Run` value.** Editing
`quartetRun`'s `elem` changes both the list entry and the named constant, because both
read the same constant, so the `rfl` still holds. The law's discriminating power is a
_substitution at a slot_, which is what the row records. Its docstring now says this
explicitly; an earlier revision claimed "a mutation of any one value fails at the
conjunct that names it", which is false.

The three laws are `rfl` and each still reports `[propext, Quot.sound]` rather than
"No axioms": the list is over a `Sigma` whose equality relates `Codec` values, so the
literal comparison does not come out axiom-free. Measured, and it moved the gate's
footprint distribution by **+3 `[propext, Quot.sound]` and +0 axiom-free** — a `rfl`
over a structure is not the same claim as a `rfl` over a `Nat`.

**One method correction, recorded because the first draft got it wrong.** The four new
`Run` values were first written as `definitionSurfaceAllowlist` entries with reasons.
The gate's `both` arm refused all four **by name**: `runInstances_members` names them
in its _type_, so all four are _mentioned_, and an allowlist entry beside a mention is
exactly the reason-becomes-false defect that arm exists to catch. They live on the
mentioned side of the partition; the gate, not the task text, decided that.

**Green at** (quoted from `nix develop --command lake build`, this commit):

```
info: basen axiom gate: 0 definitions dropped by the name classifier, all reason-recorded (46 listed)
info: basen axiom gate: 10 def-name patterns, each matching a recorded declaration
info: basen axiom gate: 689 pinned + 55 allowlisted = 744 of 744 public theorems (0 explicit exclusion(s))
info: basen axiom gate: 744 public theorems partitioned, 689 pinned and 55 allowlisted
info: basen axiom gate: header numbers verified (744 = 689 + 55); prose paragraph says 692 pins = 689 BaseN + 3 Codec
info: basen axiom gate: 173 public definitions covered, 157 mentioned and 16 allowlisted (mention proxy)
info: basen axiom gate: native_decide stated count verified (12 uses in Bench.lean, all bench-lane, none in the gate)
info: basen axiom gate: stated footprints verified against the environment (45 claim site(s))
Build completed successfully (31 jobs).
```

The theorem gate moved `741 = 686 + 55` → `744 = 689 + 55` and the def table
`167 = 151 + 16` → `173 = 157 + 16`: +3 theorems, +6 defs (`bitRun`, `quartetRun`,
`octRun`, `digRun`, `runInstances`, `RunInstances.NamedRun`) and +6 mentioned. `hexRun`
was already counted, which is why the def delta is six and not seven — measured by a
constant walk over the environment, not predicted.

`Bench.lean` is **not** in this section: nothing here touches a lane, and the
single-pass figures in the section below are unchanged by it.

## 2026-11-20 — A single-pass varint, proved equal, and measured

`basen-varint-radix` archived with its performance half deferred (`tasks.md`
§11.4–11.6), and `basen-varint-performance` is the successor that picks it up. This is
its §2–§4.

**The yardstick first.** `BaseN/CRefVarint.c` is the package's first C file, and the
second bench-only reference parser in the ecosystem (`Codec/CRef.c` is the other;
`AGENTS.md`'s "one per package" rule now names both). It is bench-only, has no
`@[extern]` in `BaseN/`, is in no axiom gate and is reachable from no `BaseN` module —
the four invariants are unchanged. `Bench.lean` gained a `benchVarint` lane: **value
checks against `varintValue` before any timing**, then three burst rows, then a
`hoistProbe` that requires an invariant measure to be rejected on every run.
`flake.nix` gained `checks.bench`, which builds **and runs** the lane — the runtime
checks were previously unreachable from CI.

**The single pass.** `varintValueAt : List UInt8 → Option (Nat × Nat)` fuses the
decomposition and the fold into **one traversal**, returning `(value, consumed)`. It is
added **beside** `varintRun`/`varintValue`, never over them: every law stays stated over
the decomposition, and the one new obligation is the agreement

```lean
varintValueAt bs
  = (varintRun bs).map (fun p => (shiftFold ((p.1 ++ [p.2]).map group), p.1.length + 1))
```

so it is a refinement of the proved function rather than a second definition of the
format. D4 adds `varintValueBytes (n) (s : Bytes n)`, proved equal through `List.ofFn`;
the module is **not** converted. Every new law is `[propext, Quot.sound]`-only or
weaker — zero `Classical.choice`, checked on all eleven.

**Measured — the lane's own output, `n = 5`, medians in ns/op over 5 rounds.** Six runs
in one session; the single pass beat the proved fold in **6 of 6** and the C reference in
**6 of 6**:

| row             | medians across six runs      |
| --------------- | ---------------------------- |
| C reference     | 190, 189, 194, 173, 150, 118 |
| `varintValue`   | 217, 230, 212, 205, 173, 138 |
| `varintValueAt` | 146, 159, 145, 134, 118, 94  |

So the four traversals cost more than the C's single pass plus its `lean_object`
allocation, and the single pass is ~25–30% faster than the fold it replaces. Absolute
cells move by ~1.5× between runs on this host; the ordering does not. **Quote the
median and the range, never the min alone.**

**Gate:** `686 pinned + 55 allowlisted = 741 of 741` public theorems, `167` public defs
(`151` mentioned, `16` allowlisted), `lake build` 30 jobs, `lake build bench` 56.

## 2026-11-17 — `ServesDigits` split, radix 128, and varint as a run

`basen-radix`'s §7.1 named varint as "enabled by this layer but not delivered", and
said why: "_once `ofNat`/`toNat` exist, varint is radix 128 with a continuation bit_".
The second half of that sentence was wrong, and measurably so — `digitVal 128 0x30` was
`none` for **all 256 bytes**, because `digitVal` is a seven-arm dispatch chain ending in
`else none`. "Varint is radix 128" was not something the layer could express.

**`IsRadix` was carrying two meanings.** "`digitVal` knows this radix's alphabet" and
"this radix is positional — fixed width, an emitter that round-trips" are different
claims, and the four exhaustive matches on `IsRadix` plus its six uses of
`isRadix_le64` are all proofs of the **second**. `isRadix_le64` is false at 128, so
widening it would have forced four correct positional proofs to acquire four arms that
are either vacuous or false.

**The split is additive.** `IsRadix` keeps seven constructors and every positional
lemma keeps its signature; the alphabet claim moves to a new closed inductive:

```lean
inductive ServesDigits : Nat → Prop
  | ofRadix : IsRadix r → ServesDigits r
  | b128    : ServesDigits 128
```

`not_isRadix_128` states the refutation that keeps them from being interchangeable —
there is deliberately **no coercion**, because one would let every positional proof be
claimed at 128. `digitVal` gains one arm (`else if radix = 128 then some (c % 128)`),
**total over bytes**: radix 128's "alphabet" is every byte, its value the low seven
bits. A `c < 128` alphabet would have rejected the very bytes a varint is made of.

There is **no `digitVal_byteOfDigit_128`**: `byteOfDigitNat`'s fallback is `48 + d`, so
at 128 it emits ASCII rather than a 7-bit group and a positional round-trip is
unprovable. A total alphabet with no emitter is coherent for a **run** (whose digits are
chosen by the data) and incoherent for a positional radix — which is exactly the
distinction the split draws.

**Varint is a run, not an eighth radix.** `BaseN/Varint.lean` is new: a maximal
high-bit-set run plus a terminator, folded least-significant-group first. It is **not**
`toNat 128`, and the difference is not cosmetic:

| vector             | groups      | shift-fold | `toNat 128` |
| ------------------ | ----------- | ---------: | ----------: |
| `[0x01]`           | `[1]`       |          1 |           1 |
| `[0x81, 0x01]`     | `[1, 1]`    |        129 |         129 |
| `[0x81,0x81,0x01]` | `[1, 1, 1]` |      16513 |       16513 |
| `[0x80,0x80,0x01]` | `[0, 0, 1]` |  **16384** |       **1** |

The folds agree at every **palindromic** group list — which includes every all-equal one
— so the obvious test vectors prove an equality that is not there.
`varintValue_ne_toNat_128` pins the one that separates them, and **`numeralIso 128` is
deliberately not built**: it would be a bijection onto the wrong object, since a
varint's length encodes a continuation structure rather than a digit count.

`varintRun_reassemble` is stated over a **prefix**, not the whole input: a numeral does
not own the bytes after its terminator, and claiming it did would be false on every
input with trailing data. The consequence is stated rather than left implicit:
`varintValue` decodes the **first** numeral and does not inspect what follows it, so a
truncated continuation sequence or a second numeral is discarded, not rejected.

**The live spec's requirement 7 is repaired in the same change.** `basen-uppercase-prepass`
had an `ADDED`-only delta and so left it asserting the withdrawn RFC obligation as
`SHALL` and citing five deleted declarations. It now states the `MAY`, keeps the
roundtrip obligation, and cites only names that exist.

**Gate:** `698 = 646 + 52` at 29 jobs → **`724 = 670 + 54` at 30 jobs**; defs
`156 = 140 + 16` → **`164 = 148 + 16`**. The job count rising is the check that the new
module is compiled at all. All 24 new laws are `[propext, Quot.sound]`-only, five report
no axioms, and `Classical.choice` appears nowhere.

## 2026-11-15 — case folding is one pre-pass, not a tier

`Base16` carried a **24-theorem case-folding tier** — 27% of the file — so that `6f` and
`6F` both decoded. It was built on a **misquoted RFC**: the header said "RFC 4648 §8
requires a decoder to accept both cases". §8 says the opposite —

> "Base 16 encoding does not require case insensitivity; however, Base 16 decoders
> **MAY** accept lowercase letters."

`MAY`, not `MUST`. Lowercase acceptance is an optional convenience and the strict
uppercase-only decoder is conformant on its own. (`codec` corrected this same misquote
in `codec-audit-round-eight` M-1; `basen` never got the fix, which is why the tier
outlived its own justification.)

The tier was also a **parallel implementation** of `Codec/Normal.lean`, and did not use
the `Normal` `Iso` it constructed: `decodeHexFold` went through `hexRun`, and
`hexBlockIsoF` had no caller outside the tier's own lemmas.

**What replaces it is one shared pre-pass.** `BaseN.Common.upperByte`/`upperBytes` — a
total idempotent `UInt8 → UInt8` map lifted pointwise, with a `Normalizer` instance from
its idempotence — composed **outside** each base's strict decoder:

```lean
decodeHexFold s := Run.decodeFull hexRun (upperBytes s)   -- base 16
decodeB32Fold s := decodeFullB32 (upperBytes s)           -- base 32
```

It lives in `basen`, not `codec`: it is a concrete alphabet operation, and `codec` ships
no concrete format by design. What `codec` supplies is the _mechanism_
(`Normalizer`/`decodeNormal`), which these use rather than re-derive.

**Base 32 gained the decoder, purely additively.** Its alphabet has no lowercase symbols
either (`b32ToVal` has no `97`–`122` branch), so `"my======"` was rejected while
`"MY======"` decoded — measured. `strict_rejects_lowercase` pins that the strict decoder
still rejects it, so the widening cannot have quietly become its behaviour.

**Base 64 is excluded, and the exclusion is asserted.** Its alphabet uses all 64 symbols
including 26 lowercase letters, so case is _data_: `"TWFu"` decodes to `[77, 97, 110]`
("Man") while `"twfu"` decodes to `[183, 7, 238]` — a different, equally well-formed
value. Uppercasing there is silent corruption, not normalisation. `Bench.b64Lower_decodes`
pins both, so a later "helpful" extension breaks the build.

**Mutation-tested, per base, because the failure mode is silent corruption:**

| mutation                             | caught at                        |
| ------------------------------------ | -------------------------------- |
| `upperByte` becomes the identity     | `Common`'s own arithmetic lemmas |
| the fold's offset `-32` → `-31`      | `Common:765`                     |
| `decodeHexFold` without the pre-pass | `Base16:689`, `:711`             |
| `decodeB32Fold` without the pre-pass | `Base32:3998`, `:4009`, `:4054`  |

Every law is `[propext, Quot.sound]`-only or axiom-free, and pinned by a `#guard_msgs`
block: the gate fails the build on any un-pinned public theorem.

**Net: −24 theorems** (gate `722 = 670 + 52` → `698 = 646 + 52`), −29 pins for the
deleted tier, +19 for the pre-pass and the two decoders, and `hexBlockIsoF` off the
definition allowlist (`17` → `16`).

## 2026-11-15 — the numeral layer, and every block iso tied to it

`basen` decoded text to `List UInt8` and **never to a number**. This adds the one missing
rung (`basen-radix` §1–§4): a radix-generic `digitVal` / `toNat` / `ofNat` over `Nat`,
`numeralIso` per radix over the `Codec.Normal` quotient, and a proved tie from each existing
block isomorphism to that fold.

Three requirements were added to the `basen` spec:

- **A numeral denotes a number** — one generic conversion serving all seven radices.
- **A number is its canonical numeral modulo information-free variation** — a total
  bijection into the quotient, with the equivalence in the codomain rather than as a
  weakened law.
- **The block isomorphisms are tied to the generic fold** — a canonicity-filtered
  implication pair per base, not an equality.

The seven radices are 2, 4, 8, 10, 16, 32 and 64, enumerated from one source
(`RadixTie.radixInstances`) so a missing radix is a build failure rather than a shorter list.

**Two corrections the code forced, both recorded where they bite:**

- `design.md` D6's `_L` schema named `bytesOfNat`/`natOfBytes`, which do not exist. Bases
  32/64 are tied through `beVal` (the big-endian byte fold) with `*BlockDecodeLenient` /
  `*BlockUnapply` instead, on **pad-free** vectors.

**Two more, from the post-implementation review of this very entry (`lean-codec`'s
`basen-radix` §8). The second bullet below is the correction of the bullet above it.**

- An earlier version of this entry claimed the seven block `Iso` values had been dropped from
  `definitionSurfaceAllowlist` by giving each a `*BlockIso_apply` law, "so the reason became
  false of them and the drop is honest". That claim is withdrawn: each of those seven statements is
  `:= rfl` on a structure projection, so no edit to the block's `apply` could falsify it. They
  satisfied the def-coverage _statistic_ while saying nothing — the shape `Axioms.lean`
  names as the `propProjections` defect. **The seven theorems are deleted and the seven
  values are back on the allowlist** (allowlist 11 → 18) under the reason that is true of
  them, that their `law` is a proved structure field.
- The `_L` ties above are described as "an arity fact". They are not: `b64BlockApply
[90,103,61,61]` (`"Zg=="`) returns `some [102]` while `toNat 64` on the same bytes is
  `none`. Padding is a **canonicity divergence** — the pad byte is outside the fold's
  alphabet — and the ties are now stated as a genuine implication pair (one theorem per
  direction, matching the five `_8` bases) over `apply`'s image.

**Footprints, measured rather than asserted.** Every law added by this work is
`Classical.choice`-free, `sorry`-free, and pinned by a `#guard_msgs` block — the gate fails
the build on any un-pinned public theorem. But "every law is `[propext, Quot.sound]`-only" was
too strong a sentence for these 182 new pins (`c18b6a3~1` → today, counted from the gate's own
footprint blocks):

| footprint               | count   |
| ----------------------- | ------- |
| `[propext, Quot.sound]` | **127** |
| `[propext]`-only        | **33**  |
| axiom-free              | **22**  |

**Mutation-tested, but not "each".** Seven digit-order perturbations were run, one per base's
tie, not one per law. What that establishes is that the seven _ties_ constrain their blocks;
it says nothing about the other 175, and an earlier version of this sentence said otherwise.

## 2026-11-05 — full axiom-gate coverage, and every lint suppression removed

Two pre-archive audit findings (ledger §6.4 / §6.5), plus the toolchain question
(§6.10) answered.

### Coverage: 418/418 public theorems gated (was 91/404)

`Axioms.lean`'s own docstring says "an un-gated law is not protected", and by
its own standard roughly three quarters of the library was unprotected. Every
remaining public `theorem` is now pinned by a `#guard_msgs` block.

**Measured before writing anything, and the answer was the reassuring one:** all
315 then-ungated theorems were `#print axioms`'d in a single probe, and every one
was already clean — 272 `[propext, Quot.sound]`, 32 `[propext]`, 11 axiom-free,
**zero** `Classical.choice`. So the gap was coverage debt, not a discipline
failure; no proof needed repair. Final distribution across all 418: 367 / 42 / 12.

The new gates were verified **load-bearing by a real leak**, not a `sorry` stub:
injecting `Classical.choice` into `Common.Productive_iso` trips three separate
guards (that law plus two downstream consumers), so a leak fails transitively.
That is the stronger check — it exercises the axiom half rather than the
completeness half.

### Lint: every `set_option linter.… false` is gone

Three file-wide switches (`Common.lean`, `Base64.lean`, `Bench.lean`) hid 24
genuine redundancies — 1 + 2 `unnecessarySimpa` hits and 21 unused `simp only`
arguments — all now **fixed rather than suppressed**. The bench lane was re-verified after
minimising its `simp only` sets — corrupting one expected byte (`0x76` → `0x77`
in the `Zm9v` vector) still fails the build, so tightening the simp sets did not
turn the value check into a tautology.

### Toolchain: upgraded to Lean 4.35.0

`lean4` 4.34.1 → **4.35.0** (nixpkgs `1d06008`, 2026-11-03), and `codec` →
`3277d48`. This was taken because the cost turned out to be **one line**, not a
rebuild: the 4.35.0 toolchain is a cache substitution (`cache.nixos.org` serves
it, HTTP 200), and compiling both libraries against it first showed `basen`
needed **no** source changes at all — `lake build` 25, `bench` 45, `Axioms` 24,
all green as-is. The single break was in `codec`, `Codec/Packed.lean`'s
`decodeFullArraySearch_cons`, where 4.35.0 closes the goal at the `conv`+`rw`
that 4.34.1 left open; the fix is a `first | (tail) | skip` wrapper chosen so
the law stays green on _both_ toolchains.

**A segfault worth knowing about:** immediately after the bump,
`lake build bench` aborted with `lean::exception: unsupported IRType` (exit
139). That was **not** the upgrade — it was stale `.lake` artifacts from the
4.34 build. `rm -rf .lake` and the same command is green (28 jobs). After a
toolchain bump, clean the build directory before believing a crash.

### Toolchain pin (§6.10): corrected to match what builds

Before the upgrade, `lean-toolchain` said `v4.30.0` while **nothing honoured it**: `lake build -v`
showed `…-lean4-4.34.1/bin/lean`, and `default.nix` takes nixpkgs `lean4` with no
reference to the file (elan has 4.30.0 installed, but the dev shell's lean
shadows it on PATH). It was corrected to `v4.34.1`, and now to `v4.35.0` to match the bump.

**This is not a `flake.lock` fix and not an upgrade.** The lock pins a nixpkgs
that legitimately provides 4.34.1, so the lock was always right — only the
`lean-toolchain` text was wrong. The edit is one line, with **no** `flake.lock`
change, no `nix flake update`, and no toolchain rebuild; the gates were re-run to
confirm nothing moved (13 / 25 / 45 / 24 jobs).

For context, since "is 4.34.1 current?" came up: upstream's stable is 4.35.0
(2026-10-12) and nixpkgs master now carries it, so 4.34.1 was **one release (18
days) behind** — current, not stale. At the time of that fix, moving to 4.35.0 was
deferred as an unnecessary rebuild; **it was later taken** (see "Toolchain: upgraded
to Lean 4.35.0" above, and `lean-toolchain` now pins `v4.35.0`). The remaining honest
option, if ever wanted, is to _delete_ `lean-toolchain` rather than maintain a pin
nothing reads — that is an owner call, but it is no longer an inconsistency.

(An earlier version of this paragraph said the move "was declined" as though it were
still the plan, contradicting the section 30 lines above. That was exactly the
self-contradiction shape this repo's `AGENTS.md` names as a defect.)

## 2026-11-05 — `Zh==` and `Zm9=` are rejected, whole-input

The base64 half of the same story as the entry below. Commit `9d5074e` implied
that the non-canonical pad-bit vectors `Zh==` / `Zm9=` were rejected, but
`b64Zh` and `b64Zm9` were **orphaned definitions**: `grep -rn '\bb64Zh\b'`
returned one hit, the definition itself. The rejection was true (`#eval` said
`none`) and unstated. This release adds the whole-input theorem
(ledger §6.2 / §6.3a).

### Added

- `b64Zm9_chars`, `b64BlockApply_b64Zm9_chars`, `b64TailApply_b64Zm9_chars` —
  the `Zm9=` block-level triple, twin of the `Zh==` one that already existed.
  The first is axiom-free, the other two `[propext]`-only.
- `decodeFullB64_reject_b64Zh : decodeFullB64 b64Zh = none` — the whole-input
  rejection of the non-canonical **1-byte** tail. `[propext, Quot.sound]`-only.
- `decodeFullB64_reject_b64Zm9 : decodeFullB64 b64Zm9 = none` — the whole-input
  rejection of the non-canonical **2-byte** tail. `[propext, Quot.sound]`-only.

All five are gated in `Axioms.lean` under a §6.2 block, verified
**load-bearing** by mutation (stubbing `decodeFullB64_reject_b64Zh` to `sorry`
fails `lake build` with `error: BaseN/Base64.lean:3480:8: declaration uses
'sorry'`; restoring it is green, 25 jobs). Both vectors are also
`example`-checked in `Bench.lean` (`lake build bench`, 45 jobs).

### Notes on the proof

The lift is factored as **one** private theorem,
`decodeFullB64_none_of_rejected_tail`, plus two thin instances — not duplicated
per vector. It is parameterised by the pad **position** `kp : Fin 4`, which is
not an accident: the two tails pad at different widths (`Zh==` at index 2,
`Zm9=` at index 3), so the "a twin transfers the proof shape, never the
constants" rule bites _inside_ base64, not only across bases.

The recorded history of this item said it was "blocked on `Suffix`/`splice`
index bookkeeping in the `blocks = []` branch". That was **wrong**, and the
`#eval` check that refuted it was re-run first this time:
`decodeRepeat b64BlockElem b64BlockConsumesByte 4 b64Zh` yields exactly one
decomposition, `(blocks.length, t.remaining) = (0, 4)` — a base64 full block is
4 bytes, so a 4-byte input cannot populate the block run at all. The proof kills
the `cons` branch anyway (a two-line `omega`: `4 ≤ 4 - t.remaining` against
`¬ (kp.val < 4 - t.remaining)`), because a theorem must not rest on a `#eval`
about one literal. No `splice` reasoning and no index transport were needed.

The cost that did appear was in the plumbing: `splice_prefix_read` needs its
`hm : m ≤ n` argument supplied explicitly, and the pad fact must be stated at
`Fin 4` on the _input_ type — `Bytes n` is a function, so `Fin s.length` is not
even well typed, and an `omega` inside a statement's index annotation is
elaborated without the `have`s that make it true.

## 2026-11-05 — `MZ======` is rejected, for real this time

`MZ======` is the **non-canonical** 1-byte base32 tail whose canonical twin is
`MY======` (`0x66`, `'f'`); `MZ` names the same byte with its two pad bits set to
`01` instead of `00`. Naming the canonical spelling matters, because a rejection is
otherwise unreadable: an earlier revision used `MZ======` throughout without ever
pairing it with `MY======`, so a reader met an arbitrary-looking failure
(`codec-audit-round-six` R7-33).

Commit `3dfc249` said in its message that `MZ======` "is not an encoding of
anything". No theorem, definition or vector named `MZ` existed in the file —
`grep -rn 'MZ' BaseN/Base32.lean` returned zero hits. This release adds the
theorem that claim was missing (ledger §6.3b).

### Added

- `MZ : Bytes 8` — the `MZ======` character block itself.
- `b32BlockApply_b32Mz_chars : b32BlockApply MZ-charblock = none` — the §3.5
  rejection at the block decoder, which is where the RFC puts the constraint.
  `[propext]`-only.
- `b32TailApply_b32Mz_chars` — the same, lifted to the tail element.
  `[propext]`-only.
- `not_rel_b32TailElem_of_apply_none` — the bridge from a block-level `none` to
  the tail element's relation; the base32 twin of the base64 one.
  `[propext, Quot.sound]`-only.
- `decodeFullB32_reject_MZ : decodeFullB32 MZ = none` — the whole-input
  theorem. `[propext, Quot.sound]`-only, zero `Classical.choice`.

All four laws are gated in `Axioms.lean`, and the gate was verified
**load-bearing** by mutation: stubbing `decodeFullB32_reject_MZ` to `sorry`
fails `lake build` with `error: declaration uses 'sorry'` naming the
declaration; restoring it is green (25 jobs).

### Notes on the proof

The block-level law needed `b32BlockUnapply [0x66] = some [0x4D, 0x59, …]`
(`MY======`), **not** the `Zg`-analogue one would guess from the base64 twin:
`102 / 8 = 12` → `M` and `(102 % 8) * 4 = 24` → `Y`. The re-encoded literal is
a value in each base's own alphabet, so a ported rejection lemma transfers its
_shape_ but not its constants — `decide` caught the guess.

The whole-input lift mirrors `decodeFullB64_reject_ZgAAAA`: an 8-char input
admits no full block containing `=` (a full-block element is alphabet-only), so
the block run is empty and the single tail element consumes all 8 bytes, at
which point the bridge applies. This is why §6.3b was simpler than §6.2 and not
entangled with its `Suffix`/`splice` bookkeeping — **§6.2's base64 whole-input
lift remains open**; this does not close it.

## 2026-11-04 — Pre-archive audit: the proof gate made real

A hypercritical pre-archive audit compared this repo against `lean-codec` on
four axes (project uniformity, theorem coverage, code quality, archive
readiness). It found three release blockers plus a set of smaller defects.
Findings are recorded as `§6.1`–`§6.10` in the ledger's `tasks.md`.

### The proof gate was not enforced (blocker)

`lakefile.lean`'s `lean_lib basen` had no
`moreLeanArgs := #["-DwarningAsError=true"]`, while `lean-codec`'s
`lean_lib codec` does. A `sorry` therefore produced only
`warning: declaration uses 'sorry'` and the build exited **0** — verified by
stubbing a theorem. That made three files' claims false (`AGENTS.md`,
`README.md`, `default.nix` all called zero-`sorry` "the gate").

The flag is now set on **both** target libraries — `basen` (so every consumer
path, including `bench` and the sandboxed `nix build .#checks.lean`, inherits it)
and `Axioms` (so a `sorry` reaching the `#guard_msgs` gate also fails). Verified
load-bearing: the stubbed theorem now yields
`error: declaration uses 'sorry'` / `error: build failed`, and reverting the stub
leaves `lake build` green.

### Smaller fixes

- `Axioms.lean` now gates four more laws that an audit found referenced only by
  their own declarations: `b64Split_shape`, `b32Split_shape`,
  `b64BlockUnapply_one`, `b64BlockUnapply_two`. They are true and
  the natural load-bearing facts for any future split-level argument, so they
  were gated rather than deleted. Gating them exposed that all four are
  `[propext]`-only, not `[propext, Quot.sound]` — the gate caught it.
- Renamed six snake_case declarations to camelCase, matching the rest of the
  codebase: `decodeFull_b64Tail_of_encode` → `decodeFullB64TailOfEncode`,
  `b64_boundary_pin` → `b64BoundaryPin`,
  `b64_block_run_of_boundary` → `b64BlockRunOfBoundary`, and the same three for
  base32.
- Removed a stray empty `openspec/` directory: git cannot track empty
  directories, so it was local debris, and it was misleading because the ledger
  lives in `lean-codec`.
- Added this `CHANGELOG.md` (companion to `lean-codec`'s).

## 2026-11-02 — Documentation and polish

- `README.md`: replaced three false claims an earlier review followed into the
  source. It documented a `BaseN.roundtrip` dispatcher over an `inductive Base`
  (neither exists — `BaseN.lean` is re-exports only, by design), claimed every
  base proves `roundtrip : decode (encode bs) = some bs` (the real shape is
  `encode bs = some ⟨n, s⟩ → decodeFull … n s = some bs`, and base32/64 name
  theirs `decodeFullB{32,64}_roundtrip`), and its Usage block called
  `Base16.encode`/`Base16.decode`, which do not exist. Every `#eval` output in
  the new text was pasted from a real run.
- `Base8.lean`: deleted nine lemmas that `BaseN/Common.lean` already provides
  (`Productive_*`, `Unambiguous_*`, `Rel_count_satisfy_len`,
  `count_satisfy_unambiguous`). Because a local declaration **shadows** an
  opened one, Base8 had been using its own copies while the other five
  fixed-width bases used `Common`'s — two proofs of the same lemma, free to
  drift apart with no build signal. 731 → 591 lines.
- `Base16.lean`: replaced 30 deprecated tactic uses (`if_neg` → `ite_eq_right`
  ×17, `if_pos` → `ite_eq_left` ×12, `if_true` → `ite_true` ×1). Purely
  mechanical; no statement or proof structure changed. `lake build` is now
  warning-free.

## 2026-11-01 — `bench` wired as a Nix package

`default.nix` gained a `bench` derivation and `flake.nix` exposes
`packages.bench`. Two deliberate choices, both recorded in the file headers:

- it is a **package, not a `checks` entry** — the lane value-checks known
  vectors, which is evidence, not proof, so it must not be able to fail the
  proof gate;
- its `installPhase` **runs** the executable. The vectors are
  `example … := rfl`, which Lake only elaborates while compiling, so a build
  that is not run has verified nothing.

## 2026-10-27 — RFC 4648 conformance theorems

Landed the rejection/canonicality layer (change
`basen-rfc-conformance-theorems`, archived): `decodeFullB{32,64}_conv`,
`_char`, `_char_via_type`, the canonical `B32`/`B64` spine bijection, and the
rejection laws (trailing data after `=`, bad arity, pad at a low slot, invalid
character at any index, overflow for base8/base10).

## 2026-10-20 — Uniform `Codec`-value surface

Landed `basen-uniform-leaf-api` (archived): all seven bases re-expressed as
`codec` `Codec` values over `satisfy`/`count`/`iso` plus the repetition layer,
deleting the bespoke `encode`/`decode` surface. Each base now proves the
inherited roundtrip law, `[propext, Quot.sound]`-only.

## 2026-10-18 — Initial port

Ported `fstar-basen`'s four RFC 4648 bases (Base08/16/32/64) to
`BaseN.Base8/16/32/64` and added Base2/Base4/Base10, which the F* reference
does not have. Repo initialised from `lean-nix-flake-template`, with `codec`
as a flake input injected via `default.nix` so the sandboxed build needs no
network.

## Conventions worth knowing when reading this file

- **`lake build` fails on `sorry`.** The flag is on the library, not on one
  consumer, so every path that compiles `BaseN` inherits it.
- **`lake build Axioms` is the axiom gate.** `Axioms.lean` is a
  `@[default_target]` library of `#guard_msgs` checks, so a
  `Classical.choice` regression fails the build. It is a _sample_ of the laws,
  not full coverage — see `tasks.md` §6.4.
- **`flake.lock` is the only pin.** `lakefile.lean`'s `@ "master"` is a floating
  dev-loop ref that `default.nix` rewrites away; `lake-manifest.json` is
  gitignored and is not a pin.
