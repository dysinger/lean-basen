/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-
# The run instances — two sources, seven bases

`Run α` (in `BaseN.Common`) is the uniform recursion value: `elem` + the
`ConsumesByte` productivity witness, with the three interpretations `decodeFull` /
`encode` / `rel` inherited, never re-defined. Writing the value down for each base
is what makes `Run.decodeFull r n s` **one call shape** for every base — the
property `basen-uniform-leaf-api` (archived) left implicit.

This module is the enumeration that makes "every base has a whole-input value" a
**build failure** rather than a docstring claim, mirroring `radixInstances`
(`BaseN/RadixTie.lean`): a list, a `length` law, and a membership law naming each
member by the *value* it holds.

## Two lists, not one — and the reason is the codomain, not a preference

Seven bases, **two run shapes**, therefore two lists:

* **`runInstances`** — the five fixed-width bases (`2`, `4`, `8`, `10`, `16`), each a
  `Run UInt8` whose `Run.decodeFull` is `Option (List UInt8)`.
* **`runThenTailInstances`** — the padded pair (`32`, `64`), each a
  `RunThenTail (List UInt8)` whose `decodeFull` is `Option (List UInt8)` by the
  block-run-plus-tail composition, and is **proved equal** to the committed
  `decodeFullB32`/`decodeFullB64`.

**A `Run` cannot hold the padded pair, and the type says so.** `Run.decodeFull` is
`Codec.decodeFull r.elem r.step`, codomain `Option (List α)`; for `α = List UInt8`
that is `Option (List (List UInt8))` — a list of blocks — while `decodeFullB64`
returns `Option (List UInt8)`. An earlier revision of this docstring said the pair
"has no `Run` value **yet**" and that this file would "gain two entries". That was
the shape design D2 originally chose and then **falsified by measurement**; the pair
does not get a `Run` at any point, and this file gained a second *list* instead.

An earlier revision also gave "different signatures" as the reason, which a `#check`
refutes — `decodeFullB64 : {n : Nat} → Bytes n → Option (List UInt8)` has the *same*
argument shape as the tail of `Run.decodeFull`. The honest ground is the **codomain**.

## Why two lists and not one sum-typed list

A sum (`Run α ⊕ RunThenTail α`) would let a `Run` masquerade in the `RunThenTail`
slot or vice versa; two lists keep each shape's membership law exact. The cost is
that "every base has an entry" becomes a claim about **two** lists — so
`allInstances_cover` asserts the two names lists are **disjoint** and **together are
exactly the seven known bases**. Without it, two lists are two chances to under-count,
and a base dropped from the padded list would leave both membership laws true.

## Why the `Sigma`, and not a `List Nat` fallback

`Run` is polymorphic in its element type, so the values cannot share one
`List (Run _)` — the element types differ. The enumeration is therefore
`List (String × Sigma (fun α => Run α))`: a name paired with the value *and* its
element type. That is the stronger of the two shapes design D4 permitted, and it is
the one used here — **the `List Nat` + `∃ r : Run _` fallback was not needed**,
because `Sigma` lets `rfl` see through the projection and the list stays a literal.

The name is `String` rather than a bespoke inductive so that the membership law can
be a single `rfl` against a list literal, exactly as `radixInstances_radices` is.
-/

import BaseN.Base2
import BaseN.Base4
import BaseN.Base8
import BaseN.Base10
import BaseN.Base16
import BaseN.Base32
import BaseN.Base64

namespace BaseN.RunInstances

open BaseN.Common

/-- One named `Run` value, with its element type existentially bound so that values
over different element types can share a list. -/
abbrev NamedRun : Type 1 := String × (Sigma fun α => Run α)

/-- **The `Run` values this package carries: one source, first list.**

The five fixed-width bases, in radix order. Base32/Base64 are absent by
construction, not by omission — they are `RunThenTail` values and appear in
`runThenTailInstances` below, because a `Run (List UInt8)` would decode to
`Option (List (List UInt8))` (see the module docstring). -/
def runInstances : List NamedRun :=
  [ ("bit", ⟨UInt8, BaseN.Base2.bitRun⟩),
    ("quartet", ⟨UInt8, BaseN.Base4.quartetRun⟩),
    ("oct", ⟨UInt8, BaseN.Base8.octRun⟩),
    ("dig", ⟨UInt8, BaseN.Base10.digRun⟩),
    ("hex", ⟨UInt8, BaseN.Base16.hexRun⟩) ]

/-- The enumeration holds exactly the five bases this session adds/states, in order.

**The literal is the point, not the equality.** This is `rfl`, so it constrains no
proof — what it constrains is the *source list*: dropping a `Run` value makes the
two sides differ in length, and reordering or substituting one makes them differ in
name, so either edit fails the build here rather than shortening the enumeration
silently. `runInstances_length` alone would not catch a substitution (a 5-element
list with `"hex"` swapped for `"bogus"` keeps the length), which is why both are
here — the same division of labour as `radixInstances_length` /
`radixInstances_radices`. -/
theorem runInstances_names :
    runInstances.map (fun p => p.1) = ["bit", "quartet", "oct", "dig", "hex"] := rfl

/-- The enumeration is exactly five `Run` values — the five fixed-width bases. -/
theorem runInstances_length : runInstances.length = 5 := rfl

/-- **The membership law: each named base carries *that* value, not merely a value.**

`runInstances_names` pins the names; this pins what the name is attached to. Without
it the list could carry five well-named entries all holding `bitRun`, and every
count and every name would still agree. It is stated as five `rfl`s against the
literal at each index rather than as a `∀` over the list, because the element types
differ — `List.get` at a literal index lets the type be read off the literal, which
a quantified statement cannot do without a per-entry `cases`.

**What this law does and does not catch — stated precisely, because an earlier
revision over-claimed it.** It fires when a list *slot* and the named constant beside
it diverge: putting `bitRun` where `hexRun` belongs makes the literal at index 4 and
the list entry at index 4 different values, and the `rfl` fails. It does **not**
catch a mutation made *inside* a `Run` value — editing `quartetRun`'s `elem` changes
the list entry and the named constant on the right-hand side **together**, since both
read the same constant, so both sides stay equal and this law passes. Such a mutation
is caught by `quartetRun`'s own proof obligations (the `ConsumesByte` witness is over
the element it is given) and by the gate's footprint blocks, not here. The mutation
that exercises this law is therefore a *substitution at a slot*, which is what the
CHANGELOG records. -/
theorem runInstances_members :
    (runInstances[0]'(by decide)).2 = ⟨UInt8, BaseN.Base2.bitRun⟩
  ∧ (runInstances[1]'(by decide)).2 = ⟨UInt8, BaseN.Base4.quartetRun⟩
  ∧ (runInstances[2]'(by decide)).2 = ⟨UInt8, BaseN.Base8.octRun⟩
  ∧ (runInstances[3]'(by decide)).2 = ⟨UInt8, BaseN.Base10.digRun⟩
  ∧ (runInstances[4]'(by decide)).2 = ⟨UInt8, BaseN.Base16.hexRun⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The second list: the padded pair's `RunThenTail` values

Mirrors the five-list's three laws exactly — one source, an asserted length, and a
membership law naming the value at each index. The element type is fixed
(`List UInt8`) for both members, so the `Sigma` of the first list is not needed here
and the list is `List (String × RunThenTail (List UInt8))`.

**Why not merge into `runInstances` with a sum type.** A sum would let a `Run` value
masquerade in the `RunThenTail` slot or vice versa, and neither membership law would
see it. The cross-list law `allInstances_cover` below is what buys back the
completeness the merge would have given, and it states it as two exact facts
(disjoint, and together = the seven) rather than as one list's length. -/

/-- One named `RunThenTail` value.  `RunThenTail (List UInt8)` lives in `Type 1` (it
bundles `Codec` values), so the pair is `Type 1` too — the same reason `NamedRun`
needed `Type 1` in the first list. -/
abbrev NamedRunThenTail : Type 1 := String × RunThenTail (List UInt8)

/-- **The padded pair's whole-input values: one source, second list.**

In radix order, as `runInstances` is. Each decoder is proved equal to the committed
`decodeFullB32`/`decodeFullB64` (`b32ThenTail_decodeFull`, `b64ThenTail_decodeFull`). -/
def runThenTailInstances : List NamedRunThenTail :=
  [ ("b32", BaseN.Base32.b32ThenTail),
    ("b64", BaseN.Base64.b64ThenTail) ]

/-- The second list holds exactly the padded pair, in order. `rfl`, so it constrains
the *source list*: dropping an entry shortens it and substituting one renames it,
both of which fail here. -/
theorem runThenTailInstances_names :
    runThenTailInstances.map (fun p => p.1) = ["b32", "b64"] := rfl

/-- The second list is exactly two values — the padded pair. -/
theorem runThenTailInstances_length : runThenTailInstances.length = 2 := rfl

/-- **The second membership law**, stated at literal indices for the same reason as
`runInstances_members`: the value at each slot is *that* base's, so a substitution at
a slot fails at term construction. It shares that law's limitation — an edit made
*inside* a `RunThenTail` value moves both sides together and passes here; what catches
that is the equality law (`b64ThenTail_decodeFull` fails when `arity` is changed, which
is the measured mutation). -/
theorem runThenTailInstances_members :
    (runThenTailInstances[0]'(by decide)).2 = BaseN.Base32.b32ThenTail
  ∧ (runThenTailInstances[1]'(by decide)).2 = BaseN.Base64.b64ThenTail :=
  ⟨rfl, rfl⟩

/-! ## The cross-list law

"Every base has a whole-input value" is now a claim about **two** lists, so it needs a
law over both. Without one, deleting the `b32` entry would leave
`runThenTailInstances_members` true (both remaining slots are right) and
`runThenTailInstances_length` false only because the literal says 2 — and an editor
updating that literal to 1 in the same edit would take the whole claim away silently.

The two halves are deliberately **exact** rather than "at least": disjointness says
no base appears in both shapes, and the union equalling the literal seven says no base
is missing. A `≥` on either side would let a base be counted twice, or let a name be
invented, while the count still agreed. -/

/-- The names each list carries, stated once so the cross-list law reads them rather
than restating the maps (a second copy of the same expression is a second thing to
drift). -/
def runNames : List String := runInstances.map (fun p => p.1)
def runThenTailNames : List String := runThenTailInstances.map (fun p => p.1)

/-- The two name lists, stated exactly. Read by the disjointness law below so it does
not restate the maps. -/
theorem cover_names_eq :
    runNames = ["bit", "quartet", "oct", "dig", "hex"]
      ∧ runThenTailNames = ["b32", "b64"] := ⟨rfl, rfl⟩

/-- **The seven bases are covered exactly once, across the two lists.**

The names are disjoint, and together they are the literal seven — so a base dropped
from either list, or added to both, fails the build here. This is the law that pays
for the second list existing at all.

**Stated as two exact facts, not as a count.** Disjointness is `no name of the first
list occurs in the second`; coverage is an **equality against the literal seven**, so
the union has no eighth name and no duplicate either. A `≥` on either side would let a
base be counted twice, or a name be invented, while the total still agreed.

**Disjointness is in `Prop` (`List.Mem`), not in `Bool` (`List.contains`), and that
is a correction.** The previous statement was
`runNames.all (fun n => !runThenTailNames.contains n) = true` and its comment claimed
`[propext, Quot.sound]`-only. **That claim was false** (measured 2026-12-02 under Lean
4.36.0): it reports `[propext, Classical.choice, Quot.sound]`, and the leak is in the
*statement*, not the proof — even `def T := (["b32"] : List String).contains "bit" =
false` carries `Classical.choice`. The cause is `String`'s `BEq`: it is not
`String.decEq`, it is built from `Std.LinearOrderPackage` whose `le_total` is
classical (`#print axioms String.instLinearOrderPackage` → `[propext, Classical.choice,
Quot.sound]`). No proof of a `contains`-shaped statement can avoid it, and
`List.contains_eq_mem` — the only bridge from the `Bool` form to the `Prop` one — needs
the same classical `LawfulBEq`.

The `Prop` form is therefore **strictly stronger and axiom-clean**: it states the real
claim (`∀ n ∈ runNames, n ∉ runThenTailNames`) rather than a reduction of it, and
reports `[propext, Quot.sound]`-only. Same reasoning as the `Perm` → append decision
recorded below.

**Why the coverage half is an equality and not `Perm`.** `Perm` states the same content
— the union *is* these seven, in some order — and the first draft used it. `decide`
closes it, but the result reports `[propext, Classical.choice, Quot.sound]`: `Perm` is
a dependent inductive over a list whose element equality needs a classical instance on
the way down, which is the shape this repo's `Classical.choice` trap catalogue records.
The concatenation equality has the same strength and is `[propext, Quot.sound]`-only, so
it is what ships. **Fixed cost version, stronger reading:** the order is now pinned
too, which is the same guarantee `radixInstances_radices` gives. -/
theorem allInstances_cover :
    (∀ n, n ∈ runNames → n ∉ runThenTailNames)
  ∧ runNames ++ runThenTailNames = ["bit", "quartet", "oct", "dig", "hex", "b32", "b64"] := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := cover_names_eq
    intro n hn
    rw [h1, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons,
      List.mem_nil_iff] at hn
    rw [h2]
    -- `n` is one of the five names; `Mem` then reduces to a disjunction of equalities.
    rcases hn with hb | hq | ho | hd | hh | h
    · subst hb; intro hmem
      rw [List.mem_cons, List.mem_cons] at hmem
      rcases hmem with a | b | c
      · exact absurd a (by decide)
      · exact absurd b (by decide)
      · exact List.not_mem_nil c
    · subst hq; intro hmem
      rw [List.mem_cons, List.mem_cons] at hmem
      rcases hmem with a | b | c
      · exact absurd a (by decide)
      · exact absurd b (by decide)
      · exact List.not_mem_nil c
    · subst ho; intro hmem
      rw [List.mem_cons, List.mem_cons] at hmem
      rcases hmem with a | b | c
      · exact absurd a (by decide)
      · exact absurd b (by decide)
      · exact List.not_mem_nil c
    · subst hd; intro hmem
      rw [List.mem_cons, List.mem_cons] at hmem
      rcases hmem with a | b | c
      · exact absurd a (by decide)
      · exact absurd b (by decide)
      · exact List.not_mem_nil c
    · subst hh; intro hmem
      rw [List.mem_cons, List.mem_cons] at hmem
      rcases hmem with a | b | c
      · exact absurd a (by decide)
      · exact absurd b (by decide)
      · exact List.not_mem_nil c
    · exact h.elim
  · unfold runNames runThenTailNames runInstances runThenTailInstances
    decide

end BaseN.RunInstances
