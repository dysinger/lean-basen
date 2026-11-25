/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-
# The `Run` instances — one source, five bases (this session)

`Run α` (in `BaseN.Common`) is the uniform recursion value: `elem` + the
`ConsumesByte` productivity witness, with the three interpretations `decodeFull` /
`encode` / `rel` inherited, never re-defined. Writing the value down for each base
is what makes `Run.decodeFull r n s` **one call shape** for every base — the
property `basen-uniform-leaf-api` (archived) left implicit.

This module is the enumeration that makes "every base has a `Run`" a **build
failure** rather than a docstring claim, mirroring `radixInstances`
(`BaseN/RadixTie.lean`): one list, a `length` law, and a membership law naming
each member by the *value* it holds.

## Scope: five, not seven — and that is the honest count

`runInstances` enumerates the **five fixed-width bases** (`2`, `4`, `8`, `10`, `16`),
whose element type is `UInt8`. It is **not** an enumeration of all seven bases, and
it does not claim to be:

* **Base32 and Base64 have no `Run` value yet.** Their composed `Run (List UInt8)`
  (a full-block run + the `≤ 1` terminal tail, with an equality to the committed
  `decodeFullB32`/`decodeFullB64`) is part 2 of the same change and lands
  separately. Inventing a `b32Run`/`b64Run` here — or asserting a length of seven
  over a list of five — would be the exact defect this file exists to prevent: a
  completeness claim that fails silently.
* When those two land, **this file gains two entries and the two literals below
  change**, and everything else about the shape stays as it is.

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

namespace BaseN.RunInstances

open BaseN.Common

/-- One named `Run` value, with its element type existentially bound so that values
over different element types can share a list. -/
abbrev NamedRun : Type 1 := String × (Sigma fun α => Run α)

/-- **The `Run` values this package carries: one source.**

The five fixed-width bases, in radix order. Base32/Base64 are absent by
construction, not by omission — see the module docstring: they have no `Run` value
until part 2 of this change lands, and this list states the count it actually
holds. -/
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

end BaseN.RunInstances
