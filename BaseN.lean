/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-
# BaseN

The base-`N` encoding/decoding package: one verified package covering base 2, 4,
8, 10, 16, 32, and 64, each re-expressed as a `codec` `Codec` value over the
`satisfy`/`count`/`iso` primitives plus the productive repetition layer —
decoded and encoded by the single `Codec.decode`/`Codec.encode` operations,
"only the codec changes."

Each base is a `Codec` value (fixed-width `Codec UInt8`, padded a full-block
repetition + terminal-tail composition `iso`-ed to `B32`/`B64`), decoded/encoded by
the *uniform* `Codec` operations:

  * `Codec.decodeFull hexElem hexConsumesByte n s` / `encodeHex bs`
  * `decodeFullB64 s` / `encodeB64 bs` / `decodeFullB32 s` / `encodeB32 bs`

There is **no** `Base` enum and **no** `encode (b : Base)` / `decode (b : Base)`
facade: the radix lives in the value the caller already holds, never on a
dispatch index.  The value type is `List UInt8` (the whole byte list); `B32`/`B64`
is the canonical block/tail spine used only to specify the full-block +
terminal-tail split, and rejection is a `decodeFullB64`/`decodeFullB32 = none`
inequation over the composition.

**`BaseN.Radix` adds a radix-parameterised *numeral* helper, and that is not a
`Codec`-level dispatch.**  Its `digitVal`/`toNat`/`ofNat` take the radix as an
explicit `Nat` argument, so the radix *is* a parameter there — but it is one rung
**above** the per-base `Codec` values: nothing in this package gains a
`Codec.decode (b : Base)`-shaped entry point, no existing `Codec` value changes,
and the per-base `digitVal`/`toNat` pair is a conversion between *numerals and
numbers* rather than a decoder.  The sentence above is about the **decoding
surface**, and that surface still has no dispatch index; `numeralIso` at each
radix is enumerated from one list in `BaseN.RadixTie.radixInstances` precisely so
the parameterisation is visible and finite rather than an unenumerated index.

**Two predicates over a numeral's spelling, and a strict reader that uses the second.**
`BaseN.RadixCodec` carries `isCanonical`, `isDigitsOnly` and `numeralText`.

* `isCanonical b ds := trimFor b ds = some ds` — the quotient's **image**: `ds` is
already the canonical representative, a fixed point of the normaliser.
* `isDigitsOnly b ds` — `isCanonical` **and** no blank byte: canonical, and spelled
from the alphabet only. `isDigitsOnly_implies_isCanonical` is the one-directional
relation between them.
* `numeralText b ds` — the number, or `none`. Contract: `numeralText b ds = some n ↔
isDigitsOnly b ds = true ∧ toNat b ds = some n`.

**The fork, stated plainly rather than ranked.** The quotient **absorbs** leading
zeros and leading blanks: `trimFor 10 "007"` and `trimFor 10 "  7"` both reach
`some [0x37]`. So `"007"` and `"  7"` are *variations that reach* the canonical form,
not canonical forms themselves — `isCanonical 10 "007" = false` and
`isCanonical 10 " 7" = false`, because neither is a fixed point. The strict reader
accepts **neither**. `"007"` because it is not the representative, `" 7"` because it
is not the representative *and* because it carries a blank.

**Neither predicate is "stricter" than the other — they are different predicates**
answering different questions, which is why they have different names. `basen`'s
quotient says `"  7"` denotes `7` (leading whitespace is information-free variation,
and `trimFor` proves it); a wire format's grammar says a blank is not a digit. Both are
right about what they are asked. `numeralText` takes `isDigitsOnly` because that is
the conservative default a text parser wants, and a consumer that needs the lax
reading calls `toNat` — the fold is **unchanged**, so nothing that used to accept
`"007"` stopped.

**`toNat` is not overridden, and that is deliberate.** Folding the reader and the fold
into one function would make the lax path reject input it must accept; the reader is
added beside it.

  * `BaseN.Base2`  — one bit per `0`/`1` char, 8 chars per byte, MSB-first
  * `BaseN.Base4`  — one quartet per `0`-`3` char, 4 chars per byte
  * `BaseN.Base8`  — octal, 3 digits per byte (RFC-adjacent, no padding)
  * `BaseN.Base10` — decimal digit math, byte-oriented, no sign
  * `BaseN.Base16` — hex, `0-9A-F`, uppercase, no padding (RFC 4648 §8)
  * `BaseN.Base32` — `A-Z2-7`, `=` padding (RFC 4648 §6)
  * `BaseN.Base64` — `A-Za-z0-9+/`, `=` padding (RFC 4648 §4)

**All seven bases carry a named whole-input value, in one of two shapes — and the
shape is chosen by the base, not by taste.** `Run α` (`BaseN.Common`) bundles an
element and its `ConsumesByte` witness; `Run.decodeFull r n s` is the call. The five
fixed-width bases each carry one: `BaseN.Base2.bitRun`, `BaseN.Base4.quartetRun`,
`BaseN.Base8.octRun`, `BaseN.Base10.digRun`, `BaseN.Base16.hexRun` — each a one-line
record over an `elem` and a witness that base already proved, so no `Run` value adds
a proof.

The padded pair carries the package's **second** shape, `RunThenTail`
(`BaseN.Common`): a full-block element + witness, a terminal tail + witness, and the
tail's arity bound, with `RunThenTail.decodeFull` the block-run-plus-tail
composition. The two values are `BaseN.Base32.b32ThenTail` and
`BaseN.Base64.b64ThenTail`.

**Why the padded pair is not a `Run` — the codomain, and it is a fact about the
types.** `Run.decodeFull` is `Codec.decodeFull r.elem r.step`, whose codomain is
`Option (List α)`; for `α = List UInt8` that is **`Option (List (List UInt8))`**, a
list of blocks, while every base in this package decodes whole input to
`Option (List UInt8)`. No spelling of the call fixes that, and a structure *extending*
`Run` inherits the projection unchanged. `RunThenTail.decodeFull` gives
`Option (List UInt8)` because the composition is its definition.

**Two earlier revisions of this paragraph were wrong, in two different directions,
and both are recorded because each was caught by a command.** The first gave "they
keep their own `decodeFullB32`/`B64` entries" — which is no longer true. The second
gave "different shape" as the reason, which a `#check` refutes:
`decodeFullB64 : {n : Nat} → Bytes n → Option (List UInt8)` and the tail of
`Run.decodeFull r n s` have the *same* argument shape. The difference is the
**codomain** of the whole-input decoder, stated above.

**The padded pair's entry is the committed decoder, not a twin.**
`b32ThenTail_decodeFull` and `b64ThenTail_decodeFull` prove `RunThenTail.decodeFull
b32ThenTail s = decodeFullB32 s` and its base64 twin — both by `rfl`, because the
composition is the definition on both sides — so a consumer holding the value is
reading the very function every rejection law in those modules is stated over.

**Every base is enumerated, in two asserted lists.** `BaseN.RunInstances.runInstances`
(five, `Run`), `BaseN.RunInstances.runThenTailInstances` (two, `RunThenTail`), each
with `_names`, `_length` and `_members`; and `allInstances_cover` asserts the two
name lists are **disjoint** and together are exactly the seven. So a base added
without a value, a value dropped, or a base counted in both lists all fail the build
rather than shortening an enumeration silently.

Every law is **inside the discipline** — `[propext, Quot.sound]`, `[propext]`-only,
or axiom-free — and **none** depends on `Classical.choice` or `sorry`. (An earlier
revision of this paragraph said "every law is `[propext, Quot.sound]`-only", which is
truer of the block laws than of the whole file: `Axioms.lean`'s header records the
three-way footprint split, and any axiom-free or `[propext]`-only law — the numeral
layer has such laws — contradicts the blanket form. `GC-N2`.) There is no
`BaseN.Bridge`, no strict per-format parser triple, and no bespoke per-base facade.
-/

import BaseN.Base2
import BaseN.Base4
import BaseN.Base8
import BaseN.Base10
import BaseN.Base16
import BaseN.Base32
import BaseN.Base64
import BaseN.Radix
import BaseN.RadixAlphabets
import BaseN.RadixCodec
import BaseN.RadixTie
import BaseN.RunInstances
import BaseN.Varint
