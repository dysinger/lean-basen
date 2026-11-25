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
`Run` + terminal-tail composition `iso`-ed to `B32`/`B64`), decoded/encoded by the
*uniform* `Codec` operations:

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

  * `BaseN.Base2`  — one bit per `0`/`1` char, 8 chars per byte, MSB-first
  * `BaseN.Base4`  — one quartet per `0`-`3` char, 4 chars per byte
  * `BaseN.Base8`  — octal, 3 digits per byte (RFC-adjacent, no padding)
  * `BaseN.Base10` — decimal digit math, byte-oriented, no sign
  * `BaseN.Base16` — hex, `0-9A-F`, uppercase, no padding (RFC 4648 §8)
  * `BaseN.Base32` — `A-Z2-7`, `=` padding (RFC 4648 §6)
  * `BaseN.Base64` — `A-Za-z0-9+/`, `=` padding (RFC 4648 §4)

**The five fixed-width bases each carry a `Run` value, so the whole-input call is
one shape.** `Run α` (`BaseN.Common`) is the value, `Run.decodeFull` is the call, and
the five values are `BaseN.Base2.bitRun`, `BaseN.Base4.quartetRun`,
`BaseN.Base8.octRun`, `BaseN.Base10.digRun` and `BaseN.Base16.hexRun` — each a
one-line record over an `elem` and a `ConsumesByte` witness that base already
proved, so no `Run` value adds a proof.  `Run.decodeFull r n s` has the same
argument shape for all five (`{α : Type} → Run α → {n : Nat} → Bytes n →
Option (List α)`).  The enumeration is `BaseN.RunInstances.runInstances`, asserted
by `runInstances_names`, `runInstances_length` and `runInstances_members`, so a
sixth-base addition or a dropped value fails the build rather than shortening the
list silently.

**That is five bases, not seven, and the sentence says five on purpose.**
Base32/Base64 have no `Run` value: their element is `Codec (List UInt8)` and their
whole-input decoder is a *composition* of a full-block run and a `≤ 1` terminal tail,
which `Run α` describes only half of.  They keep their own `decodeFullB32` /
`decodeFullB64` entries until that composition lands as a `Run` with an equality law.

**The reason those two are outside the uniform entry is that they take no `Run`, not
that their signatures differ.**  `decodeFullB64 : {n : Nat} → Bytes n →
Option (List UInt8)` and the tail of `Run.decodeFull r n s` have the *same* argument
shape; what the padded pair lacks is a value to pass.  An earlier revision gave
"different shape" as the reason, which a `#check` refutes — the honest ground is that
`runInstances` could not be homogeneous if it held both `UInt8`- and
`List UInt8`-elemented values while the padded pair's decoder is not the inherited
`Run.decodeFull` at all.

Every law is `[propext, Quot.sound]`-only.  There is no `BaseN.Bridge`, no
strict per-format parser triple, and no bespoke per-base facade.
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
