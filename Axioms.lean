/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

import BaseN
import Codec
import Lean.Elab.Command

/-!
# Axiom gate (`lake build`-enforced)

Every public law of this package must be provable from Lean's kernel plus
**only** `propext` and `Quot.sound` — never `Classical.choice`, never `sorryAx`,
never `native_decide`.  That discipline is a standing invariant of the whole
`codec` ecosystem, and it has already been violated once by accident (a
`Classical.choice` leak through `omega`/`simp` on a list-length contradiction —
see the task ledger's 4.3 note).

This file turns that invariant into a **build failure**: each `#guard_msgs`
below pins the *exact* diagnostic text of `#print axioms`, so any axiom that
appears or disappears changes the message and trips the guard.

A `Classical.choice` regression therefore cannot land silently.  If you add a
law, add it here too — an un-gated law is not protected.

**Coverage is complete and now *enforced*:** every public `theorem` of
`Base2`/`Base4`/`Base8`/`Base10`/`Base16`/`Base32`/`Base64`/`Common` is either
pinned by a `#guard_msgs` below or recorded in `generatedAuxAllowlist` with a reason.
(The audit that prompted this found 91 of 404, i.e. 22.5% — the gap was real and took
two sessions to close.)

**The counts, stated correctly, and now *bound*.** An earlier version of this
paragraph over-counted by conflating two namespaces; a later one said
`440 / 437 / 483` and had rotted a full regeneration behind. The *reason* it could rot
is worth keeping, because the first two attempts at a fix both missed it:

* the header `run_cmd` asserted the *table* further down and never read this paragraph;
* the sentence claiming the paragraph "cannot be stale" was **itself unbound**, and
  went 189 theorems out of date beside a green gate that compared a literal `673`
  against a computed value and never looked at these words.

So every number below is now checked against the environment by `headerNumbers`, as
three separate claims: the pin total, its `BaseN`/`Codec` split, and the footprint
distribution's three-way split. If this paragraph drifts, the build names the figure.

The file carries **717 pins**: **714** are `BaseN.*` laws and **3** are `Codec.*`
(`roundtrip`, `bidir`, `decode_spec`) — the *dependency's* laws, pinned for discipline
and outside this repo's own universe. `publicTheorems` walks only `BaseN`, so the
gate's own universe is **768 = 714 + 54 allowlisted**. The 711 `BaseN` pinned
footprints are 573 `[propext, Quot.sound]`, 92 `[propext]`-only and 49 axiom-free
(573 + 92 + 49 = 714), and all 3 `Codec.*` pins are `[propext, Quot.sound]`.
`Classical.choice` appears nowhere. (`gatedNames` entries that report no axioms are
**not** the same count as "axiom-free blocks" — a `gatedNames` entry can carry several
blocks, and an allowlisted name carries none — so "axiom-free blocks" and "axiom-free
gated names" are two counts, not one. An earlier revision stated both as figures
("seven of the 30 new entries"); neither is derivable from the tree and the numbers
were stale, so the *distinction* is kept and the figures are removed — a count no
command reproduces reads as measured and is not, `GC-N3`, design D4.)

The 22 theorems added by §4 are the base32 §3.5 family: the 2/3/4-byte pad-bit
lemmas, their block-level rejections, and the three whole-input rejections plus
the general `decodeFullB32_reject_of_pad_and_tail` they are instances of.  **Gate
coverage is not §3.5 coverage** — the gate says a law's *logic* is clean; that the
*behaviour* is canonical is what §4's theorems now pin, and before §4 three of the
four non-canonical tail shapes had neither.

Adding a law therefore means adding its gate. It is **721** `#print axioms` blocks
today against **714** `gatedNames` entries, and the **seven** extras decompose by
cause: **3** are the `Codec.*` laws, which are outside this gate's namespace, and
**4** are the compiler-emitted `eq_def` theorems for `digitTail`, `isDigits`, `strip`
and `varintPass`, which need a block for the *footprint* **and** an allowlist entry
for the *partition* — so neither registry substitutes for the other.

**`varintRun.eq_def` and `natGroups.eq_def` are in the allowlist but carry no block**,
and that is not an omission: both are in `generatedAuxAllowlist`, so `partition`
accounts for them, and `#print axioms` on them would restate a fact the allowlist
already records. An earlier revision of this paragraph named them among the extras
and said "six", which neither the count (7) nor the block census (4 in-namespace)
supported. Do not re-add them by counting allowlist entries against blocks: the two
registries have different jobs and different sizes. -/

/-- info: 'Codec.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Codec.roundtrip

/-- info: 'Codec.bidir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Codec.bidir

/-- info: 'Codec.decode_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Codec.decode_spec

/-- info: 'BaseN.Base10.decode_encode_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.decode_encode_inverse

/-- info: 'BaseN.Base10.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.encode_injective

/-- info: 'BaseN.Base10.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.roundtrip

/-- info: 'BaseN.Base16.upperByte_of_hexDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.upperByte_of_hexDigit
/-- info: 'BaseN.Base16.upperBytes_of_encodeHex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.upperBytes_of_encodeHex
/-- info: 'BaseN.Base16.decode_encode_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decode_encode_inverse

/-- info: 'BaseN.Base16.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.encode_injective

/-- info: 'BaseN.Base16.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.roundtrip

/-- info: 'BaseN.Base2.decode_encode_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.decode_encode_inverse

/-- info: 'BaseN.Base2.encodeBit_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.encodeBit_canonical

/-- info: 'BaseN.Base2.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.encode_injective

/-- info: 'BaseN.Base2.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.roundtrip

/-- info: 'BaseN.Base32.decodeB32Fold_lowercase_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeB32Fold_lowercase_eq
/-- info: 'BaseN.Base32.decodeB32Fold_of_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeB32Fold_of_fixed
/-- info: 'BaseN.Base32.strict_rejects_lowercase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.strict_rejects_lowercase
/-- info: 'BaseN.Base32.decodeFullB32_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_conv

/-- info: 'BaseN.Base32.decodeFullB32_reject_MYAAAA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_MYAAAA

/-- info: 'BaseN.Base32.decodeFullB32_reject_bad_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_bad_length

/-- info: 'BaseN.Base32.decodeFullB32_reject_first_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_first_invalid

/-- info: 'BaseN.Base32.decodeFullB32_reject_invalid_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_invalid_char

/-- info: 'BaseN.Base32.decodeFullB32_reject_pad_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_pad_first

/-- info: 'BaseN.Base32.decodeFullB32_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_roundtrip

/-- info: 'BaseN.Base32.encodeB32_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32_canonical

/-- info: 'BaseN.Base32.encodeB32_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32_injective

/-- info: 'BaseN.Base4.decode_encode_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.decode_encode_inverse

/-- info: 'BaseN.Base4.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.encode_injective

/-- info: 'BaseN.Base4.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.roundtrip

/-- info: 'BaseN.Base64.decodeFullB64_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_conv

/-- info: 'BaseN.Base64.decodeFullB64_reject_ZgAAAA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_ZgAAAA

/-- info: 'BaseN.Base64.decodeFullB64_reject_bad_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_bad_length

/-- info: 'BaseN.Base64.decodeFullB64_reject_first_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_first_invalid

/-- info: 'BaseN.Base64.decodeFullB64_reject_invalid_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_invalid_char

/-- info: 'BaseN.Base64.decodeFullB64_reject_pad_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_pad_first

/-- info: 'BaseN.Base64.decodeFullB64_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_roundtrip

/-- info: 'BaseN.Base64.encodeB64_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64_canonical

/-- info: 'BaseN.Base64.encodeB64_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64_injective

/-- info: 'BaseN.Base8.decode_encode_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.decode_encode_inverse

/-- info: 'BaseN.Base8.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.encode_injective

/-- info: 'BaseN.Base8.roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.roundtrip

/-! ## Totality + spec-form injectivity (task 6.2)

`encode{X}_ne_none` is the encoder totality the spec's `Option`-equality
injectivity law rests on; `encode{X}_injective_eq` is that law itself
(`encode{X} v = encode{X} v' -> v = v'`), together with the totality bounds the
padded bases' proofs go through. All `[propext, Quot.sound]`-only. -/

/-- info: 'BaseN.Base2.encodeBit_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.encodeBit_ne_none

/-- info: 'BaseN.Base2.bitElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitElem_encode_ne_none

/-- info: 'BaseN.Base2.encodeBit_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.encodeBit_injective_eq

/-- info: 'BaseN.Base4.encodeQuartet_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.encodeQuartet_ne_none

/-- info: 'BaseN.Base4.encodeQuartet_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.encodeQuartet_injective_eq

/-- info: 'BaseN.Base8.encodeOct_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.encodeOct_ne_none

/-- info: 'BaseN.Base8.encodeOct_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.encodeOct_injective_eq

/-- info: 'BaseN.Base10.encodeDig_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.encodeDig_ne_none

/-- info: 'BaseN.Base10.encodeDig_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.encodeDig_injective_eq

/-- info: 'BaseN.Base16.encodeHex_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.encodeHex_ne_none

/-- info: 'BaseN.Base16.encodeHex_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.encodeHex_injective_eq

/-- info: 'BaseN.Base32.b32BlockUnapply_chars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockUnapply_chars

/-- info: 'BaseN.Base32.b32BlockUnapply_len5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockUnapply_len5

/-- info: 'BaseN.Base32.b32TailUnapply_len14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailUnapply_len14

/-- info: 'BaseN.Base32.b32Split_ofBytes_shape_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Split_ofBytes_shape_bounds

/-- info: 'BaseN.Base32.encodeB32_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32_ne_none

/-- info: 'BaseN.Base32.encodeB32_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32_injective_eq

/-- info: 'BaseN.Base64.b64BlockUnapply_len3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockUnapply_len3

/-- info: 'BaseN.Base64.b64TailUnapply_len12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailUnapply_len12

/-- info: 'BaseN.Base64.b64Split_ofBytes_shape_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Split_ofBytes_shape_bounds

/-- info: 'BaseN.Base64.encodeB64_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64_ne_none

/-- info: 'BaseN.Base64.encodeB64_injective_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64_injective_eq

/-- info: 'BaseN.Common.count_satisfy_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.count_satisfy_encode_ne_none

/-! ## Unique canonical inverse (task 6.3)

`decodeFullB{64,32}_char` states the "decode is the unique canonical inverse"
requirement as one proposition: `decode s = some v ↔ ∃ v', encode v' = some ⟨n,s⟩
∧ v = v'`. Pure assembly over `decodeFullB*_conv` (→) and `decodeFullB*_roundtrip`
(←). `[propext, Quot.sound]`-only. -/

/-- info: 'BaseN.Base64.decodeFullB64_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_char

/-- info: 'BaseN.Base32.decodeFullB32_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_char

/-! ## Total characterization — the in-image converse for all seven bases (task 7.1)

Task 6.3 gave the iff for the two padded bases. Task 7.1 promotes it to all
seven: each fixed-width base's `decodeFull_B{x}_char` is the same proposition
assembled over its already-proved `decode_encode_inverse` (→) and `roundtrip`
(←). `[propext, Quot.sound]`-only. -/

/-- info: 'BaseN.Base2.decodeFull_B2_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.decodeFull_B2_char

/-- info: 'BaseN.Base4.decodeFull_B4_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.decodeFull_B4_char

/-- info: 'BaseN.Base8.decodeFull_B8_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.decodeFull_B8_char

/-- info: 'BaseN.Base10.decodeFull_B10_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.decodeFull_B10_char

/-- info: 'BaseN.Base16.decodeFull_B16_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decodeFull_B16_char

/-! ## Total characterization **through the canonical type** (task 7.2)

`B64`/`B32` are the canonical block/tail spines — full blocks, then at most one
**terminal** tail, with no constructor continuing after a tail. That terminality
is the type-level content of "cannot represent trailing data".

An earlier revision withdrew the claim, saying the property is established "by
the rejection inequation, not by the type". That undersold the type: the decoder's
image is *provably* the image of `encode ∘ b*BytesOf`, so the type and the
inequation agree. `decode{B}*_char_via_type` states that agreement and
`decode{B}*_spine` records that every decoded value is a canonical flattening.

`b*BytesOf_tail1_eq` is `rfl`-true and depends on **no** axioms — the terminality
is definitional, not inherent.
-/

/-- info: 'BaseN.Base64.decodeFullB64_char_via_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_char_via_type

/-- info: 'BaseN.Base64.decodeFullB64_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_spine

/-- info: 'BaseN.Base32.decodeFullB32_char_via_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_char_via_type

/-- info: 'BaseN.Base32.decodeFullB32_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_spine

/-! ## General rejection laws (task 6.4)

Task 6.4 replaced the finite rejection vector set with the *general* law for both
padded bases: an invalid alphabet byte at **any** index, a `=` at code-word slot
0 or 1 (i.e. non-terminal padding, the `Zg==Zg==` / `MY======MY======` class), and
a byte count not divisible by the code-word width. Plus the supporting lemmas
(`*_consumed_alphabet`, `Rel_b*TailElem_pad_pos`, `decodeFullB64_block_region`)
and the arity identity `decodeFullB*_arity`. All `[propext, Quot.sound]`-only. -/

/-- info: 'BaseN.Base64.decodeFullB64_consumed_alphabet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_consumed_alphabet

/-- info: 'BaseN.Base64.decodeFullB64_reject_invalid_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_invalid_at

/-- info: 'BaseN.Base64.Rel_b64TailElem_pad_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64TailElem_pad_pos

/-- info: 'BaseN.Base64.decodeFullB64_block_region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_block_region

/-- info: 'BaseN.Base64.decodeFullB64_reject_pad_at_low_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_pad_at_low_slot

/-- info: 'BaseN.Base64.decodeFullB64_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_arity

/-- info: 'BaseN.Base64.decodeFullB64_reject_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_arity

/-- info: 'BaseN.Base32.decodeFullB32_consumed_alphabet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_consumed_alphabet

/-- info: 'BaseN.Base32.decodeFullB32_reject_invalid_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_invalid_at

/-- info: 'BaseN.Base32.Rel_b32TailElem_pad_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32TailElem_pad_pos

/-- info: 'BaseN.Base32.decodeFullB32_reject_pad_at_low_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_pad_at_low_slot

/-- info: 'BaseN.Base32.decodeFullB32_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_arity

/-- info: 'BaseN.Base32.decodeFullB32_reject_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_arity

/-! ## RFC 4648 §8 — Base16 case-insensitivity (task 7.3)

The information-free variation is a length-preserving ASCII case fold applied **outside**
the strict decoder: `BaseN.Common.upperBytes` over the concrete syntax, folded **up** so
the canonical uppercase encoding is a fixed point, composed as
`decodeHexFold s := Run.decodeFull hexRun (upperBytes s)`. There is **no quotient type in
this base** — the case tier that built one (`foldByte`/`foldList`, the `Normal (List UInt8)
foldList` object) was deleted by `basen-uppercase-prepass`, and what replaced it is a
`Codec.Normalizer (Codec.Bytes n) upperBytes` (`Common.upperNormalizer`) supplying the
mechanism, not an object. The block `Iso` stays an ordinary `Iso` and `Iso.law` is
untouched — because the pre-pass never enters it.

**This paragraph is not read by `headerNumbers`**, which binds the *module docstring* only
(`Axioms.lean`'s own scope sentence says so). It named the deleted `foldList` as the
quotient's definition until `basen-varint-radix` §10.6 — a stale sentence beside a green
gate, of exactly the class the §8.5 binding was written to catch and could not, because
it is one paragraph below the region the binding reads. -/





/-- info: 'BaseN.Base16.decodeHexFold_lowercase_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decodeHexFold_lowercase_eq

/-- info: 'BaseN.Base16.decodeHexFold_of_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decodeHexFold_of_fixed

/-! ## Split-reassembly laws (pre-archive audit §6.6)

`b64Split_shape` / `b32Split_shape` state that splitting a byte list into full
blocks plus a terminal tail reassembles it. An audit found them referenced only
by their own declarations — dead by accident (nothing yet consumes them), not by
design. They are the natural load-bearing laws for any future split-level
argument, so they are gated here rather than deleted: gating is what makes them
count, and deleting a true theorem to satisfy a lint is the worse trade. -/

/-- info: 'BaseN.Base64.b64Split_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Split_shape

/-- info: 'BaseN.Base32.b32Split_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Split_shape

/-- info: 'BaseN.Base64.b64BlockUnapply_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockUnapply_one

/-- info: 'BaseN.Base64.b64BlockUnapply_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockUnapply_two

/-! ## RFC 4648 §3.5 non-canonical pad bits, at the block level (§6.2)

`b64BlockApply_b64Zh_chars` is the §3.5 check stated where the RFC puts it: on
the block decoder, whose whole definition is the re-encode equality. It is the
step that makes `Zh==` unrepresentable. `b64TailApply_b64Zh_chars` lifts it to
the tail element, and `not_rel_b64TailElem_of_apply_none` is the bridge from a
block-level `none` to the tail element's relation. -/

/-- info: 'BaseN.Base64.b64BlockApply_b64Zh_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockApply_b64Zh_chars

/-- info: 'BaseN.Base64.b64TailApply_b64Zh_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailApply_b64Zh_chars

/-- info: 'BaseN.Base64.not_rel_b64TailElem_of_apply_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.not_rel_b64TailElem_of_apply_none

/-! ## RFC 4648 §3.5 non-canonical pad bits, the `MZ======` vector (§6.3b)

The base32 twin of the block above. `b32BlockApply_b32Mz_chars` rejects the
`MZ======` character block at the re-encode guard (`MZ` lenient-decodes to
`0x66`, whose canonical encoding is `MY======`), `b32TailApply_b32Mz_chars`
lifts that to the tail element, and `not_rel_b32TailElem_of_apply_none` is the
block-to-relation bridge. `decodeFullB32_reject_MZ` is the whole-input theorem:
the thing commit `3dfc249` claimed in a message with no theorem behind it. -/

/-- info: 'BaseN.Base32.b32BlockApply_b32Mz_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockApply_b32Mz_chars

/-- info: 'BaseN.Base32.b32TailApply_b32Mz_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailApply_b32Mz_chars

/-- info: 'BaseN.Base32.not_rel_b32TailElem_of_apply_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.not_rel_b32TailElem_of_apply_none

/-- info: 'BaseN.Base32.decodeFullB32_reject_MZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_MZ

/-! ## RFC 4648 §3.5 non-canonical pad bits, whole-input (§6.2)

The base64 half of the same family.  The block-level halves and the
block-to-relation bridge are gated above; these are the **whole-input lifts** —
that `decodeFullB64` itself says `none` for the two non-canonical pad-bit
vectors, which is what commit `9d5074e` claimed in a message while `b64Zh` and
`b64Zm9` were orphaned definitions with no theorem behind them (ledger §6.2 /
§6.3a). -/

/-- info: 'BaseN.Base64.b64Zm9_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base64.b64Zm9_chars

/-- info: 'BaseN.Base64.b64BlockApply_b64Zm9_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockApply_b64Zm9_chars

/-- info: 'BaseN.Base64.b64TailApply_b64Zm9_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailApply_b64Zm9_chars

/-- info: 'BaseN.Base64.decodeFullB64_reject_b64Zh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_b64Zh

/-- info: 'BaseN.Base64.decodeFullB64_reject_b64Zm9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_reject_b64Zm9

/-! ## Complete coverage: every remaining public law (ledger §6.4)

The audit found this gate covered 91 of 404 theorems (22.5%), and the file's own
docstring says "an un-gated law is not protected" — so by its own standard 77.5%
were unprotected.  The blocks below close that gap: **every** public `theorem`
in every `BaseN` module is now pinned.

This was verified to be a *pure gating* task before writing any of it: all 315
trees were `#print axioms`'d in one probe first, and all came back clean —
272 `[propext, Quot.sound]`, 32 `[propext]`, 11 axiom-free, **zero**
`Classical.choice` and zero `sorryAx`.  So no proof needed repair; the gap was
coverage, not discipline.  That distinction is worth stating because it is the
opposite of what the same probe would have shown if a leak had landed un-gated —
which is exactly the failure mode this block exists to make impossible. -/

/- Every `Common` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Common.Productive_iso' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Productive_iso
/-- info: 'BaseN.Common.Productive_seq_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Productive_seq_left
/-- info: 'BaseN.Common.Productive_count_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Productive_count_succ
/-- info: 'BaseN.Common.Productive_satisfy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Productive_satisfy
/-- info: 'BaseN.Common.Productive_count_satisfy_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Productive_count_satisfy_succ
/-- info: 'BaseN.Common.Unambiguous_satisfy' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Unambiguous_satisfy
/-- info: 'BaseN.Common.Functional_satisfy' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Functional_satisfy
/-- info: 'BaseN.Common.Functional_count_satisfy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Functional_count_satisfy
/-- info: 'BaseN.Common.Functional_iso' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Functional_iso
/-- info: 'BaseN.Common.Rel_count_satisfy_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Rel_count_satisfy_len
/-- info: 'BaseN.Common.Rel_count_satisfy_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Rel_count_satisfy_forall
/-- info: 'BaseN.Common.Rel_count_satisfy_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Rel_count_satisfy_length
/-- info: 'BaseN.Common.Rel_count_satisfy_ofFn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.Rel_count_satisfy_ofFn
/-- info: 'BaseN.Common.relRepeat_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.relRepeat_forall
/-- info: 'BaseN.Common.relRepeat_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.relRepeat_functional
/-- info: 'BaseN.Common.encodeRepeat_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.encodeRepeat_of_rel
/-- info: 'BaseN.Common.count_satisfy_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.count_satisfy_unambiguous
/-- info: 'BaseN.Common.Unambiguous_iso' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.Unambiguous_iso
/-- info: 'BaseN.Common.consumesByte_count_satisfy_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.consumesByte_count_satisfy_succ
/-- info: 'BaseN.Common.bdrop_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.bdrop_concat
/-- info: 'BaseN.Common.concat_eq_drop_prepend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.concat_eq_drop_prepend
/-- info: 'BaseN.Common.decodeRepeat_prefix_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.decodeRepeat_prefix_concat
/-- info: 'BaseN.Common.head?_eq_some_of_mem_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.head?_eq_some_of_mem_eq
/-- info: 'BaseN.Common.nat_lt_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.nat_lt_four
/-- info: 'BaseN.Common.decodeRepeat_nil_mem_eq_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.decodeRepeat_nil_mem_eq_id
/-- info: 'BaseN.Common.relRepeat_block_len' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.relRepeat_block_len
/-- info: 'BaseN.Common.encode_satisfy_ne_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.encode_satisfy_ne_none
/-- info: 'BaseN.Common.encode_seq_ne_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Common.encode_seq_ne_none

/- Every `Base2` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base2.bitVal_valToBit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitVal_valToBit
/-- info: 'BaseN.Base2.valToBit_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.valToBit_valid
/-- info: 'BaseN.Base2.valToBit_lt_256' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base2.valToBit_lt_256
/-- info: 'BaseN.Base2.bitValid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base2.bitValid_of_decide
/-- info: 'BaseN.Base2.valToBit_bitVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.valToBit_bitVal_of_valid
/-- info: 'BaseN.Base2.bitAt_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitAt_le_one
/-- info: 'BaseN.Base2.bitsVal_bitsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitsVal_bitsOf
/-- info: 'BaseN.Base2.bits_decompose_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bits_decompose_unique
/-- info: 'BaseN.Base2.bitVal_toByte_valToBit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitVal_toByte_valToBit
/-- info: 'BaseN.Base2.bitDigit_valid_of_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitDigit_valid_of_byte
/-- info: 'BaseN.Base2.bitBlockApply_unapply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitBlockApply_unapply
/-- info: 'BaseN.Base2.bitBlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitBlockIso_law
/-- info: 'BaseN.Base2.bitConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitConsumesByte
/-- info: 'BaseN.Base2.bitElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitElem_unambiguous
/-- info: 'BaseN.Base2.Rel_bitElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.Rel_bitElem_len
/-- info: 'BaseN.Base2.relBit_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.relBit_unambiguous
/-- info: 'BaseN.Base2.bitDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitDecodeFull_unambiguous
/-- info: 'BaseN.Base2.bitElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitElem_functional
/-- info: 'BaseN.Base2.Rel_bitElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.Rel_bitElem_canonical
/-- info: 'BaseN.Base2.bitBlockUnapply_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.bitBlockUnapply_digits
/-- info: 'BaseN.Base2.decodeFull_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.decodeFull_canonical
/-- info: 'BaseN.Base2.rejects_invalid_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.rejects_invalid_byte
/-- info: 'BaseN.Base2.rejects_single_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base2.rejects_single_char

/- Every `Base4` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base4.quartetVal_valToQuartet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetVal_valToQuartet
/-- info: 'BaseN.Base4.valToQuartet_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.valToQuartet_valid
/-- info: 'BaseN.Base4.valToQuartet_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.valToQuartet_lt_256
/-- info: 'BaseN.Base4.quartetValid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetValid_of_decide
/-- info: 'BaseN.Base4.valToQuartet_quartetVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.valToQuartet_quartetVal_of_valid
/-- info: 'BaseN.Base4.quartetAt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetAt_le
/-- info: 'BaseN.Base4.quartetsVal_quartetsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetsVal_quartetsOf
/-- info: 'BaseN.Base4.quartets_decompose_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartets_decompose_unique
/-- info: 'BaseN.Base4.quartetVal_toByte_valToQuartet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetVal_toByte_valToQuartet
/-- info: 'BaseN.Base4.quartetDigit_valid_of_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetDigit_valid_of_byte
/-- info: 'BaseN.Base4.quartetBlockApply_unapply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetBlockApply_unapply
/-- info: 'BaseN.Base4.quartetBlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetBlockIso_law
/-- info: 'BaseN.Base4.quartetConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetConsumesByte
/-- info: 'BaseN.Base4.quartetElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetElem_unambiguous
/-- info: 'BaseN.Base4.Rel_quartetElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.Rel_quartetElem_len
/-- info: 'BaseN.Base4.relQuartet_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.relQuartet_unambiguous
/-- info: 'BaseN.Base4.quartetDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetDecodeFull_unambiguous
/-- info: 'BaseN.Base4.quartetElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetElem_functional
/-- info: 'BaseN.Base4.Rel_quartetElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.Rel_quartetElem_canonical
/-- info: 'BaseN.Base4.encodeQuartet_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.encodeQuartet_canonical
/-- info: 'BaseN.Base4.quartetBlockUnapply_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetBlockUnapply_digits
/-- info: 'BaseN.Base4.quartetElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.quartetElem_encode_ne_none
/-- info: 'BaseN.Base4.decodeFull_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.decodeFull_canonical
/-- info: 'BaseN.Base4.rejects_invalid_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.rejects_invalid_byte
/-- info: 'BaseN.Base4.rejects_single_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base4.rejects_single_char

/- Every `Base8` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base8.octToVal_valToOct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octToVal_valToOct
/-- info: 'BaseN.Base8.valToOct_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.valToOct_valid
/-- info: 'BaseN.Base8.valToOct_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.valToOct_lt_256
/-- info: 'BaseN.Base8.octValid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base8.octValid_of_decide
/-- info: 'BaseN.Base8.valToOct_octToVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.valToOct_octToVal_of_valid
/-- info: 'BaseN.Base8.oct_sum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.oct_sum_eq
/-- info: 'BaseN.Base8.oct_decompose_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.oct_decompose_unique
/-- info: 'BaseN.Base8.octDigit_valid_of_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octDigit_valid_of_byte
/-- info: 'BaseN.Base8.octToVal_ofNat_valToOct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octToVal_ofNat_valToOct
/-- info: 'BaseN.Base8.octBlockApply_unapply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octBlockApply_unapply
/-- info: 'BaseN.Base8.octBlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octBlockIso_law
/-- info: 'BaseN.Base8.octConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octConsumesByte
/-- info: 'BaseN.Base8.octElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octElem_unambiguous
/-- info: 'BaseN.Base8.Rel_octElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.Rel_octElem_len
/-- info: 'BaseN.Base8.relOct_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.relOct_unambiguous
/-- info: 'BaseN.Base8.octDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octDecodeFull_unambiguous
/-- info: 'BaseN.Base8.octElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octElem_functional
/-- info: 'BaseN.Base8.Rel_octElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.Rel_octElem_canonical
/-- info: 'BaseN.Base8.encodeOct_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.encodeOct_canonical
/-- info: 'BaseN.Base8.octBlockUnapply_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octBlockUnapply_digits
/-- info: 'BaseN.Base8.octElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.octElem_encode_ne_none
/-- info: 'BaseN.Base8.decodeFull_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.decodeFull_canonical
/-- info: 'BaseN.Base8.rejects_invalid_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.rejects_invalid_byte
/-- info: 'BaseN.Base8.rejects_single_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.rejects_single_char
/-- info: 'BaseN.Base8.rejects_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base8.rejects_overflow

/- Every `Base10` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base10.digVal_valToDig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digVal_valToDig
/-- info: 'BaseN.Base10.valToDig_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.valToDig_valid
/-- info: 'BaseN.Base10.valToDig_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.valToDig_lt_256
/-- info: 'BaseN.Base10.digValid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base10.digValid_of_decide
/-- info: 'BaseN.Base10.valToDig_digVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.valToDig_digVal_of_valid
/-- info: 'BaseN.Base10.dig_sum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.dig_sum_eq
/-- info: 'BaseN.Base10.dig_decompose_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.dig_decompose_unique
/-- info: 'BaseN.Base10.digDigit_valid_of_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digDigit_valid_of_byte
/-- info: 'BaseN.Base10.digVal_toByte_valToDig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digVal_toByte_valToDig
/-- info: 'BaseN.Base10.digBlockApply_unapply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digBlockApply_unapply
/-- info: 'BaseN.Base10.digBlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digBlockIso_law
/-- info: 'BaseN.Base10.digConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digConsumesByte
/-- info: 'BaseN.Base10.digElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digElem_unambiguous
/-- info: 'BaseN.Base10.Rel_digElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.Rel_digElem_len
/-- info: 'BaseN.Base10.relDig_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.relDig_unambiguous
/-- info: 'BaseN.Base10.digDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digDecodeFull_unambiguous
/-- info: 'BaseN.Base10.digElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digElem_functional
/-- info: 'BaseN.Base10.Rel_digElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.Rel_digElem_canonical
/-- info: 'BaseN.Base10.encodeDig_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.encodeDig_canonical
/-- info: 'BaseN.Base10.digBlockUnapply_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digBlockUnapply_digits
/-- info: 'BaseN.Base10.digElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.digElem_encode_ne_none
/-- info: 'BaseN.Base10.decodeFull_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.decodeFull_canonical
/-- info: 'BaseN.Base10.rejects_invalid_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.rejects_invalid_byte
/-- info: 'BaseN.Base10.rejects_single_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.rejects_single_char
/-- info: 'BaseN.Base10.rejects_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base10.rejects_overflow

/- Every `Base16` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base16.hexToNibble_digit' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base16.hexToNibble_digit
/-- info: 'BaseN.Base16.hexToNibble_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexToNibble_upper
/-- info: 'BaseN.Base16.hexToNibble_nibbleToHex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexToNibble_nibbleToHex
/-- info: 'BaseN.Base16.nibbleToHex_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.nibbleToHex_valid
/-- info: 'BaseN.Base16.nibbleToHex_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.nibbleToHex_lt_256
/-- info: 'BaseN.Base16.hexNibbleValid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base16.hexNibbleValid_of_decide
/-- info: 'BaseN.Base16.nibbleToHex_hexToNibble_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.nibbleToHex_hexToNibble_of_valid
/-- info: 'BaseN.Base16.hexToNibble_toByte_nibbleToHex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexToNibble_toByte_nibbleToHex
/-- info: 'BaseN.Base16.hexDigit_valid_of_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexDigit_valid_of_byte
/-- info: 'BaseN.Base16.hexBlockApply_unapply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexBlockApply_unapply
/-- info: 'BaseN.Base16.hex_decompose_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hex_decompose_unique
/-- info: 'BaseN.Base16.hexBlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexBlockIso_law
/-- info: 'BaseN.Base16.hexConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexConsumesByte
/-- info: 'BaseN.Base16.hexElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexElem_unambiguous
/-- info: 'BaseN.Base16.Rel_hexElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.Rel_hexElem_len
/-- info: 'BaseN.Base16.relHex_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.relHex_unambiguous
/-- info: 'BaseN.Base16.hexDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexDecodeFull_unambiguous
/-- info: 'BaseN.Base16.hexElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexElem_functional
/-- info: 'BaseN.Base16.Rel_hexElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.Rel_hexElem_canonical
/-- info: 'BaseN.Base16.encodeHex_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.encodeHex_canonical
/-- info: 'BaseN.Base16.hexBlockUnapply_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexBlockUnapply_digits
/-- info: 'BaseN.Base16.hexElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexElem_encode_ne_none
/-- info: 'BaseN.Base16.decodes_6F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decodes_6F
/-- info: 'BaseN.Base16.encodeHex_6F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.encodeHex_6F
/-- info: 'BaseN.Base16.decodeFull_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.decodeFull_canonical
/-- info: 'BaseN.Base16.rejects_invalid_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.rejects_invalid_byte
/-- info: 'BaseN.Base16.rejects_lowercase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.rejects_lowercase
/-- info: 'BaseN.Base16.rejects_lowercase_even_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.rejects_lowercase_even_arity
/-- info: 'BaseN.Base16.rejects_single_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.rejects_single_char
/-- info: 'BaseN.Base16.hexToNibble_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base16.hexToNibble_range

/- Every `Base32` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base32.b32ToVal_valToB32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32ToVal_valToB32
/-- info: 'BaseN.Base32.valToB32_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.valToB32_valid
/-- info: 'BaseN.Base32.valToB32_not_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.valToB32_not_pad
/-- info: 'BaseN.Base32.valToB32_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.valToB32_lt_256
/-- info: 'BaseN.Base32.byte0Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.byte0Of
/-- info: 'BaseN.Base32.byte1Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.byte1Of
/-- info: 'BaseN.Base32.byte2Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.byte2Of
/-- info: 'BaseN.Base32.byte3Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.byte3Of
/-- info: 'BaseN.Base32.byte4Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.byte4Of
/-- info: 'BaseN.Base32.b32Valid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Valid_of_decide
/-- info: 'BaseN.Base32.valToB32_b32ToVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.valToB32_b32ToVal_of_valid
/-- info: 'BaseN.Base32.b32OrPad_of_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32OrPad_of_valid
/-- info: 'BaseN.Base32.b32OrPad_pad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32OrPad_pad
/-- info: 'BaseN.Base32.b32OrPad_toByte_valToB32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32OrPad_toByte_valToB32
/-- info: 'BaseN.Base32.b32BlockUnapply_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockUnapply_total
/-- info: 'BaseN.Base32.b32BlockUnapply_len8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockUnapply_len8
/-- info: 'BaseN.Base32.b32BlockDecodeLenient_unapply_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeLenient_unapply_single
/-- info: 'BaseN.Base32.b32BlockDecodeLenient_unapply_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeLenient_unapply_pair
/-- info: 'BaseN.Base32.b32BlockDecodeLenient_unapply_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeLenient_unapply_triple
/-- info: 'BaseN.Base32.b32BlockDecodeLenient_unapply_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeLenient_unapply_quad
/-- info: 'BaseN.Base32.b32BlockDecodeLenient_unapply_quintet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeLenient_unapply_quintet
/-- info: 'BaseN.Base32.b32BlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockIso_law
/-- info: 'BaseN.Base32.b32BytesOf_ofBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BytesOf_ofBytes
/-- info: 'BaseN.Base32.b32OfBytes_bytesOf' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32OfBytes_bytesOf
/-- info: 'BaseN.Base32.b32BlockConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockConsumesByte
/-- info: 'BaseN.Base32.b32BlockElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockElem_functional
/-- info: 'BaseN.Base32.Rel_b32BlockElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32BlockElem_canonical
/-- info: 'BaseN.Base32.b32BlockElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockElem_unambiguous
/-- info: 'BaseN.Base32.Rel_b32BlockElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32BlockElem_len
/-- info: 'BaseN.Base32.relB32Block_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.relB32Block_unambiguous
/-- info: 'BaseN.Base32.b32BlockDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockDecodeFull_unambiguous
/-- info: 'BaseN.Base32.b32BlockElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockElem_encode_ne_none
/-- info: 'BaseN.Base32.b32TailIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailIso_law
/-- info: 'BaseN.Base32.b32TailElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailElem_encode_ne_none
/-- info: 'BaseN.Base32.b32TailConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailConsumesByte
/-- info: 'BaseN.Base32.b32TailElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailElem_functional
/-- info: 'BaseN.Base32.b32TailElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailElem_unambiguous
/-- info: 'BaseN.Base32.Rel_b32TailElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32TailElem_len
/-- info: 'BaseN.Base32.relB32Tail_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.relB32Tail_unambiguous
/-- info: 'BaseN.Base32.b32Mz_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32Mz_chars
/-- info: 'BaseN.Base32.b32TailDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailDecodeFull_unambiguous
/-- info: 'BaseN.Base32.decodeFullB32TailOfEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32TailOfEncode
/-- info: 'BaseN.Base32.decodeFull_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFull_cast
/-- info: 'BaseN.Base32.b32Split_ofBytes_ofBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Split_ofBytes_ofBytes
/-- info: 'BaseN.Base32.decodeFull_b32Tail_suffix_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFull_b32Tail_suffix_nil
/-- info: 'BaseN.Base32.decodeFull_b32Tail_suffix_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFull_b32Tail_suffix_cons
/-- info: 'BaseN.Base32.b32Char_pad_false' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32Char_pad_false
/-- info: 'BaseN.Base32.not_rel_b32BlockElem_of_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.not_rel_b32BlockElem_of_pad
/-- info: 'BaseN.Base32.Rel_b32BlockElem_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32BlockElem_size
/-- info: 'BaseN.Base32.Rel_b32TailElem_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32TailElem_size
/-- info: 'BaseN.Base32.Rel_b32BlockElem_not_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32BlockElem_not_tail
/-- info: 'BaseN.Base32.Rel_b32TailElem_has_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32TailElem_has_pad
/-- info: 'BaseN.Base32.relB32Block_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.relB32Block_len
/-- info: 'BaseN.Base32.relB32Tail_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.relB32Tail_len
/-- info: 'BaseN.Base32.encodeB32Block_nopad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32Block_nopad
/-- info: 'BaseN.Base32.encodeB32Tail_has_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32Tail_has_pad
/-- info: 'BaseN.Base32.encodeB32Tail_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32Tail_len
/-- info: 'BaseN.Base32.prepend_concat_prefix_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.prepend_concat_prefix_cast
/-- info: 'BaseN.Base32.prepend_concat_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.prepend_concat_suffix
/-- info: 'BaseN.Base32.b32BoundaryPin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BoundaryPin
/-- info: 'BaseN.Base32.b32BlockRunOfBoundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockRunOfBoundary
/-- info: 'BaseN.Base32.decodeFullB32_mem_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_mem_encode
/-- info: 'BaseN.Base32.decodeFullB32_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_some
/-- info: 'BaseN.Base32.Rel_b32TailElem_first_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.Rel_b32TailElem_first_char
/-- info: 'BaseN.Base32.b32Tail1_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail1_pad_bits
/-- info: 'BaseN.Base32.b32Tail1_pad_bits_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail1_pad_bits_mod4
/-- info: 'BaseN.Base32.b32TailBlock_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailBlock_canonical
/-- info: 'BaseN.Base32.relB32Block_len5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.relB32Block_len5
/-- info: 'BaseN.Base32.b32Split_blocks_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Split_blocks_tail
/-- info: 'BaseN.Base32.encodeB32Tail_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32Tail_of_rel
/-- info: 'BaseN.Base32.encodeB32Tail_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32Tail_ne_none
/-- info: 'BaseN.Base32.encodeB32'_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.encodeB32'_ne_none
/-- info: 'BaseN.Base32.b32BytesOf_tail1_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32BytesOf_tail1_eq

/- Every `Base64` law not gated above (ledger §6.4 complete coverage). -/
/-- info: 'BaseN.Base64.b64ToVal_valToB64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64ToVal_valToB64
/-- info: 'BaseN.Base64.valToB64_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.valToB64_valid
/-- info: 'BaseN.Base64.valToB64_not_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.valToB64_not_pad
/-- info: 'BaseN.Base64.valToB64_lt_256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.valToB64_lt_256
/-- info: 'BaseN.Base64.byte0Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.byte0Of
/-- info: 'BaseN.Base64.byte1Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.byte1Of
/-- info: 'BaseN.Base64.byte2Of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.byte2Of
/-- info: 'BaseN.Base64.b64Valid_of_decide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Valid_of_decide
/-- info: 'BaseN.Base64.valToB64_b64ToVal_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.valToB64_b64ToVal_of_valid
/-- info: 'BaseN.Base64.b64BlockDecodeLenient_unapply_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockDecodeLenient_unapply_single
/-- info: 'BaseN.Base64.b64BlockDecodeLenient_unapply_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockDecodeLenient_unapply_pair
/-- info: 'BaseN.Base64.b64BlockDecodeLenient_unapply_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockDecodeLenient_unapply_triple
/-- info: 'BaseN.Base64.b64BlockIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockIso_law
/-- info: 'BaseN.Base64.b64BlockConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockConsumesByte
/-- info: 'BaseN.Base64.b64BlockElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockElem_functional
/-- info: 'BaseN.Base64.Rel_b64BlockElem_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64BlockElem_canonical
/-- info: 'BaseN.Base64.b64TailIso_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailIso_law
/-- info: 'BaseN.Base64.b64TailConsumesByte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailConsumesByte
/-- info: 'BaseN.Base64.b64TailElem_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailElem_functional
/-- info: 'BaseN.Base64.b64BlockElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockElem_unambiguous
/-- info: 'BaseN.Base64.Rel_b64BlockElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64BlockElem_len
/-- info: 'BaseN.Base64.Rel_b64BlockElem_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64BlockElem_size
/-- info: 'BaseN.Base64.relB64Block_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.relB64Block_unambiguous
/-- info: 'BaseN.Base64.b64BlockDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockDecodeFull_unambiguous
/-- info: 'BaseN.Base64.b64TailElem_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailElem_unambiguous
/-- info: 'BaseN.Base64.Rel_b64TailElem_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64TailElem_len
/-- info: 'BaseN.Base64.relB64Tail_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.relB64Tail_unambiguous
/-- info: 'BaseN.Base64.b64TailDecodeFull_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailDecodeFull_unambiguous
/-- info: 'BaseN.Base64.b64BytesOf_ofBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BytesOf_ofBytes
/-- info: 'BaseN.Base64.b64OfBytes_bytesOf' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base64.b64OfBytes_bytesOf
/-- info: 'BaseN.Base64.decodeFullB64TailOfEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64TailOfEncode
/-- info: 'BaseN.Base64.decodeFull_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFull_cast
/-- info: 'BaseN.Base64.b64Split_ofBytes_ofBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Split_ofBytes_ofBytes
/-- info: 'BaseN.Base64.decodeFull_b64Tail_suffix_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFull_b64Tail_suffix_nil
/-- info: 'BaseN.Base64.decodeFull_b64Tail_suffix_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFull_b64Tail_suffix_cons
/-- info: 'BaseN.Base64.b64Char_pad_false' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base64.b64Char_pad_false
/-- info: 'BaseN.Base64.not_rel_b64BlockElem_of_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.not_rel_b64BlockElem_of_pad
/-- info: 'BaseN.Base64.relB64Block_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.relB64Block_len
/-- info: 'BaseN.Base64.relB64Tail_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.relB64Tail_len
/-- info: 'BaseN.Base64.Rel_b64TailElem_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64TailElem_size
/-- info: 'BaseN.Base64.Rel_b64BlockElem_not_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64BlockElem_not_tail
/-- info: 'BaseN.Base64.Rel_b64TailElem_has_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64TailElem_has_pad
/-- info: 'BaseN.Base64.encodeB64Block_nopad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64Block_nopad
/-- info: 'BaseN.Base64.encodeB64Tail_has_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64Tail_has_pad
/-- info: 'BaseN.Base64.encodeB64Tail_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64Tail_len
/-- info: 'BaseN.Base64.prepend_concat_prefix_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.prepend_concat_prefix_cast
/-- info: 'BaseN.Base64.prepend_concat_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.prepend_concat_suffix
/-- info: 'BaseN.Base64.b64BoundaryPin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BoundaryPin
/-- info: 'BaseN.Base64.b64BlockRunOfBoundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockRunOfBoundary
/-- info: 'BaseN.Base64.decodeFullB64_mem_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_mem_encode
/-- info: 'BaseN.Base64.decodeFullB64_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.decodeFullB64_some
/-- info: 'BaseN.Base64.Rel_b64TailElem_first_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.Rel_b64TailElem_first_char
/-- info: 'BaseN.Base64.b64Tail1_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Tail1_pad_bits
/-- info: 'BaseN.Base64.b64Tail1_pad_bits_mod16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Tail1_pad_bits_mod16
/-- info: 'BaseN.Base64.b64Tail2_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Tail2_pad_bits
/-- info: 'BaseN.Base64.b64Tail2_pad_bits_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Tail2_pad_bits_mod4
/-- info: 'BaseN.Base64.b64Zh_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base64.b64Zh_chars
/-- info: 'BaseN.Base64.b64TailBlock_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailBlock_canonical
/-- info: 'BaseN.Base64.relB64Block_len3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.relB64Block_len3
/-- info: 'BaseN.Base64.b64Split_blocks_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64Split_blocks_tail
/-- info: 'BaseN.Base64.encodeB64Tail_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64Tail_of_rel
/-- info: 'BaseN.Base64.b64OrPad_of_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64OrPad_of_valid
/-- info: 'BaseN.Base64.b64OrPad_pad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base64.b64OrPad_pad
/-- info: 'BaseN.Base64.b64TailElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64TailElem_encode_ne_none
/-- info: 'BaseN.Base64.encodeB64Tail_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64Tail_ne_none
/-- info: 'BaseN.Base64.b64BlockElem_encode_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64BlockElem_encode_ne_none
/-- info: 'BaseN.Base64.encodeB64'_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.encodeB64'_ne_none
/-- info: 'BaseN.Base64.b64BytesOf_tail1_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base64.b64BytesOf_tail1_eq

/-- info: 'BaseN.Base32.b32Tail2_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail2_pad_bits
/-- info: 'BaseN.Base32.b32Tail2_pad_bits_mod16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail2_pad_bits_mod16
/-- info: 'BaseN.Base32.b32Tail3_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail3_pad_bits
/-- info: 'BaseN.Base32.b32Tail3_pad_bits_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail3_pad_bits_mod2
/-- info: 'BaseN.Base32.b32Tail4_pad_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail4_pad_bits
/-- info: 'BaseN.Base32.b32Tail4_pad_bits_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32Tail4_pad_bits_mod8
/-- info: 'BaseN.Base32.b32MZTR_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32MZTR_chars
/-- info: 'BaseN.Base32.b32MZTGN_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32MZTGN_chars
/-- info: 'BaseN.Base32.b32MZTGMZR_chars' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Base32.b32MZTGMZR_chars
/-- info: 'BaseN.Base32.b32BlockApply_b32MZTR_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockApply_b32MZTR_chars
/-- info: 'BaseN.Base32.b32BlockApply_b32MZTGN_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockApply_b32MZTGN_chars
/-- info: 'BaseN.Base32.b32BlockApply_b32MZTGMZR_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32BlockApply_b32MZTGMZR_chars
/-- info: 'BaseN.Base32.b32TailApply_b32MZTR_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailApply_b32MZTR_chars
/-- info: 'BaseN.Base32.b32TailApply_b32MZTGN_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailApply_b32MZTGN_chars
/-- info: 'BaseN.Base32.b32TailApply_b32MZTGMZR_chars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Base32.b32TailApply_b32MZTGMZR_chars
/-- info: 'BaseN.Base32.decodeFullB32_reject_of_pad_and_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_of_pad_and_tail
/-- info: 'BaseN.Base32.decodeFullB32_reject_MZTR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_MZTR
/-- info: 'BaseN.Base32.decodeFullB32_reject_MZTGN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_MZTGN
/-- info: 'BaseN.Base32.decodeFullB32_reject_MZTGMZR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.decodeFullB32_reject_MZTGMZR

/-! ## Mechanism: the gate's universe, enumerated from the environment

Everything above is a **hand-written** `#guard_msgs` block per law. That is a
statement of intent, not a check: nothing fails when a new law is added and its
block forgotten. Measured before this section existed —
`grep -cE 'run_cmd|Lean\.Elab|Environment|partitionInto|getEnv' Axioms.lean` → `0` —
so the 437 `BaseN.*` pins plus the 3 `Codec.*` pins agreed with the module theorems
**by maintenance discipline only**, and one added law would have shrunk the gate
silently. That is precisely the hole `lean-codec` closed in its first audit round
(`Axioms.lean`'s `partition`/`gateCoverage` checks); this section adopts the
mechanism back. The *shape* (a `@[default_target]` `Axioms` lib) originated here, but
the *mechanism* was `lean-codec`'s strengthening, and a reader who copies the shape
alone copies the weaker version.

Two `run_cmd` checks make the gate a **partition** with no third route:

* `coverage` — the set the environment reports agrees with the names pinned above,
  so a law landing un-gated fails the build naming it, and a stale pin fails too.
* `partition` — every public theorem is in the pinned set **xor**
  `generatedAuxAllowlist`; both at once is a self-contradiction, and neither at
  once is an un-gated law.

### What this is, and what it is not

It is a **membership proxy**, not a proof of law strength: "is this a real law?" is
not decidable from the environment, while "is this constant in the pinned set?" is.
What the partition guarantees is that no public theorem can be covered by
**silence** — the failure mode that was actually present — and that the allowlist
cannot smuggle a law out of the gate. Do not read a green build as soundness.

### The universe, as measured (2026-11-17)

`publicTheorems` walks `Environment.constants` and keeps every `thmInfo` constant in
the `BaseN` namespace:

| side | count |
| --- | --- |
| public theorems in the `BaseN` namespace | **768** |
| pinned by a `#guard_msgs` above (`gatedNames`) | **714** |
| allowlisted (`generatedAuxAllowlist`) | **54** |
| un-gated and unlisted | **0** |

768 = 714 + 54, with no third route. Of the 54 allowlisted, **43** are the ones the
suffix classifier drops (`*.inj` ×10, `*.injEq` ×10, `*.sizeOf_spec` ×12, `*.eq_def`
×11) and **11** are the hand-reviewed ones that the classifier does *not* match
(`brecOn.eq` ×2, `*.go` ×6, `Run.step`, `RunThenTail.step`, `RunThenTail.htail`) — the
`*.go` helpers are the trap, since `.go` is not in the suffix list, so they land on the
kept side and only `partition` catches them. **All three numbers are asserted
part-by-part** (`43 + 11 = 54`) and the per-suffix split with them, because this
paragraph once said `46 + 14`: the total was right and the parts were wrong, which a
total-only assertion cannot see (`docs-truth-closure` §3.2, design D3). The three
`RunThenTail.mk.{inj,injEq,sizeOf_spec}` were listed here as *unmatched* and are in fact
suffix-matched — they end in `.inj`/`.injEq`/`.sizeOf_spec`, so they are inside the 49,
not the 11. That misfiling is why the old parts were 3 high on the hand side and 3 low on
the suffix side, and it is the reason the correction is to the **parts**, not the total.

### Definitions, as measured (`codec-audit-round-four` §6.3)

The theorem partition above is `thmInfo`-only, so a public **`def`** used to be
invisible to every check: not gated, not allowlisted — *outside the partition*. That
is how this package carried eight dead public `Run` values (`bitRun`, `quartetRun`,
…, `b64TailRun`) and seven dead `decode*` wrappers with the gate green. `publicDefs`
+ `mentionedByGated` + `definitionSurfaceAllowlist` now partition them, mirroring
`codec`'s check, with the namespace predicate widened only as far as `BaseN` —
`Codec.*` names are the dependency's and stay outside this gate.

| side | count |
| --- | --- |
| public `def`s in the `BaseN` namespace (after dropping compiler machinery) | **190** |
| named by a gated theorem's type — *mentioned* | **172** |
| `definitionSurfaceAllowlist` | **18** |
| silent | **0** |

190 = 172 + 18. The middle row is a **mention proxy**: it says no public definition
is covered by *silence*, not that it has a characterised law, and it can be satisfied
vacuously. The **18** allowlisted, decomposed by cause (counted from the list, not
recalled):

| cause | count | entries |
| --- | --- | --- |
| `Iso`-law-as-field, no theorem names it | **9** | the seven `*BlockIso` values, `b32TailIso`, `b64TailIso` |
| law stated in an unfolded form | **2** | `bitsOf`, `quartetsOf` |
| `Run` part-functions and fields | **5** | `Run.decode`, `Run.encode`, `Run.rel`, `RunThenTail.arity`, `RunThenTail.encode` |
| numeral-layer values | **2** | `numeralIso`, `isNumeral` |

Reasons are in place at each entry. **Nothing ever goes on the allowlist while dead** —
the eight `*Run` values and the seven `decode*` wrappers were **deleted**, not
allowlisted.

**The seven block `Iso` values are here, and that is a correction of §4.2, not a retreat
from it.** §4.2 dropped them on the premise that §3.2's ties would mention them; measured,
the ties name `bitBlockApply`/`octBlockApply`/… rather than the `Iso` values, so the def arm
refused the drop. The drop was then forced through by adding seven `*BlockIso_apply`
theorems, each `:= rfl` on a structure projection — which satisfies the *statistic* while
saying nothing, and is exactly the shape this file names at `:1963`: "a theorem restating a
proved field would be the `propProjections` defect". They are deleted and the seven are back
here, where the reason ("`Iso`-law-as-field, no theorem names it") is **true** of them. The
mention proxy's stated job is that no public definition is covered by *silence*; it is not a
law obligation, and §3.2's ties already constrain these blocks where it counts.

The 3 `Codec.*` pins (roundtrip/bidir/decode_spec) are the dependency's laws and lie
*outside* this namespace — pinned for discipline, not partitioned. So the block count
exceeds `gatedNames` and the difference is stated by cause below; `headerNumbers` asserts
both absolute figures, so a drift in either is a build failure rather than a sentence that
goes stale (it said `698` against `691` for six law-landings, internally consistent, which
is the most deceptive form — `NB-S2`).

(All six figures in the two tables moved again by `basen-consumer-surface` §3, which added
two pinned laws (`b32ThenTail_decodeFull`, `b64ThenTail_decodeFull`), five allowlisted
`RunThenTail` theorems, and six defs — the structure's projections, `arity` and `encode`.
Both laws are `rfl` and both report `[propext, Quot.sound]`, so the `[propext,
Quot.sound]` bucket is **+2** and the axiom-free bucket **+0** — the same arithmetic the
§1–§2 parenthetical records below, for the same reason.)

The §1–§2 landing moved all six figures too — four `Run` values, the `RunInstances` list,
and its three laws. The three laws are `rfl` and each still reports `[propext,
Quot.sound]` — the list is over a `Sigma` whose equality relates `Codec` values, so the
literal comparison does not come out axiom-free. Hence the `[propext, Quot.sound]` bucket
is **+3** and the axiom-free bucket **+0**: a `rfl` over a structure is not the same claim
as a `rfl` over a `Nat`, and the arithmetic here is the measurement of that.

**Both figures in that sentence are asserted** (R7-06, `codec-audit-round-six` §2.2).
It previously said "440 against 437", and asserting only one of the pair had left
the other free to drift with it — the sentence is two claims, so `headerNumbers`
below compares both with the environment.

**Two counts this section got wrong in its first version, both now corrected in
place.** The header said "all **440** public theorems" (conflating the 3 `Codec.*`
pins with this namespace), and this table then said 446 / 437 / **9**, because the
9 hand-reviewed entries were written before the 37 suffix-dropped ones were added to
the allowlist and the prose was never updated to match. The `run_cmd` output was
right both times — `basen axiom gate: 483 public theorems partitioned, 437 pinned
and 46 allowlisted` — which is the argument for deriving these numbers rather than
transcribing them (see the `run_cmd` below, which prints all three).
-/

namespace BaseNAxioms

open Lean Elab Command

/-- Default classifier for non-authorial theorem names: the ones the compiler emits
for every structure or `def`.

**This is a heuristic, not an authority.** It exists so `partition` has a default
split, and every decision it makes is audited below — each dropped name must appear
in `generatedAuxAllowlist` with a reason. A wrong decision is a build failure, not a
silent gap. Never read this rule as "therefore not a law". -/
def isGeneratedAux (n : Name) : Bool := Id.run do
  let s := n.components.getLast!.toString
  return s == "eq_def" || s == "inj" || s == "injEq" || s == "sizeOf_spec" ||
    s == "congr_simp" || s == "dec" || s == "induct" || s == "eq_irrel"

/-- Every public theorem candidate in the `BaseN` namespace, **before** any
name-based declination. This is the universe `gatedNames` and
`generatedAuxAllowlist` must partition.

The unsafe / private / internal-detail filter is *not* a declination: those are not
public surface at all, so they are outside the universe rather than dropped from it.
The allowlist only ever describes names a reader could cite. -/
def publicTheorems (env : Environment) : Array Name := Id.run do
  let mut thms : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if (`BaseN).isPrefixOf name then
      match ci with
      | .thmInfo _ =>
        if ci.isUnsafe || isPrivateName name || name.isInternalDetail then
          pure ()
        else
          thms := thms.push name
      | _ => pure ()
  return thms.qsort (fun a b => Name.toString a < Name.toString b)

/-- The membership decisions of `isGeneratedAux`, per name — the candidate set split
into the two sets the partition requires. -/
def partitionInto (env : Environment) : Array Name × Array Name := Id.run do
  let mut dropped : Array Name := #[]
  let mut kept : Array Name := #[]
  for n in publicTheorems env do
    if isGeneratedAux n then dropped := dropped.push n else kept := kept.push n
  return (kept, dropped)

/-- The kept side of the classifier: the universe minus the names `isGeneratedAux`
drops — the set the pinned names mirror. -/
def gatedTheorems (env : Environment) : Array Name := partitionInto env |>.1

/-! ## The third check: public `def`s, not only public theorems

**Ported from `codec`'s `Axioms.lean` (`codec-audit-round-four` §6.3).** The theorem
partition above is `thmInfo`-only, so a public `def` that no theorem names is not
"un-gated" — it is *outside the partition*, and the gate cannot report it. That is how
`codec` shipped six combinators with zero laws while its gate was green, and `basen`
had the same hole: `bitRun`, `quartetRun`, `octRun`, `digRun`, `b32Run`, `b64Run`,
`b32TailRun`, `b64TailRun` were public `Run` values that nothing consumed, and the
check that should have named them did not exist here.

This is a **mention proxy**, and its property is the narrow one it can have: *no
public definition is covered by silence*. It says nothing about law strength, it can
be satisfied vacuously, and it is **not** a soundness claim — the same discipline as
the theorem partition's `thmInfo` proxy.

**The namespace predicate is `BaseN` only.** `Codec.*` names are the dependency's and
stay outside this gate entirely — `basen` neither pins nor claims them. -/

/-- Default classifier for `def` names that are **not** authorial surface: the
companions Lean emits for every inductive and structure. Same status as
`isGeneratedAux` — a heuristic, audited by the check below, never an authority. -/
def derivedDefPatterns : Array String := #[
  -- **Six dead entries deleted** (`codec-audit-round-seven` GC-03): `rec`,
  -- `brecOn.go`, `mk`, `prod`, `sizeOf`, `sizeOf_spec` matched no public `BaseN` `def`
  -- (measured). `prod` is the entry `codec` removed because it silently dropped
  -- `Iso.prod`; it was harmless here only because `BaseN` has no `prod`-suffixed `def`
  -- — the day one lands it would leave the universe with no record.
  "casesOn", "recOn", "elim", "noConfusion", "noConfusionType", "ctorIdx",
  "ctorElim", "ctorElimType", "below", "brecOn",
  -- **`go` — the worker a `brecOn`-compiled mutual recursion is emitted as**, ported
  -- from `codec` (`GC-N5`). The lesson (that `"brecOn.go"` matched nothing, since a
  -- name's last component is `go`) was ported to this file; the *entry* was not. Its
  -- absence is the exact hole `derivedPatternAudit` exists to make loud: a
  -- `brecOn`-compiled recursion added here would land in `candidateDefs`, be dropped by
  -- no pattern, and be treated as authorial surface with no record.
  --
  -- **Whether it is LIVE is measured by the audit arm, not asserted here.** If this
  -- package currently has no `go`-suffixed public `def`, `derivedPatternAudit` fails with
  -- "dead pattern" and the entry does not belong — that failure is the mechanism working,
  -- and the outcome is recorded here rather than inferred. (`docs-truth-closure` §3.4.)
  "go"
]

/-- Default classifier: the last-name components Lean emits for every inductive.
**One list, read by both the classifier and `derivedPatternAudit`** — a separate
hardcoded copy in the audit would be the same name-list defect the audit exists to
catch (an arm that does not read its subject). -/
def isDerivedDefName (n : Name) : Bool := Id.run do
  let last := n.components.getLast!.toString
  return derivedDefPatterns.contains last

def derivedDefAllowlist : Array Name := #[
  -- Every public `BaseN` `def` the name classifier drops, listed **by name with its
  -- reason**. All are the companions Lean emits for the inductive types this
  -- package declares (`B32`, `B64`, `Run`): recursors, `noConfusion`/`noConfusionType`,
  -- `elim`, `ctorIdx`, `ctorElim`, `below`, `brecOn`, and the per-constructor
  -- `elim`/`noConfusion` they spawn. None is authorial surface.
  -- `basen-radix` adds one more inductive: `IsRadix`, a seven-constructor index
  -- naming the radices the numeral layer serves. Its eliminators are Lean's, not
  -- authorial surface, so they are listed here for the same reason as the rest.
  `BaseN.Radix.IsRadix.casesOn,
  `BaseN.Radix.IsRadix.recOn,
  -- `basen-varint-radix` adds the second predicate: `ServesDigits`, the alphabet claim
  -- alone (the seven positional radices plus 128). Its eliminators are Lean's, not
  -- authorial surface, listed here for the same reason as `IsRadix`'s.
  `BaseN.Radix.ServesDigits.casesOn,
  `BaseN.Radix.ServesDigits.recOn,
  `BaseN.Base32.B32.below,
  `BaseN.Base32.B32.brecOn,
  -- **`B32.brecOn.go` — the worker `brecOn` compiles the mutual recursion to.** Found
  -- by adding `"go"` to `derivedDefPatterns` (`GC-N5`, `docs-truth-closure` §3.4): the
  -- pattern is **live**, so these two public `def`s were being classified as authorial
  -- surface with no record. A `brecOn` worker is compiler output, not authorial API, for
  -- the same reason `brecOn` itself is not.
  `BaseN.Base32.B32.brecOn.go,
  `BaseN.Base32.B32.casesOn,
  `BaseN.Base32.B32.ctorElim,
  `BaseN.Base32.B32.ctorElimType,
  `BaseN.Base32.B32.ctorIdx,
  `BaseN.Base32.B32.full.elim,
  `BaseN.Base32.B32.full.noConfusion,
  `BaseN.Base32.B32.nil.elim,
  `BaseN.Base32.B32.noConfusion,
  `BaseN.Base32.B32.noConfusionType,
  `BaseN.Base32.B32.recOn,
  `BaseN.Base32.B32.tail1.elim,
  `BaseN.Base32.B32.tail1.noConfusion,
  `BaseN.Base32.B32.tail2.elim,
  `BaseN.Base32.B32.tail2.noConfusion,
  `BaseN.Base32.B32.tail3.elim,
  `BaseN.Base32.B32.tail3.noConfusion,
  `BaseN.Base32.B32.tail4.elim,
  `BaseN.Base32.B32.tail4.noConfusion,
  `BaseN.Base64.B64.below,
  `BaseN.Base64.B64.brecOn,
  -- The base-64 twin of `B32.brecOn.go`; same reason (`GC-N5`).
  `BaseN.Base64.B64.brecOn.go,
  `BaseN.Base64.B64.casesOn,
  `BaseN.Base64.B64.ctorElim,
  `BaseN.Base64.B64.ctorElimType,
  `BaseN.Base64.B64.ctorIdx,
  `BaseN.Base64.B64.full.elim,
  `BaseN.Base64.B64.full.noConfusion,
  `BaseN.Base64.B64.nil.elim,
  `BaseN.Base64.B64.noConfusion,
  `BaseN.Base64.B64.noConfusionType,
  `BaseN.Base64.B64.recOn,
  `BaseN.Base64.B64.tail1.elim,
  `BaseN.Base64.B64.tail1.noConfusion,
  `BaseN.Base64.B64.tail2.elim,
  `BaseN.Base64.B64.tail2.noConfusion,
  `BaseN.Common.Run.casesOn,
  `BaseN.Common.Run.ctorIdx,
  `BaseN.Common.Run.mk.noConfusion,
  `BaseN.Common.Run.noConfusion,
  `BaseN.Common.Run.noConfusionType,
  `BaseN.Common.Run.recOn,
  `BaseN.Common.RunThenTail.casesOn,
  `BaseN.Common.RunThenTail.ctorIdx,
  `BaseN.Common.RunThenTail.mk.noConfusion,
  `BaseN.Common.RunThenTail.noConfusion,
  `BaseN.Common.RunThenTail.noConfusionType,
  `BaseN.Common.RunThenTail.recOn
]

/-- Every public `BaseN` `def` **before** any name-based declination — the universe
`publicDefs` and `derivedDefAllowlist` must partition.

Ported from `codec` (`codec-audit-round-seven` GC-03). `basen` used to apply
`isDerivedDefName` *inside* `publicDefs`, which is exactly the `Iso.prod` bug
`codec-audit-round-five` §1 exists to close: a dropped `def` and a `def` that was
never written were indistinguishable to every arm, because the removal happened before
any check could see it. Splitting the universe makes the removal *recordable*. -/
def candidateDefs (env : Environment) : Array Name := Id.run do
  let mut ds : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if (`BaseN).isPrefixOf name then
      match ci with
      | .defnInfo _ =>
        if ci.isUnsafe || isPrivateName name || name.isInternalDetail then
          pure ()
        else
          ds := ds.push name
      | _ => pure ()
  return ds.qsort (fun a b => Name.toString a < Name.toString b)

/-- Every public `def` in the `BaseN` namespace, **after** dropping compiler
machinery and non-public names. This is the universe `definitionSurfaceAllowlist`
and "mentioned by a gated theorem" must partition. -/
def publicDefs (env : Environment) : Array Name :=
  (candidateDefs env).filter fun n => !isDerivedDefName n

/-- The names mentioned by at least one gated theorem's **type**. The other half of
the definition-coverage partition; the mention proxy's whole measurement. -/
def mentionedByGated (env : Environment) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for t in gatedTheorems env do
    match env.find? t with
    | some (.thmInfo ti) =>
      for c in ti.type.getUsedConstants do
        s := s.insert c
    | _ => pure ()
  return s

/-- Public `def`s with **no** law naming them, listed by name with the reason the
absence is deliberate.

Each entry is one of four shapes, and the reason is in place at the entry:

* an `Iso`-law-as-field value (`b64BlockIso`, `b32TailIso`, …): correctness is the
  `law` **structure field**, proved at the definition site (`law := by …`), so the
  kernel checks it at construction and no separate theorem names it — the mention
  proxy cannot see a field proof;
* a `Type`-level alias or a helper whose law is stated in an *unfolded* form, so the
  theorem never names this constant (`bitsOf`, `quartetsOf`);
* an internal part-function of the `Run` structure (`Run.decode`/`encode`/`rel`),
  whose content is the repetition primitive it proxies;
* **lawless-and-dead** — which gets **deleted**, not allowlisted. This list must never
  become the place dead API is parked; that is the failure mode the check exists to
  prevent.

Keep the reason next to the entry: a bare name here would be the dumping ground this
list exists to avoid. -/
def definitionSurfaceAllowlist : Array Name := #[
  -- **`Iso`-law-as-field**: the `law` structure field is proved at the definition
  -- site, so the kernel checks it at construction and no theorem names it.
  `BaseN.Base2.bitBlockIso,
  `BaseN.Base4.quartetBlockIso,
  `BaseN.Base8.octBlockIso,
  `BaseN.Base10.digBlockIso,
  `BaseN.Base16.hexBlockIso,
  `BaseN.Base32.b32BlockIso,
  `BaseN.Base32.b32TailIso,
  `BaseN.Base64.b64BlockIso,
  `BaseN.Base64.b64TailIso,
  -- **Helper whose law is stated in an unfolded form.** `bitsVal_bitsOf` /
  -- `quartetsVal_quartetsOf` spell out `bitAt`/`quartetAt` in their statements rather
  -- than applying `bitsOf`/`quartetsOf`, so the mention proxy cannot see the name.
  `BaseN.Base2.bitsOf,
  `BaseN.Base4.quartetsOf,
  -- **Internal part-functions of `structure Run`.** `Run.decode`/`encode`/`rel` are
  -- the three interpretations the structure bundles; their content is
  -- `decodeRepeat`/`encodeRepeat`/`relRepeat`, whose laws are gated.
  `BaseN.Common.Run.decode,
  `BaseN.Common.Run.encode,
  `BaseN.Common.Run.rel,
  -- **`numeralIso` — `Iso`-law-as-field, the same shape as the ten above** and the
  -- reason this group exists. Its `law` is proved at the definition site (one
  -- constructor, `where law := by intro n f; constructor …`), so the kernel checks it
  -- at construction and no separate theorem names the value. What `basen-radix`'s §3.1
  -- adds on top is the per-radix *instantiation* (`numeralIso 10 …`), not a law that
  -- repeats the field — a theorem restating a proved field would be the
  -- `propProjections` defect wearing a `def` name.
  `BaseN.RadixCodec.numeralIso,
  -- **`isNumeral` — a one-line predicate whose only content is its own `trimFor`.** It
  -- is `(trimFor b ds).isSome`, so every fact about it *is* a fact about `trimFor`,
  -- which is gated by name (`trimFor_ofNat`, `trimFor_idem`,
  -- `trimFor_none_toNat_none`, `trimFor_ofNat_self_zero`) — the mention proxy cannot
  -- see it because those statements spell `trimFor` out. Kept rather than deleted
  -- because it is the reader-facing form of the question "does this spelling name a
  -- number?", and deleting it would push callers back to `.isSome` on an `Option`.
  `BaseN.RadixCodec.isNumeral,
  -- **`RunThenTail`'s two remaining public members, and the reasons are the same two
  -- shapes as above.** `RunThenTail.arity` is a plain `Nat` field: the tail's bound,
  -- named by no gated theorem because the theorems state the composed *decoder*
  -- (`b32ThenTail_decodeFull`, `b64ThenTail_decodeFull`) rather than the field. Its
  -- content is not free, though — flipping it from 1 to 2 refutes both laws, measured.
  -- `RunThenTail.encode` is the block-layer encoder, the exact analogue of
  -- `Run.encode` above: its content *is* `encodeRepeat elem`, which the base modules
  -- gate (`encodeB64`, `encodeB32`). Neither is dead; both are reachable from a
  -- consumer holding one of the two values.
  `BaseN.Common.RunThenTail.arity,
  `BaseN.Common.RunThenTail.encode,
  -- **The four fixed-width `Run` values are NOT here, and the first draft had them
  -- here.** They were written as allowlist entries with a reason, and the gate's
  -- `both` arm refused them by name: `BaseN.RunInstances.runInstances_members`
  -- names `bitRun`/`quartetRun`/`octRun`/`digRun` in its *type*, so all four are
  -- **mentioned** and an allowlist entry beside a mention is the reason-becomes-false
  -- defect that arm exists to catch. The mention is the right side of the partition:
  -- a `Run` value's only law-shaped content is its identity in the enumeration.
  -- `hexRun` is absent from this list for a different reason — it is named by
  -- `BaseN.Base16.decodeHexFold`'s gated neighbours and was already covered. What
  -- this paragraph records is the measurement, not a preference: **the gate, not the
  -- task text, decides which side of the partition a `def` lands on.**
]

/-- Declarations knowingly excluded from the `[propext, Quot.sound]`-only discipline,
by name. Each must also appear in an "Explicit exclusion" note with its measured
footprint and the reason. An exclusion is a decision on the record — never a silent
omission, and never described in prose as clean.

**Currently empty.** -/
def exclusions : Array Name := #[]

/-- The other half of the gate's partition: every public theorem listed here **by
name with the reason it is not a law**.

`BaseNAxioms.partition` requires every name here to be a real public theorem of the
environment (so the list cannot name something that does not exist), requires every
public theorem to appear here **or** in the pinned set (so nothing falls between the
two), and requires the list to be disjoint from the pinned set.

Why each of the 46 is not a law, in the groups below (the 37 suffix-dropped
entries are grouped by suffix at the end; the 9 hand-reviewed ones come first):

* **`brecOn.eq` (×2)** — the recursion equation Lean derives for `B32.brecOn` /
  `B64.brecOn`, the below/`brecOn` eliminator of an inductive. Part of the
  eliminator's compilation, like `eq_def` for a `def`; it states nothing about which
  bytes a base accepts.
* **`*.go` (×6)** — the `where`-clause helper of a structural induction
  (`b32BytesOf_ofBytes.go` and friends). Lean gives it a public name, but it is a
  *step* of the enclosing proof, not an independent statement, and it is meaningful
  only relative to that proof's induction.
* **`Run.step`** — a `Prop`-valued **structure field projection**: the
  `ConsumesByte elem` productivity witness a caller *supplies* to `Run`, not a
  theorem about it. Same shape as `Iso.MeasureDecreases.dec` in `lean-codec`, where
  the obligation's *satisfiability* is the law and the projection itself is not.
* **`RunThenTail.step`/`htail` (×2)** — the same shape, on the second run structure:
  the two `ConsumesByte` witnesses its value carries, supplied rather than proved. -/
def generatedAuxAllowlist : Array Name := #[

-- **`brecOn.eq` (×2)** — the recursion equation Lean derives for `B32.brecOn` /
-- `B64.brecOn`, the below/`brecOn` eliminator of an inductive. Part of the
-- eliminator's compilation, like `eq_def` for a `def`; it states nothing about which
-- bytes a base accepts.
  `BaseN.Base32.B32.brecOn.eq,
  `BaseN.Base64.B64.brecOn.eq,


-- **`*.go` (×6)** — the `where`-clause helper of a structural induction
-- (`b32BytesOf_ofBytes.go` and friends). Lean gives it a public name, but it is a
-- *step* of the enclosing proof, not an independent statement, and it is meaningful
-- only relative to that proof's induction.
  `BaseN.Base32.b32BytesOf_ofBytes.go,
  `BaseN.Base32.b32Split_ofBytes_ofBytes.go,
  `BaseN.Base32.b32Split_shape.go,
  `BaseN.Base64.b64BytesOf_ofBytes.go,
  `BaseN.Base64.b64Split_ofBytes_ofBytes.go,
  `BaseN.Base64.b64Split_shape.go,


-- **`Run.step`** — a `Prop`-valued **structure field projection**: the
-- `ConsumesByte elem` productivity witness a caller *supplies* to `Run`, not a theorem
-- about it. Same shape as `Iso.MeasureDecreases.dec` in `lean-codec`, where the
-- obligation's *satisfiability* is the law and the projection itself is not.
  `BaseN.Common.Run.step,

-- **`RunThenTail.step`/`htail` (×2)** — the same shape as `Run.step`, on the second
-- run structure (`basen-consumer-surface` §3.1): the `ConsumesByte` witnesses its value
-- carries are supplied to the structure, not proved about it.
  `BaseN.Common.RunThenTail.step,
  `BaseN.Common.RunThenTail.htail,

-- **`inj` — the injectivity equation of a constructor.** Lean emits it for every
-- inductive constructor and structure `mk`: two applications are equal iff their
-- fields are, which the constructor's own typing already gives. It states nothing
-- about which bytes a base accepts.
  `BaseN.Base32.B32.full.inj,
  `BaseN.Base32.B32.tail1.inj,
  `BaseN.Base32.B32.tail2.inj,
  `BaseN.Base32.B32.tail3.inj,
  `BaseN.Base32.B32.tail4.inj,
  `BaseN.Base64.B64.full.inj,
  `BaseN.Base64.B64.tail1.inj,
  `BaseN.Base64.B64.tail2.inj,
  `BaseN.Common.Run.mk.inj,
  `BaseN.Common.RunThenTail.mk.inj,

-- **`injEq` — the `Bool`-valued form of the same equation**, the shape `simp`
-- consumes. An auxiliary of `inj`, not an independent statement.
  `BaseN.Base32.B32.full.injEq,
  `BaseN.Base32.B32.tail1.injEq,
  `BaseN.Base32.B32.tail2.injEq,
  `BaseN.Base32.B32.tail3.injEq,
  `BaseN.Base32.B32.tail4.injEq,
  `BaseN.Base64.B64.full.injEq,
  `BaseN.Base64.B64.tail1.injEq,
  `BaseN.Base64.B64.tail2.injEq,
  `BaseN.Common.Run.mk.injEq,
  `BaseN.Common.RunThenTail.mk.injEq,

-- **`sizeOf_spec` — the defining equation of the derived `SizeOf` instance.**
-- Part of Lean's termination machinery; about the size of a description value, not
-- about a codec's behaviour.
  `BaseN.Base32.B32.full.sizeOf_spec,
  `BaseN.Base32.B32.nil.sizeOf_spec,
  `BaseN.Base32.B32.tail1.sizeOf_spec,
  `BaseN.Base32.B32.tail2.sizeOf_spec,
  `BaseN.Base32.B32.tail3.sizeOf_spec,
  `BaseN.Base32.B32.tail4.sizeOf_spec,
  `BaseN.Base64.B64.full.sizeOf_spec,
  `BaseN.Base64.B64.nil.sizeOf_spec,
  `BaseN.Base64.B64.tail1.sizeOf_spec,
  `BaseN.Base64.B64.tail2.sizeOf_spec,
  `BaseN.Common.Run.mk.sizeOf_spec,
  `BaseN.Common.RunThenTail.mk.sizeOf_spec,

-- **`eq_def` — the compiled-body equation of a `def`** (`f x = body`). It unfolds
-- a definition the source already states; nobody cites it as an authority, and it
-- is regenerated automatically whenever the body changes.
  `BaseN.Base32.b32BytesOf.eq_def,
  `BaseN.Base32.b32OfBytes.eq_def,
  `BaseN.Base64.b64BytesOf.eq_def,
  `BaseN.Base64.b64OfBytes.eq_def,

-- **`*.eq_def` for the three `Nat`-level helpers** (`basen-radix`) — the
-- compiled-body equations of `natDigits`, `natVal` and `toNat`. Same reason as the
-- eight above: they unfold a definition the source already states.
  `BaseN.Radix.natDigits.eq_def,

-- **`*.eq_def` for `RadixCodec`'s three `match`-defs** (`basen-radix` §2.2c) — same
-- reason again, and these are the ones the module's own proofs consume rather than
-- merely derive. `AGENTS.md`: *"`unfold <def>` does not reduce a `match`-def at a
-- variable argument … state the recursion equation as its own `rfl` lemma or `cases`
-- on the matched argument first."* `digitTail`, `isDigits` and `strip` are exactly
-- that shape, and `strip_idem`/`isDigits_iff` cite their recursion equations by name.
--
-- **Why they need a `#guard_msgs` block as well** — an earlier revision of this
-- comment claimed "pinned rather than allowlisted", and the `partition` arm refuted it
-- by firing on all three: the block measures the *footprint*, this entry accounts for
-- the *existence*, and an entry here is what `partition` needs because `eq_def` is not
-- in `isGeneratedAux`'s suffix list. Two registries, two jobs.
  `BaseN.RadixCodec.digitTail.eq_def,
  `BaseN.RadixCodec.isDigits.eq_def,
  `BaseN.RadixCodec.strip.eq_def,

-- **`*.eq_def` (×2)** — `basen-varint-radix`'s recursion equations. `varintRun` is a
-- `match`-on-the-list `def` and `natGroups` a well-founded recursive `def`; Lean derives
-- an `eq_def` for each. Unlike `digitTail`/`isDigits`/`strip`, the Varint proofs do **not**
-- cite these by name (`grep -c eq_def BaseN/Varint.lean` is 0 — they unfold the `def`
-- directly at concrete shapes), so these two entries exist purely for the *partition*:
-- `eq_def` is not in `isGeneratedAux`'s suffix list, so without them the two theorems are
-- in neither the pinned set nor the allowlist. Same shape as
-- `digitTail.eq_def` above, and like those three they need **both** a `#guard_msgs`
-- block (the *footprint*) and this entry (the *partition*) — `eq_def` is not in
-- `isGeneratedAux`'s suffix list, so the block alone leaves them unpartitioned.
  `BaseN.Varint.varintRun.eq_def,
  `BaseN.Varint.natGroups.eq_def,

-- **`*.eq_def` for §3's single-pass worker** (`basen-varint-performance`) — the recursion
-- equation of `varintPass`, a `match`-def. Same two-registry rule as the entries above: it
-- needs the `#guard_msgs` block above (its footprint) **and** this entry (the partition),
-- and it must not appear in `gatedNames`, which is a list of theorems the gate partitions —
-- a compiler-emitted aux is not one. `grep -c 'varintPass.eq_def' BaseN/Varint.lean` is 0:
-- the proofs unfold `varintPass` directly rather than citing it.
  `BaseN.Varint.varintPass.eq_def
]


/-! ## `BaseN.Radix` — the radix-generic numeral layer

`digitVal` / `toNat` / `ofNat` and the quotient machinery (`basen-radix`). Every law
is `[propext, Quot.sound]`-only (three report no axioms at all), and `Classical.choice`
appears in **none** — the `omega`-on-a-conjunction leak shape was hit and fixed during
authoring, so these pins also guard against its reintroduction.
-/

/-- info: 'BaseN.Radix.byteOfDigitNat_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.byteOfDigitNat_eq

/-- info: 'BaseN.Radix.byteOfDigitNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.byteOfDigitNat_lt

/-- info: 'BaseN.Radix.byteOfDigit_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.byteOfDigit_inj

/-- info: 'BaseN.Radix.byteOfDigit_toNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Radix.byteOfDigit_toNat

/-- info: 'BaseN.Radix.byteOfDigit_toNat_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.byteOfDigit_toNat_eq

/-- info: 'BaseN.Radix.digitVal_byteOfDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_10

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_16

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_2

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_32

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_4

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_64

/-- info: 'BaseN.Radix.digitVal_byteOfDigit_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_byteOfDigit_8

/-- info: 'BaseN.Radix.digitVal_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_eq

/-- info: 'BaseN.Radix.inWin_eq_false' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.inWin_eq_false

/-- info: 'BaseN.Radix.inWin_eq_true' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.inWin_eq_true

/-- info: 'BaseN.Radix.inWin_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.inWin_iff

/-- info: 'BaseN.Radix.isRadix_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.isRadix_ge2

/-- info: 'BaseN.Radix.isRadix_le64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.isRadix_le64

/-- info: 'BaseN.Radix.natDigits_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_eq

/-- info: 'BaseN.Radix.natDigits_eq_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_eq_nil

/-- info: 'BaseN.Radix.natDigits_head_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_head_ne_zero

/-- info: 'BaseN.Radix.natDigits_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_lt

/-- info: 'BaseN.Radix.natDigits_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_mul

/-- info: 'BaseN.Radix.natDigits_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natDigits_ne_nil

/-- info: 'BaseN.Radix.natVal_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Radix.natVal_append

/-- info: 'BaseN.Radix.natVal_natDigits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.natVal_natDigits

/-- info: 'BaseN.Radix.ofNat_head_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.ofNat_head_ne_zero

/-- info: 'BaseN.Radix.toNat_cons_none' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.toNat_cons_none

/-- info: 'BaseN.Radix.toNat_cons_some' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.toNat_cons_some

/-- info: 'BaseN.Radix.toNat_map_byteOfDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.toNat_map_byteOfDigit

/-- info: 'BaseN.Radix.toNat_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.toNat_ofNat

/-- info: 'BaseN.RadixAlphabets.b64_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.b64_class

/-- info: 'BaseN.RadixAlphabets.digitVal_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_eight

/-- info: 'BaseN.RadixAlphabets.digitVal_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_four

/-- info: 'BaseN.RadixAlphabets.digitVal_sixteen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_sixteen

/-- info: 'BaseN.RadixAlphabets.digitVal_sixtyfour' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_sixtyfour

/-- info: 'BaseN.RadixAlphabets.digitVal_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_ten

/-- info: 'BaseN.RadixAlphabets.digitVal_thirtytwo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_thirtytwo

/-- info: 'BaseN.RadixAlphabets.digitVal_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixAlphabets.digitVal_two

/-! ## `BaseN.RadixCodec` — the numeral quotient, `numeralIso`, and the rejection laws

Pinned **by hand** (task 4.1): `basen` has no generator — `ls scripts/` fails and
`grep -c 'BEGIN GENERATED' Axioms.lean` is 0 — so each block below was written from the
footprint `#print axioms` actually printed. The coverage arm above is the enforcement
for anything missed, and it named all **117** of these when `BaseN.lean` first imported
the module (task 2.2c).

The count is not stated as a promise anywhere below; `headerNumbers` computes it, and
the theorem table's `expectedPub` asserts the total it feeds into. -/

/-- info: 'BaseN.RadixCodec.acceptsDigitZero_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.acceptsDigitZero_iff
/-- info: 'BaseN.RadixCodec.blank_free_of_not_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.blank_free_of_not_any
/-- info: 'BaseN.RadixCodec.bool_eq_false_of_ne_true' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bool_eq_false_of_ne_true
/-- info: 'BaseN.RadixCodec.bridge_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_10
/-- info: 'BaseN.RadixCodec.bridge_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_16
/-- info: 'BaseN.RadixCodec.bridge_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_2
/-- info: 'BaseN.RadixCodec.bridge_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_32
/-- info: 'BaseN.RadixCodec.bridge_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_4
/-- info: 'BaseN.RadixCodec.bridge_48' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_48
/-- info: 'BaseN.RadixCodec.bridge_64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_64
/-- info: 'BaseN.RadixCodec.bridge_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.bridge_8
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_16
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_32' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_32
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_64' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_64
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_bounded
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_ne_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_ne_32
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_ne_32'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_ne_32'
/-- info: 'BaseN.RadixCodec.byteOfDigitNat_nonPow' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigitNat_nonPow
/-- info: 'BaseN.RadixCodec.byteOfDigit_ne_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigit_ne_32
/-- info: 'BaseN.RadixCodec.byteOfDigit_toNat_ne_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigit_toNat_ne_32
/-- info: 'BaseN.RadixCodec.byteOfDigit_toNat_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigit_toNat_val
/-- info: 'BaseN.RadixCodec.byteOfDigit_zero_ne_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigit_zero_ne_blank
/-- info: 'BaseN.RadixCodec.byteOfDigit_zero_ne_blank_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.byteOfDigit_zero_ne_blank_nat
/-- info: 'BaseN.RadixCodec.digitTail_cons_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitTail_cons_ne
/-- info: 'BaseN.RadixCodec.digitTail_cons_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitTail_cons_zero
/-- info: 'BaseN.RadixCodec.digitTail_head_ne_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitTail_head_ne_zero
/-- info: 'BaseN.RadixCodec.digitTail_idem' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitTail_idem
/-- info: 'BaseN.RadixCodec.digitVal_byteOfDigit_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitVal_byteOfDigit_zero
/-- info: 'BaseN.RadixCodec.digitVal_eq_none_of_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitVal_eq_none_of_blank
/-- info: 'BaseN.RadixCodec.digitVal_getD_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitVal_getD_lt
/-- info: 'BaseN.RadixCodec.digitVal_lt_of_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitVal_lt_of_some
/-- info: 'BaseN.RadixCodec.digitVal_some_byteOfDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitVal_some_byteOfDigit
/-- info: 'BaseN.RadixCodec.dropLast_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.dropLast_ne_nil
/-- info: 'BaseN.RadixCodec.dropWhile_idem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.dropWhile_idem
/-- info: 'BaseN.RadixCodec.eq_map_byteOfDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.eq_map_byteOfDigit
/-- info: 'BaseN.RadixCodec.exists_blank_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.exists_blank_iff
/-- info: 'BaseN.RadixCodec.exists_blank_of_strip_nil_not_spelling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.exists_blank_of_strip_nil_not_spelling
/-- info: 'BaseN.RadixCodec.fixed_eq_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.fixed_eq_ofNat
/-- info: 'BaseN.RadixCodec.fixed_is_numeral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.fixed_is_numeral
/-- info: 'BaseN.RadixCodec.head_append_singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.head_append_singleton
/-- info: 'BaseN.RadixCodec.head_or_some_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.head_or_some_ne
/-- info: 'BaseN.RadixCodec.head_val_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.head_val_ne_zero
/-- info: 'BaseN.RadixCodec.isBlank_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isBlank_eq_true_iff
/-- info: 'BaseN.RadixCodec.isDigits_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits_cons
/-- info: 'BaseN.RadixCodec.isDigits_false_of_mem_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits_false_of_mem_blank
/-- info: 'BaseN.RadixCodec.isDigits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits_iff
/-- info: 'BaseN.RadixCodec.isDigits_of_toNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits_of_toNat
/-- info: 'BaseN.RadixCodec.isDigits_strip_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits_strip_false
/-- info: 'BaseN.RadixCodec.beq_false_iff_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.beq_false_iff_ne
/-- info: 'BaseN.RadixCodec.beq_true_iff_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.beq_true_iff_eq
/-- info: 'BaseN.RadixCodec.isZeroDigit_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroDigit_eq_true_iff
/-- info: 'BaseN.RadixCodec.isZeroDigit_not_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroDigit_not_blank
/-- info: 'BaseN.RadixCodec.isZeroDigit_ofNat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroDigit_ofNat_zero
/-- info: 'BaseN.RadixCodec.isZeroDigit_zero_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroDigit_zero_val
/-- info: 'BaseN.RadixCodec.isZeroSpelling_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_cons
/-- info: 'BaseN.RadixCodec.isZeroSpelling_cons_blank' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_cons_blank
/-- info: 'BaseN.RadixCodec.isZeroSpelling_cons_zeros' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_cons_zeros
/-- info: 'BaseN.RadixCodec.isZeroSpelling_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_nil
/-- info: 'BaseN.RadixCodec.isZeroSpelling_ofNat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_ofNat_zero
/-- info: 'BaseN.RadixCodec.isZeroSpelling_of_blank_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_of_blank_free
/-- info: 'BaseN.RadixCodec.isZeroSpelling_of_strip_nil_blank_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_of_strip_nil_blank_free
/-- info: 'BaseN.RadixCodec.isZeroSpelling_of_strip_nil_no_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroSpelling_of_strip_nil_no_blank
/-- info: 'BaseN.RadixCodec.isZeroZeros_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_all
/-- info: 'BaseN.RadixCodec.isZeroZeros_blank_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_blank_free
/-- info: 'BaseN.RadixCodec.isZeroZeros_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_cons
/-- info: 'BaseN.RadixCodec.isZeroZeros_ofNat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_ofNat_zero
/-- info: 'BaseN.RadixCodec.isZeroZeros_spelling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_spelling
/-- info: 'BaseN.RadixCodec.isZeroZeros_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isZeroZeros_tail
/-- info: 'BaseN.RadixCodec.map_val_eq_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.map_val_eq_ofNat
/-- info: 'BaseN.RadixCodec.natVal_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_div
/-- info: 'BaseN.RadixCodec.natVal_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_eq_zero
/-- info: 'BaseN.RadixCodec.natVal_inj_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_inj_head
/-- info: 'BaseN.RadixCodec.natVal_mod' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_mod
/-- info: 'BaseN.RadixCodec.natVal_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_pos
/-- info: 'BaseN.RadixCodec.natVal_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.natVal_snoc
/-- info: 'BaseN.RadixCodec.normF_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.normF_def
/-- info: 'BaseN.RadixCodec.normF_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.normF_idem
/-- info: 'BaseN.RadixCodec.normF_of_trim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.normF_of_trim
/-- info: 'BaseN.RadixCodec.not_zeroSpelling_append_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.not_zeroSpelling_append_blank
/-- info: 'BaseN.RadixCodec.ofNat_digitTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_digitTail
/-- info: 'BaseN.RadixCodec.ofNat_dropWhile_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_dropWhile_blank
/-- info: 'BaseN.RadixCodec.ofNat_head_not_zeroD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_head_not_zeroD
/-- info: 'BaseN.RadixCodec.ofNat_isBlank_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_isBlank_false
/-- info: 'BaseN.RadixCodec.ofNat_isDigits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_isDigits
/-- info: 'BaseN.RadixCodec.ofNat_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_ne_nil
/-- info: 'BaseN.RadixCodec.ofNat_zero_digitTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_zero_digitTail
/-- info: 'BaseN.RadixCodec.ofNat_zero_dropWhile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_zero_dropWhile
/-- info: 'BaseN.RadixCodec.ofNat_zero_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_zero_eq
/-- info: 'BaseN.RadixCodec.ofNat_zero_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_zero_head
/-- info: 'BaseN.RadixCodec.ofNat_zero_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.ofNat_zero_ne_nil
/-- info: 'BaseN.RadixCodec.out_of_alphabet_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.out_of_alphabet_rejected
/-- info: 'BaseN.RadixCodec.strip_append_blank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_append_blank
/-- info: 'BaseN.RadixCodec.strip_append_keep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_append_keep
/-- info: 'BaseN.RadixCodec.strip_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_cons
/-- info: 'BaseN.RadixCodec.strip_digits_value_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_digits_value_ne_zero
/-- info: 'BaseN.RadixCodec.strip_eq_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_eq_self
/-- info: 'BaseN.RadixCodec.strip_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_head
/-- info: 'BaseN.RadixCodec.strip_idem' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_idem
/-- info: 'BaseN.RadixCodec.strip_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_length_le
/-- info: 'BaseN.RadixCodec.strip_nil_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_nil_all
/-- info: 'BaseN.RadixCodec.strip_nil_all'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_nil_all'
/-- info: 'BaseN.RadixCodec.strip_nil_of_spelling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_nil_of_spelling
/-- info: 'BaseN.RadixCodec.strip_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_ofNat
/-- info: 'BaseN.RadixCodec.strip_singleton' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_singleton
/-- info: 'BaseN.RadixCodec.strip_skip' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_skip
/-- info: 'BaseN.RadixCodec.strip_subset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip_subset
/-- info: 'BaseN.RadixCodec.three_spellings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.three_spellings
/-- info: 'BaseN.RadixCodec.three_spellings_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.three_spellings_ten
/-- info: 'BaseN.RadixCodec.three_spellings_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.three_spellings_zero
/-- info: 'BaseN.RadixCodec.toNat_isSome_of_isDigits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.toNat_isSome_of_isDigits
/-- info: 'BaseN.RadixCodec.toNat_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.toNat_map_val
/-- info: 'BaseN.RadixCodec.toNat_none_of_mem_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.toNat_none_of_mem_blank
/-- info: 'BaseN.RadixCodec.toNat_none_of_not_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.toNat_none_of_not_digits
/-- info: 'BaseN.RadixCodec.trailing_blank_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trailing_blank_rejected
/-- info: 'BaseN.RadixCodec.trailing_data_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trailing_data_rejected
/-- info: 'BaseN.RadixCodec.trimFor_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trimFor_idem
/-- info: 'BaseN.RadixCodec.trimFor_none_toNat_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trimFor_none_toNat_none
/-- info: 'BaseN.RadixCodec.trimFor_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trimFor_ofNat
/-- info: 'BaseN.RadixCodec.trimFor_ofNat_self_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trimFor_ofNat_self_zero

-- **Three recursion equations the compiler generated — pinned here AND allowlisted there.**
--
-- `AGENTS.md` records the trap these exist for: *"`unfold <def>` does not reduce a
-- `match`-def at a variable argument … state the recursion equation as its own `rfl`
-- lemma (`count_succ`) or `cases` on the matched argument first."* These three are that
-- lemma, already in the environment because `digitTail`, `isDigits` and `strip` are
-- structurally recursive `match`-defs, and they are what the proofs above consume.
--
-- **Two registries, two jobs, and an earlier revision of this comment conflated them.**
-- It said "pinned rather than allowlisted"; the `partition` arm then fired on all three.
-- The block measures the footprint; `gatedNames` names the theorems `publicTheorems`
-- finds; `generatedAuxAllowlist` is the partition's other side. An `eq_def` *is* a
-- `thmInfo` in the environment, but `publicTheorems` does not report it, so it cannot be
-- pinned the way a law is. Hence both — and the allowlist entry, with its reason, sits
-- in the `eq_def` group above.
/-- info: 'BaseN.RadixCodec.digitTail.eq_def' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.digitTail.eq_def
/-- info: 'BaseN.RadixCodec.isDigits.eq_def' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigits.eq_def
/-- info: 'BaseN.RadixCodec.strip.eq_def' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixCodec.strip.eq_def

/-! ## `BaseN.RadixTie` — the block isos tied to the fold

The fold machinery (`natVal_*`, `toNat_*`, `beVal_*`) and the
first of the seven ties, base 2's. **Pinned by hand** for the same reason as
`RadixCodec`: `basen` has no generator.

Task 3.2 states the remaining six ties; each adds **two** laws (`→` and `←`), so this
section grows in even steps. The base-2 pair below is the template. -/

/-- info: 'BaseN.RadixTie.bitBlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.bitBlockApply_of_toNat
/-- info: 'BaseN.RadixTie.bitVal_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.bitVal_on
/-- info: 'BaseN.RadixTie.bitValid_of_digitVal_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.bitValid_of_digitVal_two
/-- info: 'BaseN.RadixTie.digitVal_two_of_bitValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_two_of_bitValid
/-- info: 'BaseN.RadixTie.digitVal_two_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_two_shape
/-- info: 'BaseN.RadixTie.natVal_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.natVal_eight
/-- info: 'BaseN.RadixTie.natVal_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.natVal_four
/-- info: 'BaseN.RadixTie.natVal_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.natVal_three
/-- info: 'BaseN.RadixTie.natVal_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.natVal_two
/-- info: 'BaseN.RadixTie.toNat_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_eight
/-- info: 'BaseN.RadixTie.toNat_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_four
/-- info: 'BaseN.RadixTie.toNat_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_nil
/-- info: 'BaseN.RadixTie.toNat_of_bitBlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_bitBlockApply
/-- info: 'BaseN.RadixTie.toNat_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_three
/-- info: 'BaseN.RadixTie.toNat_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_two

/-- info: 'BaseN.RadixTie.digitVal_eight_of_octValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_eight_of_octValid
/-- info: 'BaseN.RadixTie.digitVal_eight_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_eight_shape
/-- info: 'BaseN.RadixTie.digitVal_four_of_quartetValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_four_of_quartetValid
/-- info: 'BaseN.RadixTie.digitVal_four_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_four_shape
/-- info: 'BaseN.RadixTie.octBlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.octBlockApply_of_toNat
/-- info: 'BaseN.RadixTie.octBlockApply_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.octBlockApply_overflow
/-- info: 'BaseN.RadixTie.octBlockApply_domain_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.octBlockApply_domain_iff
/-- info: 'BaseN.RadixTie.octToVal_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.octToVal_bounds
/-- info: 'BaseN.RadixTie.octToVal_on' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.octToVal_on
/-- info: 'BaseN.RadixTie.octValid_of_digitVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.octValid_of_digitVal
/-- info: 'BaseN.RadixTie.quartetBlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.quartetBlockApply_of_toNat
/-- info: 'BaseN.RadixTie.quartetVal_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.quartetVal_bounds
/-- info: 'BaseN.RadixTie.quartetVal_on' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.quartetVal_on
/-- info: 'BaseN.RadixTie.quartetValid_of_digitVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.quartetValid_of_digitVal
/-- info: 'BaseN.RadixTie.toNat_of_octBlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_octBlockApply
/-- info: 'BaseN.RadixTie.toNat_of_quartetBlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_quartetBlockApply

/-- info: 'BaseN.RadixTie.digitVal_sixteen_of_hexNibbleValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_sixteen_of_hexNibbleValid
/-- info: 'BaseN.RadixTie.digitVal_sixteen_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_sixteen_shape
/-- info: 'BaseN.RadixTie.hexBlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.hexBlockApply_of_toNat
/-- info: 'BaseN.RadixTie.hexNibbleValid_of_digitVal_sixteen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.hexNibbleValid_of_digitVal_sixteen
/-- info: 'BaseN.RadixTie.hexToNibble_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.hexToNibble_on
/-- info: 'BaseN.RadixTie.hexToNibble_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.hexToNibble_window
/-- info: 'BaseN.RadixTie.toNat_of_hexBlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_hexBlockApply
/-- info: 'BaseN.RadixTie.digBlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digBlockApply_of_toNat
/-- info: 'BaseN.RadixTie.digBlockApply_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digBlockApply_overflow
/-- info: 'BaseN.RadixTie.digBlockApply_domain_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digBlockApply_domain_iff
/-- info: 'BaseN.RadixTie.digVal_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digVal_bounds
/-- info: 'BaseN.RadixTie.digVal_on' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.digVal_on
/-- info: 'BaseN.RadixTie.digValid_of_digitVal_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digValid_of_digitVal_ten
/-- info: 'BaseN.RadixTie.digitVal_ten_of_digValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_ten_of_digValid
/-- info: 'BaseN.RadixTie.digitVal_ten_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.digitVal_ten_shape
/-- info: 'BaseN.RadixTie.toNat_of_digBlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_digBlockApply
/-- info: 'BaseN.RadixTie.b32BlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.b32BlockApply_of_toNat
/-- info: 'BaseN.RadixTie.b64BlockApply_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.b64BlockApply_of_toNat
/-- info: 'BaseN.RadixTie.beVal_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.beVal_five
/-- info: 'BaseN.RadixTie.beVal_foldl_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.beVal_foldl_eq
/-- info: 'BaseN.RadixTie.beVal_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.beVal_three
/-- info: 'BaseN.RadixTie.toNat_b32_unapply_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_b32_unapply_five
/-- info: 'BaseN.RadixTie.toNat_b64_unapply_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_b64_unapply_three
/-- info: 'BaseN.RadixTie.toNat_of_b32BlockApply_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_b32BlockApply_five
/-- info: 'BaseN.RadixTie.toNat_of_b64BlockApply_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_b64BlockApply_three
/-- info: 'BaseN.RadixTie.toNat_of_b32BlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_b32BlockApply
/-- info: 'BaseN.RadixTie.toNat_of_b64BlockApply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixTie.toNat_of_b64BlockApply
/-- info: 'BaseN.RadixTie.valToB32_eq_byteOfDigitNat' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.valToB32_eq_byteOfDigitNat
/-- info: 'BaseN.RadixTie.valToB64_eq_byteOfDigitNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.valToB64_eq_byteOfDigitNat
/-- info: 'BaseN.Common.upperByte_eq_self_of_not_lower' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Common.upperByte_eq_self_of_not_lower
/-- info: 'BaseN.Common.upperByte_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.upperByte_toNat
/-- info: 'BaseN.Common.upperByte_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.upperByte_lower
/-- info: 'BaseN.Common.upperByte_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.upperByte_idem
/-- info: 'BaseN.Common.upperBytes_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.upperBytes_idem
/-- info: 'BaseN.Common.upperNormalizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Common.upperNormalizer
/-- info: 'BaseN.RadixTie.radixInstances_areRadix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixTie.radixInstances_areRadix
/-- info: 'BaseN.RadixTie.radixInstances_length' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.radixInstances_length
/-- info: 'BaseN.RadixTie.radixInstances_radices' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.RadixTie.radixInstances_radices
/-- info: 'BaseN.RunInstances.runInstances_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runInstances_names
/-- info: 'BaseN.RunInstances.runInstances_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runInstances_length
/-- info: 'BaseN.RunInstances.runInstances_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runInstances_members
/-- info: 'BaseN.RunInstances.runThenTailInstances_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runThenTailInstances_names
/-- info: 'BaseN.RunInstances.runThenTailInstances_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runThenTailInstances_length
/-- info: 'BaseN.RunInstances.runThenTailInstances_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.runThenTailInstances_members
/-- info: 'BaseN.RunInstances.cover_names_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.cover_names_eq
/-- info: 'BaseN.RunInstances.allInstances_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RunInstances.allInstances_cover
/-- info: 'BaseN.RadixCodec.isCanonical_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isCanonical_iff
/-- info: 'BaseN.RadixCodec.isDigitsOnly_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigitsOnly_iff
/-- info: 'BaseN.RadixCodec.isDigitsOnly_implies_isCanonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigitsOnly_implies_isCanonical
/-- info: 'BaseN.RadixCodec.trimFor_isCanonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.trimFor_isCanonical
/-- info: 'BaseN.RadixCodec.readNumeral_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeral_spec
/-- info: 'BaseN.RadixCodec.isCanonical_eq_isReduced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isCanonical_eq_isReduced
/-- info: 'BaseN.RadixCodec.isDigitsOnly_eq_isNumeralSpelling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigitsOnly_eq_isNumeralSpelling
/-- info: 'BaseN.RadixCodec.numeralText_eq_readNumeral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.numeralText_eq_readNumeral
/-- info: 'BaseN.RadixCodec.isDigitsOnly_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.isDigitsOnly_ofNat
/-- info: 'BaseN.RadixCodec.eq_ofNat_of_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.eq_ofNat_of_toNat
/-- info: 'BaseN.RadixCodec.readNumeralDigits_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeralDigits_spec
/-- info: 'BaseN.RadixCodec.readNumeralNat_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeralNat_spec
/-- info: 'BaseN.RadixCodec.readNumeral_rejects_leading_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeral_rejects_leading_zero
/-- info: 'BaseN.RadixCodec.readNumeral_accepts_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeral_accepts_canonical
/-- info: 'BaseN.RadixCodec.readNumeral_rejects_leading_blank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeral_rejects_leading_blank
/-- info: 'BaseN.RadixCodec.readNumeral_rejects_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.RadixCodec.readNumeral_rejects_nil
/-- info: 'BaseN.Base64.b64ThenTail_decodeFull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base64.b64ThenTail_decodeFull
/-- info: 'BaseN.Base32.b32ThenTail_decodeFull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Base32.b32ThenTail_decodeFull

/-! ## `BaseN.Varint` and the digits-served split — a terminator-delimited numeral

`basen-varint-radix`. Two things are pinned here.

**`ServesDigits` vs `IsRadix`.** `IsRadix` now means "positional radix" only; the
alphabet claim moved to `ServesDigits`, which admits radix 128 (total over bytes, no
emitter, no fixed width) without pretending it is an RFC 4648 base. `not_isRadix_128`
is the refutation that keeps the two predicates from being interchangeable — there is
deliberately no coercion, and adding one would let every positional proof be claimed at
128.

**`BaseN.Varint`.** Varint is a **run**, not an eighth radix: a maximal high-bit-set
prefix plus a terminator, folded least-significant-group first. The laws are the run
split and its reassembly (to a *prefix*, not the whole input — a numeral does not own
the byte string after its terminator), the fold and its range bound, the rejection law,
the encoder, and the roundtrip `varintValue (varintEncode n) = some n`.

`varintValue_ne_toNat_128` is the load-bearing one: on `[0x80, 0x80, 0x01]` the
shift-fold gives `16384` and the positional `toNat 128` gives `1`. The two folds agree
at every palindromic group list, so this is the first witness that tells them apart, and
without it a later "simplification" would collapse the fold into the positional one and
still pass every all-equal-group test.
-/

/-- info: 'BaseN.Radix.digitVal_128' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.digitVal_128
/-- info: 'BaseN.Radix.not_isRadix_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.not_isRadix_128
/-- info: 'BaseN.Radix.servesDigits_b128' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Radix.servesDigits_b128
/-- info: 'BaseN.Radix.servesDigits_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Radix.servesDigits_ge2
/-- info: 'BaseN.Radix.servesDigits_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Radix.servesDigits_value
/-- info: 'BaseN.Varint.clear_emit_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.clear_emit_last
/-- info: 'BaseN.Varint.emit_cons_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.emit_cons_cons
/-- info: 'BaseN.Varint.group_emit_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.group_emit_last
/-- info: 'BaseN.Varint.group_emit_snoc_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.group_emit_snoc_high
/-- info: 'BaseN.Varint.group_eq_digitVal' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.group_eq_digitVal
/-- info: 'BaseN.Varint.group_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.group_lt
/-- info: 'BaseN.Varint.high_emit_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.high_emit_snoc
/-- info: 'BaseN.Varint.natGroups_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.natGroups_lt
/-- info: 'BaseN.Varint.natGroups_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.natGroups_ne_nil
/-- info: 'BaseN.Varint.shiftFold_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.shiftFold_cons
/-- info: 'BaseN.Varint.shiftFold_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.shiftFold_lt
/-- info: 'BaseN.Varint.shiftFold_natGroups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.shiftFold_natGroups
/-- info: 'BaseN.Varint.shiftFold_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.shiftFold_singleton
/-- info: 'BaseN.Varint.varintRun_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_emit
/-- info: 'BaseN.Varint.varintRun_member_high' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_member_high
/-- info: 'BaseN.Varint.varintRun_none_of_all_high' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_none_of_all_high
/-- info: 'BaseN.Varint.varintRun_consumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_consumed
/-- info: 'BaseN.Varint.varintRun_consumed_pos' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_consumed_pos
/-- info: 'BaseN.Varint.varintRun_reassemble' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_reassemble
/-- info: 'BaseN.Varint.varintRun_term_clear' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintRun_term_clear
/-- info: 'BaseN.Varint.varintValue_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValue_lt
/-- info: 'BaseN.Varint.varintValue_none_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValue_none_iff
/-- info: 'BaseN.Varint.varintValue_ne_toNat_128' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValue_ne_toNat_128
/-- info: 'BaseN.Varint.varintValue_no_terminator' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintValue_no_terminator
/-- info: 'BaseN.Varint.varintValue_varintEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValue_varintEncode

/-- info: 'BaseN.Varint.varintPass.eq_def' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass.eq_def
/-- info: 'BaseN.Varint.varintPass_cons_clear' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_cons_clear
/-- info: 'BaseN.Varint.varintPass_cons_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_cons_high
/-- info: 'BaseN.Varint.varintPass_isNone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_isNone_iff
/-- info: 'BaseN.Varint.varintPass_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_run
/-- info: 'BaseN.Varint.varintPass_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_stops
/-- info: 'BaseN.Varint.varintPass_value_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintPass_value_arith
/-- info: 'BaseN.Varint.varintValueAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValueAt_eq
/-- info: 'BaseN.Varint.varintValueAt_ne_toNat_128' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValueAt_ne_toNat_128
/-- info: 'BaseN.Varint.varintValueBytes_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BaseN.Varint.varintValueBytes_eq
/-- info: 'BaseN.Varint.varintValueBytes_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BaseN.Varint.varintValueBytes_value

-- BEGIN PINNED gatedNames
/-- The `BaseN.*` names this file pins a `#guard_msgs` block for. Kept in lockstep
with the blocks above by the `coverage` check, which fails on any drift. Written
from the `#print axioms` lines, so it is a record of what is gated rather than a
second list to maintain by hand. -/
def gatedNames : List Lean.Name := [
  `BaseN.Radix.digitVal_128,
  `BaseN.Radix.not_isRadix_128,
  `BaseN.Radix.servesDigits_b128,
  `BaseN.Radix.servesDigits_ge2,
  `BaseN.Radix.servesDigits_value,
  `BaseN.Varint.clear_emit_last,
  `BaseN.Varint.emit_cons_cons,
  `BaseN.Varint.group_eq_digitVal,
  `BaseN.Varint.group_emit_last,
  `BaseN.Varint.group_emit_snoc_high,
  `BaseN.Varint.group_lt,
  `BaseN.Varint.high_emit_snoc,
  `BaseN.Varint.natGroups_lt,
  `BaseN.Varint.natGroups_ne_nil,
  `BaseN.Varint.shiftFold_cons,
  `BaseN.Varint.shiftFold_lt,
  `BaseN.Varint.shiftFold_natGroups,
  `BaseN.Varint.shiftFold_singleton,
  `BaseN.Varint.varintRun_consumed,
  `BaseN.Varint.varintRun_consumed_pos,
  `BaseN.Varint.varintRun_emit,
  `BaseN.Varint.varintRun_member_high,
  `BaseN.Varint.varintRun_none_of_all_high,
  `BaseN.Varint.varintRun_reassemble,
  `BaseN.Varint.varintRun_term_clear,
  `BaseN.Varint.varintPass_cons_clear,
  `BaseN.Varint.varintPass_cons_high,
  `BaseN.Varint.varintPass_isNone_iff,
  `BaseN.Varint.varintPass_run,
  `BaseN.Varint.varintPass_stops,
  `BaseN.Varint.varintPass_value_arith,
  `BaseN.Varint.varintValueAt_eq,
  `BaseN.Varint.varintValueAt_ne_toNat_128,
  `BaseN.Varint.varintValueBytes_eq,
  `BaseN.Varint.varintValueBytes_value,
  `BaseN.Varint.varintValue_none_iff,
  `BaseN.Varint.varintValue_lt,
  `BaseN.Varint.varintValue_ne_toNat_128,
  `BaseN.Varint.varintValue_no_terminator,
  `BaseN.Varint.varintValue_varintEncode,
  `BaseN.Base32.decodeB32Fold_lowercase_eq,
  `BaseN.Base32.decodeB32Fold_of_fixed,
  `BaseN.Base32.strict_rejects_lowercase,
  `BaseN.Base16.upperByte_of_hexDigit,
  `BaseN.Base16.upperBytes_of_encodeHex,
  `BaseN.Base10.Rel_digElem_canonical,
  `BaseN.Base10.Rel_digElem_len,
  `BaseN.Base10.decodeFull_B10_char,
  `BaseN.Base10.decodeFull_canonical,
  `BaseN.Base10.decode_encode_inverse,
  `BaseN.Base10.digBlockApply_unapply,
  `BaseN.Base10.digBlockIso_law,
  `BaseN.Base10.digBlockUnapply_digits,
  `BaseN.Base10.digConsumesByte,
  `BaseN.Base10.digDecodeFull_unambiguous,
  `BaseN.Base10.digDigit_valid_of_byte,
  `BaseN.Base10.digElem_encode_ne_none,
  `BaseN.Base10.digElem_functional,
  `BaseN.Base10.digElem_unambiguous,
  `BaseN.Base10.digVal_toByte_valToDig,
  `BaseN.Base10.digVal_valToDig,
  `BaseN.Base10.digValid_of_decide,
  `BaseN.Base10.dig_decompose_unique,
  `BaseN.Base10.dig_sum_eq,
  `BaseN.Base10.encodeDig_canonical,
  `BaseN.Base10.encodeDig_injective_eq,
  `BaseN.Base10.encodeDig_ne_none,
  `BaseN.Base10.encode_injective,
  `BaseN.Base10.rejects_invalid_byte,
  `BaseN.Base10.rejects_overflow,
  `BaseN.Base10.rejects_single_char,
  `BaseN.Base10.relDig_unambiguous,
  `BaseN.Base10.roundtrip,
  `BaseN.Base10.valToDig_digVal_of_valid,
  `BaseN.Base10.valToDig_lt_256,
  `BaseN.Base10.valToDig_valid,
  `BaseN.Base16.Rel_hexElem_canonical,
  `BaseN.Base16.Rel_hexElem_len,
  `BaseN.Base16.decodeFull_B16_char,
  `BaseN.Base16.decodeFull_canonical,
  `BaseN.Base16.decodeHexFold_lowercase_eq,
  `BaseN.Base16.decodeHexFold_of_fixed,
  `BaseN.Base16.decode_encode_inverse,
  `BaseN.Base16.decodes_6F,
  `BaseN.Base16.encodeHex_6F,
  `BaseN.Base16.encodeHex_canonical,
  `BaseN.Base16.encodeHex_injective_eq,
  `BaseN.Base16.encodeHex_ne_none,
  `BaseN.Base16.encode_injective,
  `BaseN.Base16.hexBlockApply_unapply,
  `BaseN.Base16.hexBlockIso_law,
  `BaseN.Base16.hexBlockUnapply_digits,
  `BaseN.Base16.hexConsumesByte,
  `BaseN.Base16.hexDecodeFull_unambiguous,
  `BaseN.Base16.hexDigit_valid_of_byte,
  `BaseN.Base16.hexElem_encode_ne_none,
  `BaseN.Base16.hexElem_functional,
  `BaseN.Base16.hexElem_unambiguous,
  `BaseN.Base16.hexNibbleValid_of_decide,
  `BaseN.Base16.hexToNibble_digit,
  `BaseN.Base16.hexToNibble_nibbleToHex,
  `BaseN.Base16.hexToNibble_range,
  `BaseN.Base16.hexToNibble_toByte_nibbleToHex,
  `BaseN.Base16.hexToNibble_upper,
  `BaseN.Base16.hex_decompose_unique,
  `BaseN.Base16.nibbleToHex_hexToNibble_of_valid,
  `BaseN.Base16.nibbleToHex_lt_256,
  `BaseN.Base16.nibbleToHex_valid,
  `BaseN.Base16.rejects_invalid_byte,
  `BaseN.Base16.rejects_lowercase,
  `BaseN.Base16.rejects_lowercase_even_arity,
  `BaseN.Base16.rejects_single_char,
  `BaseN.Base16.relHex_unambiguous,
  `BaseN.Base16.roundtrip,
  `BaseN.Base2.Rel_bitElem_canonical,
  `BaseN.Base2.Rel_bitElem_len,
  `BaseN.Base2.bitAt_le_one,
  `BaseN.Base2.bitBlockApply_unapply,
  `BaseN.Base2.bitBlockIso_law,
  `BaseN.Base2.bitBlockUnapply_digits,
  `BaseN.Base2.bitConsumesByte,
  `BaseN.Base2.bitDecodeFull_unambiguous,
  `BaseN.Base2.bitDigit_valid_of_byte,
  `BaseN.Base2.bitElem_encode_ne_none,
  `BaseN.Base2.bitElem_functional,
  `BaseN.Base2.bitElem_unambiguous,
  `BaseN.Base2.bitVal_toByte_valToBit,
  `BaseN.Base2.bitVal_valToBit,
  `BaseN.Base2.bitValid_of_decide,
  `BaseN.Base2.bitsVal_bitsOf,
  `BaseN.Base2.bits_decompose_unique,
  `BaseN.Base2.decodeFull_B2_char,
  `BaseN.Base2.decodeFull_canonical,
  `BaseN.Base2.decode_encode_inverse,
  `BaseN.Base2.encodeBit_canonical,
  `BaseN.Base2.encodeBit_injective_eq,
  `BaseN.Base2.encodeBit_ne_none,
  `BaseN.Base2.encode_injective,
  `BaseN.Base2.rejects_invalid_byte,
  `BaseN.Base2.rejects_single_char,
  `BaseN.Base2.relBit_unambiguous,
  `BaseN.Base2.roundtrip,
  `BaseN.Base2.valToBit_bitVal_of_valid,
  `BaseN.Base2.valToBit_lt_256,
  `BaseN.Base2.valToBit_valid,
  `BaseN.Base32.Rel_b32BlockElem_canonical,
  `BaseN.Base32.Rel_b32BlockElem_len,
  `BaseN.Base32.Rel_b32BlockElem_not_tail,
  `BaseN.Base32.Rel_b32BlockElem_size,
  `BaseN.Base32.Rel_b32TailElem_first_char,
  `BaseN.Base32.Rel_b32TailElem_has_pad,
  `BaseN.Base32.Rel_b32TailElem_len,
  `BaseN.Base32.Rel_b32TailElem_pad_pos,
  `BaseN.Base32.Rel_b32TailElem_size,
  `BaseN.Base32.b32BlockApply_b32MZTGMZR_chars,
  `BaseN.Base32.b32BlockApply_b32MZTGN_chars,
  `BaseN.Base32.b32BlockApply_b32MZTR_chars,
  `BaseN.Base32.b32BlockApply_b32Mz_chars,
  `BaseN.Base32.b32BlockConsumesByte,
  `BaseN.Base32.b32BlockDecodeFull_unambiguous,
  `BaseN.Base32.b32BlockDecodeLenient_unapply_pair,
  `BaseN.Base32.b32BlockDecodeLenient_unapply_quad,
  `BaseN.Base32.b32BlockDecodeLenient_unapply_quintet,
  `BaseN.Base32.b32BlockDecodeLenient_unapply_single,
  `BaseN.Base32.b32BlockDecodeLenient_unapply_triple,
  `BaseN.Base32.b32BlockElem_encode_ne_none,
  `BaseN.Base32.b32BlockElem_functional,
  `BaseN.Base32.b32BlockElem_unambiguous,
  `BaseN.Base32.b32BlockIso_law,
  `BaseN.Base32.b32BlockRunOfBoundary,
  `BaseN.Base32.b32BlockUnapply_chars,
  `BaseN.Base32.b32BlockUnapply_len5,
  `BaseN.Base32.b32BlockUnapply_len8,
  `BaseN.Base32.b32BlockUnapply_total,
  `BaseN.Base32.b32BoundaryPin,
  `BaseN.Base32.b32BytesOf_ofBytes,
  `BaseN.Base32.b32BytesOf_tail1_eq,
  `BaseN.Base32.b32Char_pad_false,
  `BaseN.Base32.b32MZTGMZR_chars,
  `BaseN.Base32.b32MZTGN_chars,
  `BaseN.Base32.b32MZTR_chars,
  `BaseN.Base32.b32Mz_chars,
  `BaseN.Base32.b32OfBytes_bytesOf,
  `BaseN.Base32.b32OrPad_of_valid,
  `BaseN.Base32.b32OrPad_pad,
  `BaseN.Base32.b32OrPad_toByte_valToB32,
  `BaseN.Base32.b32Split_blocks_tail,
  `BaseN.Base32.b32Split_ofBytes_ofBytes,
  `BaseN.Base32.b32Split_ofBytes_shape_bounds,
  `BaseN.Base32.b32Split_shape,
  `BaseN.Base32.b32Tail1_pad_bits,
  `BaseN.Base32.b32Tail1_pad_bits_mod4,
  `BaseN.Base32.b32Tail2_pad_bits,
  `BaseN.Base32.b32Tail2_pad_bits_mod16,
  `BaseN.Base32.b32Tail3_pad_bits,
  `BaseN.Base32.b32Tail3_pad_bits_mod2,
  `BaseN.Base32.b32Tail4_pad_bits,
  `BaseN.Base32.b32Tail4_pad_bits_mod8,
  `BaseN.Base32.b32TailApply_b32MZTGMZR_chars,
  `BaseN.Base32.b32TailApply_b32MZTGN_chars,
  `BaseN.Base32.b32TailApply_b32MZTR_chars,
  `BaseN.Base32.b32TailApply_b32Mz_chars,
  `BaseN.Base32.b32TailBlock_canonical,
  `BaseN.Base32.b32TailConsumesByte,
  `BaseN.Base32.b32TailDecodeFull_unambiguous,
  `BaseN.Base32.b32TailElem_encode_ne_none,
  `BaseN.Base32.b32TailElem_functional,
  `BaseN.Base32.b32TailElem_unambiguous,
  `BaseN.Base32.b32TailIso_law,
  `BaseN.Base32.b32TailUnapply_len14,
  `BaseN.Base32.b32ToVal_valToB32,
  `BaseN.Base32.b32Valid_of_decide,
  `BaseN.Base32.byte0Of,
  `BaseN.Base32.byte1Of,
  `BaseN.Base32.byte2Of,
  `BaseN.Base32.byte3Of,
  `BaseN.Base32.byte4Of,
  `BaseN.Base32.decodeFullB32TailOfEncode,
  `BaseN.Base32.decodeFullB32_arity,
  `BaseN.Base32.decodeFullB32_char,
  `BaseN.Base32.decodeFullB32_char_via_type,
  `BaseN.Base32.decodeFullB32_consumed_alphabet,
  `BaseN.Base32.decodeFullB32_conv,
  `BaseN.Base32.decodeFullB32_mem_encode,
  `BaseN.Base32.decodeFullB32_reject_MYAAAA,
  `BaseN.Base32.decodeFullB32_reject_MZ,
  `BaseN.Base32.decodeFullB32_reject_MZTGMZR,
  `BaseN.Base32.decodeFullB32_reject_MZTGN,
  `BaseN.Base32.decodeFullB32_reject_MZTR,
  `BaseN.Base32.decodeFullB32_reject_arity,
  `BaseN.Base32.decodeFullB32_reject_bad_length,
  `BaseN.Base32.decodeFullB32_reject_first_invalid,
  `BaseN.Base32.decodeFullB32_reject_invalid_at,
  `BaseN.Base32.decodeFullB32_reject_invalid_char,
  `BaseN.Base32.decodeFullB32_reject_of_pad_and_tail,
  `BaseN.Base32.decodeFullB32_reject_pad_at_low_slot,
  `BaseN.Base32.decodeFullB32_reject_pad_first,
  `BaseN.Base32.decodeFullB32_roundtrip,
  `BaseN.Base32.decodeFullB32_some,
  `BaseN.Base32.decodeFullB32_spine,
  `BaseN.Base32.decodeFull_b32Tail_suffix_cons,
  `BaseN.Base32.decodeFull_b32Tail_suffix_nil,
  `BaseN.Base32.decodeFull_cast,
  `BaseN.Base32.encodeB32'_ne_none,
  `BaseN.Base32.encodeB32Block_nopad,
  `BaseN.Base32.encodeB32Tail_has_pad,
  `BaseN.Base32.encodeB32Tail_len,
  `BaseN.Base32.encodeB32Tail_ne_none,
  `BaseN.Base32.encodeB32Tail_of_rel,
  `BaseN.Base32.encodeB32_canonical,
  `BaseN.Base32.encodeB32_injective,
  `BaseN.Base32.encodeB32_injective_eq,
  `BaseN.Base32.encodeB32_ne_none,
  `BaseN.Base32.not_rel_b32BlockElem_of_pad,
  `BaseN.Base32.not_rel_b32TailElem_of_apply_none,
  `BaseN.Base32.prepend_concat_prefix_cast,
  `BaseN.Base32.prepend_concat_suffix,
  `BaseN.Base32.relB32Block_len,
  `BaseN.Base32.relB32Block_len5,
  `BaseN.Base32.relB32Block_unambiguous,
  `BaseN.Base32.relB32Tail_len,
  `BaseN.Base32.relB32Tail_unambiguous,
  `BaseN.Base32.valToB32_b32ToVal_of_valid,
  `BaseN.Base32.valToB32_lt_256,
  `BaseN.Base32.valToB32_not_pad,
  `BaseN.Base32.valToB32_valid,
  `BaseN.Base4.Rel_quartetElem_canonical,
  `BaseN.Base4.Rel_quartetElem_len,
  `BaseN.Base4.decodeFull_B4_char,
  `BaseN.Base4.decodeFull_canonical,
  `BaseN.Base4.decode_encode_inverse,
  `BaseN.Base4.encodeQuartet_canonical,
  `BaseN.Base4.encodeQuartet_injective_eq,
  `BaseN.Base4.encodeQuartet_ne_none,
  `BaseN.Base4.encode_injective,
  `BaseN.Base4.quartetAt_le,
  `BaseN.Base4.quartetBlockApply_unapply,
  `BaseN.Base4.quartetBlockIso_law,
  `BaseN.Base4.quartetBlockUnapply_digits,
  `BaseN.Base4.quartetConsumesByte,
  `BaseN.Base4.quartetDecodeFull_unambiguous,
  `BaseN.Base4.quartetDigit_valid_of_byte,
  `BaseN.Base4.quartetElem_encode_ne_none,
  `BaseN.Base4.quartetElem_functional,
  `BaseN.Base4.quartetElem_unambiguous,
  `BaseN.Base4.quartetVal_toByte_valToQuartet,
  `BaseN.Base4.quartetVal_valToQuartet,
  `BaseN.Base4.quartetValid_of_decide,
  `BaseN.Base4.quartetsVal_quartetsOf,
  `BaseN.Base4.quartets_decompose_unique,
  `BaseN.Base4.rejects_invalid_byte,
  `BaseN.Base4.rejects_single_char,
  `BaseN.Base4.relQuartet_unambiguous,
  `BaseN.Base4.roundtrip,
  `BaseN.Base4.valToQuartet_lt_256,
  `BaseN.Base4.valToQuartet_quartetVal_of_valid,
  `BaseN.Base4.valToQuartet_valid,
  `BaseN.Base64.Rel_b64BlockElem_canonical,
  `BaseN.Base64.Rel_b64BlockElem_len,
  `BaseN.Base64.Rel_b64BlockElem_not_tail,
  `BaseN.Base64.Rel_b64BlockElem_size,
  `BaseN.Base64.Rel_b64TailElem_first_char,
  `BaseN.Base64.Rel_b64TailElem_has_pad,
  `BaseN.Base64.Rel_b64TailElem_len,
  `BaseN.Base64.Rel_b64TailElem_pad_pos,
  `BaseN.Base64.Rel_b64TailElem_size,
  `BaseN.Base64.b64BlockApply_b64Zh_chars,
  `BaseN.Base64.b64BlockApply_b64Zm9_chars,
  `BaseN.Base64.b64BlockConsumesByte,
  `BaseN.Base64.b64BlockDecodeFull_unambiguous,
  `BaseN.Base64.b64BlockDecodeLenient_unapply_pair,
  `BaseN.Base64.b64BlockDecodeLenient_unapply_single,
  `BaseN.Base64.b64BlockDecodeLenient_unapply_triple,
  `BaseN.Base64.b64BlockElem_encode_ne_none,
  `BaseN.Base64.b64BlockElem_functional,
  `BaseN.Base64.b64BlockElem_unambiguous,
  `BaseN.Base64.b64BlockIso_law,
  `BaseN.Base64.b64BlockRunOfBoundary,
  `BaseN.Base64.b64BlockUnapply_len3,
  `BaseN.Base64.b64BlockUnapply_one,
  `BaseN.Base64.b64BlockUnapply_two,
  `BaseN.Base64.b64BoundaryPin,
  `BaseN.Base64.b64BytesOf_ofBytes,
  `BaseN.Base64.b64BytesOf_tail1_eq,
  `BaseN.Base64.b64Char_pad_false,
  `BaseN.Base64.b64OfBytes_bytesOf,
  `BaseN.Base64.b64OrPad_of_valid,
  `BaseN.Base64.b64OrPad_pad,
  `BaseN.Base64.b64Split_blocks_tail,
  `BaseN.Base64.b64Split_ofBytes_ofBytes,
  `BaseN.Base64.b64Split_ofBytes_shape_bounds,
  `BaseN.Base64.b64Split_shape,
  `BaseN.Base64.b64Tail1_pad_bits,
  `BaseN.Base64.b64Tail1_pad_bits_mod16,
  `BaseN.Base64.b64Tail2_pad_bits,
  `BaseN.Base64.b64Tail2_pad_bits_mod4,
  `BaseN.Base64.b64TailApply_b64Zh_chars,
  `BaseN.Base64.b64TailApply_b64Zm9_chars,
  `BaseN.Base64.b64TailBlock_canonical,
  `BaseN.Base64.b64TailConsumesByte,
  `BaseN.Base64.b64TailDecodeFull_unambiguous,
  `BaseN.Base64.b64TailElem_encode_ne_none,
  `BaseN.Base64.b64TailElem_functional,
  `BaseN.Base64.b64TailElem_unambiguous,
  `BaseN.Base64.b64TailIso_law,
  `BaseN.Base64.b64TailUnapply_len12,
  `BaseN.Base64.b64ToVal_valToB64,
  `BaseN.Base64.b64Valid_of_decide,
  `BaseN.Base64.b64Zh_chars,
  `BaseN.Base64.b64Zm9_chars,
  `BaseN.Base64.byte0Of,
  `BaseN.Base64.byte1Of,
  `BaseN.Base64.byte2Of,
  `BaseN.Base64.decodeFullB64TailOfEncode,
  `BaseN.Base64.decodeFullB64_arity,
  `BaseN.Base64.decodeFullB64_block_region,
  `BaseN.Base64.decodeFullB64_char,
  `BaseN.Base64.decodeFullB64_char_via_type,
  `BaseN.Base64.decodeFullB64_consumed_alphabet,
  `BaseN.Base64.decodeFullB64_conv,
  `BaseN.Base64.decodeFullB64_mem_encode,
  `BaseN.Base64.decodeFullB64_reject_ZgAAAA,
  `BaseN.Base64.decodeFullB64_reject_arity,
  `BaseN.Base64.decodeFullB64_reject_b64Zh,
  `BaseN.Base64.decodeFullB64_reject_b64Zm9,
  `BaseN.Base64.decodeFullB64_reject_bad_length,
  `BaseN.Base64.decodeFullB64_reject_first_invalid,
  `BaseN.Base64.decodeFullB64_reject_invalid_at,
  `BaseN.Base64.decodeFullB64_reject_invalid_char,
  `BaseN.Base64.decodeFullB64_reject_pad_at_low_slot,
  `BaseN.Base64.decodeFullB64_reject_pad_first,
  `BaseN.Base64.decodeFullB64_roundtrip,
  `BaseN.Base64.decodeFullB64_some,
  `BaseN.Base64.decodeFullB64_spine,
  `BaseN.Base64.decodeFull_b64Tail_suffix_cons,
  `BaseN.Base64.decodeFull_b64Tail_suffix_nil,
  `BaseN.Base64.decodeFull_cast,
  `BaseN.Base64.encodeB64'_ne_none,
  `BaseN.Base64.encodeB64Block_nopad,
  `BaseN.Base64.encodeB64Tail_has_pad,
  `BaseN.Base64.encodeB64Tail_len,
  `BaseN.Base64.encodeB64Tail_ne_none,
  `BaseN.Base64.encodeB64Tail_of_rel,
  `BaseN.Base64.encodeB64_canonical,
  `BaseN.Base64.encodeB64_injective,
  `BaseN.Base64.encodeB64_injective_eq,
  `BaseN.Base64.encodeB64_ne_none,
  `BaseN.Base64.not_rel_b64BlockElem_of_pad,
  `BaseN.Base64.not_rel_b64TailElem_of_apply_none,
  `BaseN.Base64.prepend_concat_prefix_cast,
  `BaseN.Base64.prepend_concat_suffix,
  `BaseN.Base64.relB64Block_len,
  `BaseN.Base64.relB64Block_len3,
  `BaseN.Base64.relB64Block_unambiguous,
  `BaseN.Base64.relB64Tail_len,
  `BaseN.Base64.relB64Tail_unambiguous,
  `BaseN.Base64.valToB64_b64ToVal_of_valid,
  `BaseN.Base64.valToB64_lt_256,
  `BaseN.Base64.valToB64_not_pad,
  `BaseN.Base64.valToB64_valid,
  `BaseN.Base8.Rel_octElem_canonical,
  `BaseN.Base8.Rel_octElem_len,
  `BaseN.Base8.decodeFull_B8_char,
  `BaseN.Base8.decodeFull_canonical,
  `BaseN.Base8.decode_encode_inverse,
  `BaseN.Base8.encodeOct_canonical,
  `BaseN.Base8.encodeOct_injective_eq,
  `BaseN.Base8.encodeOct_ne_none,
  `BaseN.Base8.encode_injective,
  `BaseN.Base8.octBlockApply_unapply,
  `BaseN.Base8.octBlockIso_law,
  `BaseN.Base8.octBlockUnapply_digits,
  `BaseN.Base8.octConsumesByte,
  `BaseN.Base8.octDecodeFull_unambiguous,
  `BaseN.Base8.octDigit_valid_of_byte,
  `BaseN.Base8.octElem_encode_ne_none,
  `BaseN.Base8.octElem_functional,
  `BaseN.Base8.octElem_unambiguous,
  `BaseN.Base8.octToVal_ofNat_valToOct,
  `BaseN.Base8.octToVal_valToOct,
  `BaseN.Base8.octValid_of_decide,
  `BaseN.Base8.oct_decompose_unique,
  `BaseN.Base8.oct_sum_eq,
  `BaseN.Base8.rejects_invalid_byte,
  `BaseN.Base8.rejects_overflow,
  `BaseN.Base8.rejects_single_char,
  `BaseN.Base8.relOct_unambiguous,
  `BaseN.Base8.roundtrip,
  `BaseN.Base8.valToOct_lt_256,
  `BaseN.Base8.valToOct_octToVal_of_valid,
  `BaseN.Base8.valToOct_valid,
  `BaseN.Common.Functional_count_satisfy,
  `BaseN.Common.Functional_iso,
  `BaseN.Common.Functional_satisfy,
  `BaseN.Common.Productive_count_satisfy_succ,
  `BaseN.Common.Productive_count_succ,
  `BaseN.Common.Productive_iso,
  `BaseN.Common.Productive_satisfy,
  `BaseN.Common.Productive_seq_left,
  `BaseN.Common.Rel_count_satisfy_forall,
  `BaseN.Common.Rel_count_satisfy_len,
  `BaseN.Common.Rel_count_satisfy_length,
  `BaseN.Common.Rel_count_satisfy_ofFn,
  `BaseN.Common.Unambiguous_iso,
  `BaseN.Common.Unambiguous_satisfy,
  `BaseN.Common.bdrop_concat,
  `BaseN.Common.concat_eq_drop_prepend,
  `BaseN.Common.consumesByte_count_satisfy_succ,
  `BaseN.Common.count_satisfy_encode_ne_none,
  `BaseN.Common.count_satisfy_unambiguous,
  `BaseN.Common.decodeRepeat_nil_mem_eq_id,
  `BaseN.Common.decodeRepeat_prefix_concat,
  `BaseN.Common.encodeRepeat_of_rel,
  `BaseN.Common.encode_satisfy_ne_none,
  `BaseN.Common.encode_seq_ne_none,
  `BaseN.Common.head?_eq_some_of_mem_eq,
  `BaseN.Common.nat_lt_four,
  `BaseN.Common.relRepeat_block_len,
  `BaseN.Common.relRepeat_forall,
  `BaseN.Common.relRepeat_functional,
  `BaseN.Radix.byteOfDigitNat_eq,
  `BaseN.Radix.byteOfDigitNat_lt,
  `BaseN.Radix.byteOfDigit_inj,
  `BaseN.Radix.byteOfDigit_toNat,
  `BaseN.Radix.byteOfDigit_toNat_eq,
  `BaseN.Radix.digitVal_byteOfDigit,
  `BaseN.Radix.digitVal_byteOfDigit_10,
  `BaseN.Radix.digitVal_byteOfDigit_16,
  `BaseN.Radix.digitVal_byteOfDigit_2,
  `BaseN.Radix.digitVal_byteOfDigit_32,
  `BaseN.Radix.digitVal_byteOfDigit_4,
  `BaseN.Radix.digitVal_byteOfDigit_64,
  `BaseN.Radix.digitVal_byteOfDigit_8,
  `BaseN.Radix.digitVal_eq,
  `BaseN.Radix.inWin_eq_false,
  `BaseN.Radix.inWin_eq_true,
  `BaseN.Radix.inWin_iff,
  `BaseN.Radix.isRadix_ge2,
  `BaseN.Radix.isRadix_le64,
  `BaseN.Radix.natDigits_eq,
  `BaseN.Radix.natDigits_eq_nil,
  `BaseN.Radix.natDigits_head_ne_zero,
  `BaseN.Radix.natDigits_lt,
  `BaseN.Radix.natDigits_mul,
  `BaseN.Radix.natDigits_ne_nil,
  `BaseN.Radix.natVal_append,
  `BaseN.Radix.natVal_natDigits,
  `BaseN.Radix.ofNat_head_ne_zero,
  `BaseN.Radix.toNat_cons_none,
  `BaseN.Radix.toNat_cons_some,
  `BaseN.Radix.toNat_map_byteOfDigit,
  `BaseN.Radix.toNat_ofNat,
  `BaseN.RadixAlphabets.b64_class,
  `BaseN.RadixAlphabets.digitVal_eight,
  `BaseN.RadixAlphabets.digitVal_four,
  `BaseN.RadixAlphabets.digitVal_sixteen,
  `BaseN.RadixAlphabets.digitVal_sixtyfour,
  `BaseN.RadixAlphabets.digitVal_ten,
  `BaseN.RadixAlphabets.digitVal_thirtytwo,
  `BaseN.RadixAlphabets.digitVal_two,
  `BaseN.RadixCodec.acceptsDigitZero_iff,
  `BaseN.RadixCodec.blank_free_of_not_any,
  `BaseN.RadixCodec.bool_eq_false_of_ne_true,
  `BaseN.RadixCodec.bridge_10,
  `BaseN.RadixCodec.bridge_16,
  `BaseN.RadixCodec.bridge_2,
  `BaseN.RadixCodec.bridge_32,
  `BaseN.RadixCodec.bridge_4,
  `BaseN.RadixCodec.bridge_48,
  `BaseN.RadixCodec.bridge_64,
  `BaseN.RadixCodec.bridge_8,
  `BaseN.RadixCodec.byteOfDigitNat_16,
  `BaseN.RadixCodec.byteOfDigitNat_32,
  `BaseN.RadixCodec.byteOfDigitNat_64,
  `BaseN.RadixCodec.byteOfDigitNat_bounded,
  `BaseN.RadixCodec.byteOfDigitNat_ne_32,
  `BaseN.RadixCodec.byteOfDigitNat_ne_32',
  `BaseN.RadixCodec.byteOfDigitNat_nonPow,
  `BaseN.RadixCodec.byteOfDigit_ne_32,
  `BaseN.RadixCodec.byteOfDigit_toNat_ne_32,
  `BaseN.RadixCodec.byteOfDigit_toNat_val,
  `BaseN.RadixCodec.byteOfDigit_zero_ne_blank,
  `BaseN.RadixCodec.byteOfDigit_zero_ne_blank_nat,
  `BaseN.RadixCodec.digitTail_cons_ne,
  `BaseN.RadixCodec.digitTail_cons_zero,
  `BaseN.RadixCodec.digitTail_head_ne_zero,
  `BaseN.RadixCodec.digitTail_idem,
  `BaseN.RadixCodec.digitVal_byteOfDigit_zero,
  `BaseN.RadixCodec.digitVal_eq_none_of_blank,
  `BaseN.RadixCodec.digitVal_getD_lt,
  `BaseN.RadixCodec.digitVal_lt_of_some,
  `BaseN.RadixCodec.digitVal_some_byteOfDigit,
  `BaseN.RadixCodec.dropLast_ne_nil,
  `BaseN.RadixCodec.dropWhile_idem,
  `BaseN.RadixCodec.eq_map_byteOfDigit,
  `BaseN.RadixCodec.exists_blank_iff,
  `BaseN.RadixCodec.exists_blank_of_strip_nil_not_spelling,
  `BaseN.RadixCodec.fixed_eq_ofNat,
  `BaseN.RadixCodec.fixed_is_numeral,
  `BaseN.RadixCodec.head_append_singleton,
  `BaseN.RadixCodec.head_or_some_ne,
  `BaseN.RadixCodec.head_val_ne_zero,
  `BaseN.RadixCodec.isBlank_eq_true_iff,
  `BaseN.RadixCodec.isDigits_cons,
  `BaseN.RadixCodec.isDigits_false_of_mem_blank,
  `BaseN.RadixCodec.isDigits_iff,
  `BaseN.RadixCodec.isDigits_of_toNat,
  `BaseN.RadixCodec.isDigits_strip_false,
  `BaseN.RadixCodec.beq_false_iff_ne,
  `BaseN.RadixCodec.beq_true_iff_eq,
  `BaseN.RadixCodec.isZeroDigit_eq_true_iff,
  `BaseN.RadixCodec.isZeroDigit_not_blank,
  `BaseN.RadixCodec.isZeroDigit_ofNat_zero,
  `BaseN.RadixCodec.isZeroDigit_zero_val,
  `BaseN.RadixCodec.isZeroSpelling_cons,
  `BaseN.RadixCodec.isZeroSpelling_cons_blank,
  `BaseN.RadixCodec.isZeroSpelling_cons_zeros,
  `BaseN.RadixCodec.isZeroSpelling_nil,
  `BaseN.RadixCodec.isZeroSpelling_ofNat_zero,
  `BaseN.RadixCodec.isZeroSpelling_of_blank_free,
  `BaseN.RadixCodec.isZeroSpelling_of_strip_nil_blank_free,
  `BaseN.RadixCodec.isZeroSpelling_of_strip_nil_no_blank,
  `BaseN.RadixCodec.isZeroZeros_all,
  `BaseN.RadixCodec.isZeroZeros_blank_free,
  `BaseN.RadixCodec.isZeroZeros_cons,
  `BaseN.RadixCodec.isZeroZeros_ofNat_zero,
  `BaseN.RadixCodec.isZeroZeros_spelling,
  `BaseN.RadixCodec.isZeroZeros_tail,
  `BaseN.RadixCodec.map_val_eq_ofNat,
  `BaseN.RadixCodec.natVal_div,
  `BaseN.RadixCodec.natVal_eq_zero,
  `BaseN.RadixCodec.natVal_inj_head,
  `BaseN.RadixCodec.natVal_mod,
  `BaseN.RadixCodec.natVal_pos,
  `BaseN.RadixCodec.natVal_snoc,
  `BaseN.RadixCodec.normF_def,
  `BaseN.RadixCodec.normF_idem,
  `BaseN.RadixCodec.normF_of_trim,
  `BaseN.RadixCodec.not_zeroSpelling_append_blank,
  `BaseN.RadixCodec.ofNat_digitTail,
  `BaseN.RadixCodec.ofNat_dropWhile_blank,
  `BaseN.RadixCodec.ofNat_head_not_zeroD,
  `BaseN.RadixCodec.ofNat_isBlank_false,
  `BaseN.RadixCodec.ofNat_isDigits,
  `BaseN.RadixCodec.ofNat_ne_nil,
  `BaseN.RadixCodec.ofNat_zero_digitTail,
  `BaseN.RadixCodec.ofNat_zero_dropWhile,
  `BaseN.RadixCodec.ofNat_zero_eq,
  `BaseN.RadixCodec.ofNat_zero_head,
  `BaseN.RadixCodec.ofNat_zero_ne_nil,
  `BaseN.RadixCodec.out_of_alphabet_rejected,
  `BaseN.RadixCodec.strip_append_blank,
  `BaseN.RadixCodec.strip_append_keep,
  `BaseN.RadixCodec.strip_cons,
  `BaseN.RadixCodec.strip_digits_value_ne_zero,
  `BaseN.RadixCodec.strip_eq_self,
  `BaseN.RadixCodec.strip_head,
  `BaseN.RadixCodec.strip_idem,
  `BaseN.RadixCodec.strip_length_le,
  `BaseN.RadixCodec.strip_nil_all,
  `BaseN.RadixCodec.strip_nil_all',
  `BaseN.RadixCodec.strip_nil_of_spelling,
  `BaseN.RadixCodec.strip_ofNat,
  `BaseN.RadixCodec.strip_singleton,
  `BaseN.RadixCodec.strip_skip,
  `BaseN.RadixCodec.strip_subset,
  `BaseN.RadixCodec.three_spellings,
  `BaseN.RadixCodec.three_spellings_ten,
  `BaseN.RadixCodec.three_spellings_zero,
  `BaseN.RadixCodec.toNat_isSome_of_isDigits,
  `BaseN.RadixCodec.toNat_map_val,
  `BaseN.RadixCodec.toNat_none_of_mem_blank,
  `BaseN.RadixCodec.toNat_none_of_not_digits,
  `BaseN.RadixCodec.trailing_blank_rejected,
  `BaseN.RadixCodec.trailing_data_rejected,
  `BaseN.RadixCodec.trimFor_idem,
  `BaseN.RadixCodec.trimFor_none_toNat_none,
  `BaseN.RadixCodec.trimFor_ofNat,
  `BaseN.RadixCodec.trimFor_ofNat_self_zero,
  `BaseN.RadixTie.b32BlockApply_of_toNat,
  `BaseN.RadixTie.b64BlockApply_of_toNat,
  `BaseN.RadixTie.beVal_five,
  `BaseN.RadixTie.beVal_foldl_eq,
  `BaseN.RadixTie.beVal_three,
  `BaseN.RadixTie.bitBlockApply_of_toNat,
  `BaseN.RadixTie.bitVal_on,
  `BaseN.RadixTie.bitValid_of_digitVal_two,
  `BaseN.RadixTie.digBlockApply_of_toNat,
  `BaseN.RadixTie.digBlockApply_overflow,
  `BaseN.RadixTie.digBlockApply_domain_iff,
  `BaseN.RadixTie.digVal_bounds,
  `BaseN.RadixTie.digVal_on,
  `BaseN.RadixTie.digValid_of_digitVal_ten,
  `BaseN.RadixTie.digitVal_eight_of_octValid,
  `BaseN.RadixTie.digitVal_eight_shape,
  `BaseN.RadixTie.digitVal_four_of_quartetValid,
  `BaseN.RadixTie.digitVal_four_shape,
  `BaseN.RadixTie.digitVal_sixteen_of_hexNibbleValid,
  `BaseN.RadixTie.digitVal_sixteen_shape,
  `BaseN.RadixTie.digitVal_ten_of_digValid,
  `BaseN.RadixTie.digitVal_ten_shape,
  `BaseN.RadixTie.digitVal_two_of_bitValid,
  `BaseN.RadixTie.digitVal_two_shape,
  `BaseN.RadixTie.hexBlockApply_of_toNat,
  `BaseN.RadixTie.hexNibbleValid_of_digitVal_sixteen,
  `BaseN.RadixTie.hexToNibble_on,
  `BaseN.RadixTie.hexToNibble_window,
  `BaseN.RadixTie.natVal_eight,
  `BaseN.RadixTie.natVal_four,
  `BaseN.RadixTie.natVal_three,
  `BaseN.RadixTie.natVal_two,
  `BaseN.RadixTie.octBlockApply_of_toNat,
  `BaseN.RadixTie.octBlockApply_overflow,
  `BaseN.RadixTie.octBlockApply_domain_iff,
  `BaseN.RadixTie.octToVal_bounds,
  `BaseN.RadixTie.octToVal_on,
  `BaseN.RadixTie.octValid_of_digitVal,
  `BaseN.RadixTie.quartetBlockApply_of_toNat,
  `BaseN.RadixTie.quartetVal_bounds,
  `BaseN.RadixTie.quartetVal_on,
  `BaseN.RadixTie.quartetValid_of_digitVal,
  `BaseN.Common.upperByte_eq_self_of_not_lower,
  `BaseN.Common.upperByte_toNat,
  `BaseN.Common.upperByte_lower,
  `BaseN.Common.upperByte_idem,
  `BaseN.Common.upperBytes_idem,
  `BaseN.Common.upperNormalizer,
  `BaseN.RadixTie.radixInstances_areRadix,
  `BaseN.RadixTie.radixInstances_length,
  `BaseN.RadixTie.radixInstances_radices,
  `BaseN.RunInstances.runInstances_names,
  `BaseN.RunInstances.runInstances_length,
  `BaseN.RunInstances.runInstances_members,
  `BaseN.Base32.b32ThenTail_decodeFull,
  `BaseN.Base64.b64ThenTail_decodeFull,
  `BaseN.RunInstances.runThenTailInstances_names,
  `BaseN.RunInstances.runThenTailInstances_length,
  `BaseN.RunInstances.runThenTailInstances_members,
  `BaseN.RunInstances.allInstances_cover,
  `BaseN.RunInstances.cover_names_eq,
  `BaseN.RadixCodec.isCanonical_iff,
  `BaseN.RadixCodec.isDigitsOnly_iff,
  `BaseN.RadixCodec.isDigitsOnly_implies_isCanonical,
  `BaseN.RadixCodec.trimFor_isCanonical,
  `BaseN.RadixCodec.readNumeral_spec,
  `BaseN.RadixCodec.isCanonical_eq_isReduced,
  `BaseN.RadixCodec.isDigitsOnly_eq_isNumeralSpelling,
  `BaseN.RadixCodec.numeralText_eq_readNumeral,
  `BaseN.RadixCodec.isDigitsOnly_ofNat,
  `BaseN.RadixCodec.eq_ofNat_of_toNat,
  `BaseN.RadixCodec.readNumeralDigits_spec,
  `BaseN.RadixCodec.readNumeralNat_spec,
  `BaseN.RadixCodec.readNumeral_rejects_leading_zero,
  `BaseN.RadixCodec.readNumeral_accepts_canonical,
  `BaseN.RadixCodec.readNumeral_rejects_leading_blank,
  `BaseN.RadixCodec.readNumeral_rejects_nil,
  `BaseN.RadixTie.toNat_b32_unapply_five,
  `BaseN.RadixTie.toNat_b64_unapply_three,
  `BaseN.RadixTie.toNat_eight,
  `BaseN.RadixTie.toNat_four,
  `BaseN.RadixTie.toNat_nil,
  `BaseN.RadixTie.toNat_of_b32BlockApply_five,
  `BaseN.RadixTie.toNat_of_b32BlockApply,
  `BaseN.RadixTie.toNat_of_b64BlockApply,
  `BaseN.RadixTie.toNat_of_b64BlockApply_three,
  `BaseN.RadixTie.toNat_of_bitBlockApply,
  `BaseN.RadixTie.toNat_of_digBlockApply,
  `BaseN.RadixTie.toNat_of_hexBlockApply,
  `BaseN.RadixTie.toNat_of_octBlockApply,
  `BaseN.RadixTie.toNat_of_quartetBlockApply,
  `BaseN.RadixTie.toNat_three,
  `BaseN.RadixTie.toNat_two,
  `BaseN.RadixTie.valToB32_eq_byteOfDigitNat,
  `BaseN.RadixTie.valToB64_eq_byteOfDigitNat,
]
-- END PINNED gatedNames

/-- True when `seg` backticks a declaration that exists and is not `selfName`.

**The attribution rule, refined.** A claim attaches to the declaration whose docstring
it is whenever the segment (or the paragraph holding it) names that declaration —
even if it also names its parts, which is the normal case here: `BaseN.Base8.roundtrip`'s
docstring says ``gated by the `octDecodeFull_unambiguous` uniqueness fact. `[propext,
Quot.sound]`-only.``, naming a *different* declaration right beside the claim.

A segment is attributed **away** only when it names some other declaration and does
**not** name `selfName`. That keeps the survey case excluded (`LengthDet`'s four-way
table, whose paragraph names no single theorem) while keeping a law's own claim that
cites its ingredients. The first version of this rule dropped either way, and on
`basen` it silently discarded **47 of 52** claims — the arm was green and nearly
vacuous, which is exactly the failure `codec-audit-round-six` §1 records for the arm's
first implementation.

A docstring names declarations **short**, without their namespace, so the lookup tries
the bare name, then the enclosing namespaces. -/
def namesAnotherDecl (env : Environment) (selfName : String) (ns : Name)
    (seg : String) : Bool :=
  -- **A backticked footprint is not a declaration name.** `` `[propext,
  -- Quot.sound]`-only `` puts the footprint in backticks, so a naive backtick scan
  -- reads it as a name and the claim gets attributed away from its own declaration —
  -- which makes the whole check vacuously green. Strip the two footprint spellings
  -- first. This is the reason the arm is non-vacuity-tested by inserting a false
  -- claim, not merely run on a clean tree.
  let seg := seg.replace "`[propext, Quot.sound]`" "FP_BOTH"
                 |>.replace "`[propext]`" "FP_PROPEXT"
  let resolves (s : String) : Bool :=
    let n := s.toName
    (env.find? n).isSome || (env.find? (ns ++ n)).isSome ||
      (env.find? (`BaseN ++ n)).isSome
  ((String.splitOn seg "`").zipIdx.filterMap fun (p, i) =>
    if i % 2 == 1 then some p else none).any fun s =>
      s != selfName && resolves s

/-- True when `seg` backticks `selfName`. The complement of `namesAnotherDecl` that
makes the attribution rule asymmetric: naming self wins. -/
def namesSelf (selfName : String) (seg : String) : Bool :=
  let seg := seg.replace "`[propext, Quot.sound]`" "FP_BOTH"
                 |>.replace "`[propext]`" "FP_PROPEXT"
  ((String.splitOn seg "`").zipIdx.filterMap fun (p, i) =>
    if i % 2 == 1 then some p else none).any fun s =>
      (s.splitOn ".").getLast! == selfName

/-! **Def-side declination audit** — `codec-audit-round-seven` GC-03, ported from
`codec`'s `codec-audit-round-five` §1.

`isDerivedDefName` removes a name from the universe **before** any other check can see
it, so without this arm a dropped `def` and a `def` that was never written are
indistinguishable — the defect that let `Iso.prod` sit outside a green `codec` gate.
Two failures, each naming what is wrong:

* a candidate `def` in **neither** `publicDefs` nor `derivedDefAllowlist` — a silent drop;
* an allowlist entry the classifier does **not** drop, or that is not a real `def` —
  a stale reason. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let cand := BaseNAxioms.candidateDefs env
  let pub := Std.HashSet.ofList (BaseNAxioms.publicDefs env).toList
  let allow := Std.HashSet.ofList BaseNAxioms.derivedDefAllowlist.toList
  let candSet := Std.HashSet.ofList cand.toList
  let silent := cand.filter fun n => !pub.contains n && !allow.contains n
  let stale := BaseNAxioms.derivedDefAllowlist.filter fun n =>
    !candSet.contains n || pub.contains n
  if !silent.isEmpty || !stale.isEmpty then
    let mut msg : MessageData := ""
    if !silent.isEmpty then
      msg := msg ++ m!"definitions dropped by the name classifier with no recorded reason:\n" ++
        m!"{String.join (silent.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !stale.isEmpty then
      msg := msg ++ m!"derivedDefAllowlist entries the classifier does not drop (stale, or not a def):\n" ++
        m!"{String.join (stale.toList.map fun n => s!"  {Name.toString n}\n")}"
    throwError msg
  logInfo m!"basen axiom gate: {silent.size} definitions dropped by the name classifier, all reason-recorded ({BaseNAxioms.derivedDefAllowlist.size} listed)"

/-! **Def-name pattern audit** — the arm that would have caught the dead `"prod"`.

`isDerivedDefName` matches a list of last-name patterns. A pattern that matches no
declaration is dead: it enforces nothing while reading exactly like the live ones
beside it. `codec` found `"brecOn.go"` this way (a name's last component is `go`, never
`brecOn.go`) and deleted it; `basen` carried six dead patterns until `round-seven`
GC-03. Each surviving pattern must match at least one public `BaseN` declaration. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let patterns := BaseNAxioms.derivedDefPatterns
  let mut dead : Array String := #[]
  for pat in patterns do
    let mut hits : Nat := 0
    for (nm, ci) in env.constants.toList do
      if (`BaseN).isPrefixOf nm && !ci.isUnsafe && !isPrivateName nm && !nm.isInternalDetail then
        match ci with
        | .defnInfo _ =>
          if nm.components.getLast!.toString == pat then hits := hits + 1
        | _ => pure ()
    if hits == 0 then dead := dead.push pat
  unless dead.isEmpty do
    throwError m!"derivedDefPatterns contains patterns matching no public `BaseN` def (dead: they enforce nothing): {dead.toList}"
  logInfo m!"basen axiom gate: {patterns.size} def-name patterns, each matching a recorded declaration"

end BaseNAxioms

/-! **Coverage check**, run on every `lake build`. Fails when the set of public
theorems the environment exports differs from the set pinned in this file: a missing
name means a theorem landed un-gated, and a name with no theorem means a stale entry
(and, likely, a rename). Both are build failures, so the gate cannot rot into a
snapshot of a past tree. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let covered := Std.HashSet.ofList BaseNAxioms.gatedNames
  let excluded := Std.HashSet.ofList BaseNAxioms.exclusions.toList
  -- Names the partition records as *not laws* are satisfied by the allowlist: the
  -- partition check below is what makes that claim, so this check need not repeat it.
  -- Reading them here is what lets the two checks agree instead of contradicting.
  let allow := Std.HashSet.ofList BaseNAxioms.generatedAuxAllowlist.toList
  let actual := BaseNAxioms.partitionInto env |>.1
  let mut unGated : Array Name := #[]
  let mut coveredSet : Std.HashSet Name := {}
  for n in actual do
    coveredSet := coveredSet.insert n
    if !covered.contains n && !excluded.contains n && !allow.contains n then
      unGated := unGated.push n
  let stale : Array Name := covered.toArray.filter fun n => !coveredSet.contains n
  -- **A staleness arm for `exclusions` too** (R7-17, `codec-audit-round-six` §2.4).
  -- The coverage check above *honours* `exclusions` — a listed name is skipped — so
  -- a listed name that no longer exists, or one that was measured clean, was
  -- invisible. Both are failures: an exclusion is a *measured footprint plus a
  -- reason*, so one that names nothing is an unfalsifiable claim and one on a clean
  -- law is un-gating by silence. The allowlist already had this arm; this list did
  -- not.
  let mut exclProblems : Array String := #[]
  let pubThms := BaseNAxioms.publicTheorems env
  for n in BaseNAxioms.exclusions do
    match env.find? n with
    | none =>
      exclProblems := exclProblems.push
        s!"exclusion names a declaration that does not exist (rename or deletion?): {n}"
    | some _ =>
      if !pubThms.contains n then
        exclProblems := exclProblems.push
          s!"exclusion names something that is not a public theorem: {n}"
      else
        let axs ← liftCoreM <| Lean.collectAxioms n
        let clean := axs.all fun a => a == ``propext || a == ``Quot.sound
        if clean then
          exclProblems := exclProblems.push
            s!"exclusion lists {n}, whose measured footprint [{axs.toList.map toString}] is already inside the discipline — remove the exclusion"
  if !unGated.isEmpty || !stale.isEmpty || !exclProblems.isEmpty then
    let mut msg : MessageData := ""
    if !unGated.isEmpty then
      msg := msg ++ m!"theorems not pinned by this gate (add a `#guard_msgs` block):\n" ++
        m!"{String.join (unGated.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !stale.isEmpty then
      msg := msg ++ m!"pinned names with no matching theorem:\n" ++
        m!"{String.join (stale.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !exclProblems.isEmpty then
      msg := msg ++ m!"exclusion-list defects:\n" ++
        m!"{String.join (exclProblems.toList.map fun s => s!"  {s}\n")}"
    throwError msg
  -- **Two sets, two equations — never conflated.** `covered.size + allow.size` sums
  -- to the *kept* side of `partitionInto` (`pub.size - dropped.size`), NOT to
  -- `actual.size` (the kept side after explicit exclusions), and it is not
  -- `pinned + allowlisted` against the public total either. An earlier revision
  -- printed "438 pinned + 46 allowlisted = 447 of 484", whose `447` was the kept side
  -- (484 − 37 suffix-dropped) and whose left side sums to 484 — the checks were right
  -- and the message combined two different sets into one line.
  logInfo m!"basen axiom gate: {BaseNAxioms.gatedNames.length} pinned + {BaseNAxioms.generatedAuxAllowlist.size} allowlisted = {BaseNAxioms.gatedNames.length + BaseNAxioms.generatedAuxAllowlist.size} of {BaseNAxioms.publicTheorems env |>.size} public theorems ({excluded.size} explicit exclusion(s))"

/-! **Partition check**, run on every `lake build`. The coverage check above only
compares `gatedNames` against the *kept* side of the classifier, so a theorem the
classifier drops is invisible to it. This second check closes that path: the pinned
set and `generatedAuxAllowlist` must **partition** the public theorems, with no third
route out of the gate.

Four failures, each naming what is wrong:

* a public theorem in **neither** set — a law nothing footprint-checks;
* a name in **both** — the gate's own record contradicts itself;
* an allowlist entry that is **not a public theorem** — a typo or a stale name, or an
  attempt to un-gate something that is not a theorem at all;
* a name in both `exclusions` and the allowlist — an exclusion is a *measured
  footprint with a reason*, an allowlist entry is *not a law*, so they cannot
  describe the same declaration. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let gated := Std.HashSet.ofList BaseNAxioms.gatedNames
  let allow := Std.HashSet.ofList BaseNAxioms.generatedAuxAllowlist.toList
  let pub := BaseNAxioms.publicTheorems env
  let noPath := pub.filter fun n => !gated.contains n && !allow.contains n
  let both := pub.filter fun n => gated.contains n && allow.contains n
  let notTheorems := BaseNAxioms.generatedAuxAllowlist.filter fun n => !pub.contains n
  let exclusionOverlap := BaseNAxioms.exclusions.filter allow.contains
  if !noPath.isEmpty || !both.isEmpty || !notTheorems.isEmpty ||
      !exclusionOverlap.isEmpty then
    let mut msg : MessageData := ""
    if !noPath.isEmpty then
      msg := msg ++ m!"public theorems in NEITHER the pinned set nor the allowlist (un-gated: add a `#guard_msgs` block):\n" ++
        m!"{String.join (noPath.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !both.isEmpty then
      msg := msg ++ m!"names in BOTH the pinned set and the allowlist (the partition requires disjointness):\n" ++
        m!"{String.join (both.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !notTheorems.isEmpty then
      msg := msg ++ m!"allowlist entries that are not public theorems (stale name, or a law cannot be allowlisted out of the gate):\n" ++
        m!"{String.join (notTheorems.toList.map fun n => s!"  {Name.toString n}\n")}"
    if !exclusionOverlap.isEmpty then
      msg := msg ++ m!"names in both the exclusion list and the allowlist (an exclusion is a measured footprint; an allowlist entry is not a law):\n" ++
        m!"{String.join (exclusionOverlap.toList.map fun n => s!"  {Name.toString n}\n")}"
    throwError msg
  logInfo m!"basen axiom gate: {pub.size} public theorems partitioned, {BaseNAxioms.gatedNames.length} pinned and {BaseNAxioms.generatedAuxAllowlist.size} allowlisted"

/-! **Header check** — the numbers this file's prose quotes are asserted here, so a
stale table is a build failure rather than an unnoticed lie. This is the fix for the
defect that motivated it: the partition above was green while the table above said
`446 / 437 / 9` and the truth was `483 / 437 / 46`, because `partition` compares sets
and never reads the prose. Transcribing a count is what makes this class of error
possible; asserting it closes it. If you legitimately add laws or allowlist entries,
update BOTH the table and these constants — the failure prints both. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pub := BaseNAxioms.publicTheorems env
  let gated := BaseNAxioms.gatedNames.length
  let allow := BaseNAxioms.generatedAuxAllowlist.size
  -- Keep these in lockstep with the "universe, as measured" table above.
  let expectedPub := 768
  let expectedGated := 714
  let expectedAllow := 54
  let mut bad : Array String := #[]
  if pub.size != expectedPub then
    bad := bad.push s!"public theorems: table says {expectedPub}, environment has {pub.size}"
  if gated != expectedGated then
    bad := bad.push s!"pinned: table says {expectedGated}, gatedNames has {gated}"
  if allow != expectedAllow then
    bad := bad.push s!"allowlisted: table says {expectedAllow}, generatedAuxAllowlist has {allow}"
  if gated + allow != pub.size then
    bad := bad.push s!"table does not add up: {gated} + {allow} != {pub.size}"
  -- **The allowlist's decomposition is asserted part-by-part and as a sum**
  -- (`docs-truth-closure` §3.2, design D3). The prose said `46 + 14` while the truth is
  -- `43 + 11`: the **total `54` was right and the parts were wrong**, which is the exact
  -- shape `AGENTS.md` records ("a correct total with wrong parts; only the sum was
  -- wrong"). A total-only assertion cannot see it — the grand total is already asserted
  -- by `expectedAllow := 54` and the sub-parts were not, which is how they survived.
  --
  -- So three numbers are asserted here, and the classifier is the single source: the
  -- matched side is computed by running `isGeneratedAux` over the allowlist, and the
  -- unmatched side is its complement. The suffix breakdown is asserted too, because the
  -- prose states it (`*.inj ×N`, …) and a sub-count that moves is the same defect one
  -- level down.
  let allowList := BaseNAxioms.generatedAuxAllowlist
  let matchedNames := allowList.filter (fun n => BaseNAxioms.isGeneratedAux n)
  let unmatchedNames := allowList.filter (fun n => !BaseNAxioms.isGeneratedAux n)
  let expectedMatched := 43
  let expectedUnmatched := 11
  if matchedNames.size != expectedMatched then
    bad := bad.push s!"allowlist decomposition: prose says {expectedMatched} matched by the suffix classifier, the list has {matchedNames.size}"
  if unmatchedNames.size != expectedUnmatched then
    bad := bad.push s!"allowlist decomposition: prose says {expectedUnmatched} hand-reviewed (unmatched), the list has {unmatchedNames.size}"
  if matchedNames.size + unmatchedNames.size != allow then
    bad := bad.push s!"allowlist decomposition does not add up: {matchedNames.size} + {unmatchedNames.size} != {allow}"
  -- The per-suffix split the prose states.
  let suffixCount (suf : String) : Nat :=
    (allowList.filter (fun n => n.components.getLast!.toString == suf)).size
  let expectedSuffix : List (String × Nat) := [("inj", 10), ("injEq", 10), ("sizeOf_spec", 12), ("eq_def", 11)]
  for (suf, want) in expectedSuffix do
    if suffixCount suf != want then
      bad := bad.push s!"allowlist decomposition: prose says `*.{suf}` ×{want}, the list has {suffixCount suf}"
  if !bad.isEmpty then
    throwError m!"the \"universe, as measured\" table is stale (update it and expected* in the header check):\n{String.join (bad.toList.map fun s => s!"  {s}\n")}"
  -- **The prose paragraph above is *computed*, not remembered.** `codec` had a
  -- header table that was asserted while the paragraph beside it was transcribed, and
  -- the paragraph rotted a full regeneration behind (`440 / 437 / 483` vs the truth)
  -- with every check green. `gatedNames` mixes `BaseN` and `Codec` pins, so the two
  -- namespace counts are computed here rather than restated.
  -- `gatedNames` is `BaseN`-only by construction (`publicTheorems` walks `BaseN`),
  -- so it *is* the `BaseN` pin count; the `Codec.*` pins are three `#print axioms`
  -- blocks outside it. Both are computed here so the prose cannot drift from either.
  let baseNPins := BaseNAxioms.gatedNames.length
  -- The `Codec.*` pins are the three `#print axioms` blocks outside `gatedNames`
  -- (the dependency's laws, pinned for discipline only). Named explicitly so a
  -- dropped or added one is a build failure rather than a silent drift.
  let codecPinNames : List Name := [`Codec.roundtrip, `Codec.bidir, `Codec.decode_spec]
  let codecPins := codecPinNames.length
  for n in codecPinNames do
    match env.find? n with
    | some _ => pure ()
    | none => bad := bad.push s!"prose names the Codec.* pin {n}, which is not in the environment"
  if baseNPins != gated then
    bad := bad.push s!"gatedNames has {baseNPins} entries but the gate counts {gated} pinned"
  -- **The prose paragraph is READ, not transcribed into a constant here.** This is
  -- the §8.5 fix: the paragraph went 189 theorems stale beside a green gate because
  -- the only check compared a literal against a computed value and never looked at
  -- the words. The `**N pins**` and `**N**` / `**N = a + b**` forms below are pulled
  -- out of the *source text* and each one is compared with the environment, so the
  -- sentence is bound rather than asserted-about.
  let proseSrc ← IO.FS.readFile "Axioms.lean"
  -- Take the module docstring: from the start of the file to the first `-/`.
  -- The module docstring runs from the LAST `/-!` in the file's first 200 lines to the
  -- first `-/` after it. Segment 0 is the copyright block, so segment 1 is the docstring
  -- and everything from `headerNumbers`'s own comment on is far past it.
  let head := ((String.splitOn proseSrc "/-!").drop 1).head?.getD ""
  let paragraph := (String.splitOn head "-/").head?.getD ""
  -- Pull `**<digits>` out of the paragraph. Two markers, because the paragraph states
  -- the pin total *before* the word "pins" and the universe total after "is ".
  let digitsAfter (hay : String) (marker : String) : Option Nat := Id.run do
    let parts := String.splitOn hay marker
    if parts.length < 2 then return none
    let rest := parts[1]!
    let ds := rest.takeWhile Char.isDigit
    if ds.isEmpty then none else ds.toNat?
  match digitsAfter paragraph "carries **" with
  | none => bad := bad.push "the header paragraph no longer states `carries **N pins**`, so §8.5's binding cannot read it"
  | some stated =>
      if stated != baseNPins + codecPins then
        bad := bad.push s!"the header paragraph says {stated} pins; the environment has {baseNPins + codecPins} ({baseNPins} BaseN + {codecPins} Codec)"
  -- Pull `**717 = 665 + 52 allowlisted**`: the universe the paragraph states.
  match digitsAfter paragraph "universe is **" with
  | none => bad := bad.push "the header paragraph no longer states `universe is **N = a + b`"
  | some stated =>
      if stated != pub.size then
        bad := bad.push s!"the header paragraph says the universe is {stated}; the environment has {pub.size}"
  -- **Both figures in the `443 against 440` sentence are asserted** (R7-06, §2.2).
  -- The sentence names two counts and states a relation; asserting only the sum
  -- leaves both free to drift together while the prose goes stale, which is exactly
  -- what happened (`440 against 437` vs a truth of `443 / 440`).
  let statedPrintBlockCount := 721
  let statedGatedNamesCount := 714
  -- **The prose's two figures and their `seven`-extras decomposition are one claim**
  -- (`docs-truth-closure` §3.1). The header says "721 blocks against 714 `gatedNames`,
  -- and the seven extras decompose: 3 `Codec.*` outside this namespace + 4 compiler
  -- `eq_def` blocks". A sentence whose difference is self-consistent reads as measured,
  -- which is why it said `698` against `691` for six landings while both absolutes were
  -- stale (`NB-S2`). So the *extras are asserted by cause*, not only as a difference: 3
  -- is the `Codec.*` pin count and 4 is the number of `.eq_def` blocks the gate emits for
  -- a name `gatedNames` cannot hold.
  let statedCodecPinsInExtras := 3
  let statedEqDefBlocksInExtras := 4
  let gateSrc ← IO.FS.readFile "Axioms.lean"
  -- The prose's block count means the *code* blocks: the ones starting at column 0. A
  -- plain substring count also picks up every mention of the phrase inside these very
  -- comments, so the count is over column-0 lines, matching `grep -c '^#print axioms'`.
  let mut actualPrintBlocks : Nat := 0
  for l in String.splitOn gateSrc "\n" do
    if l.startsWith "#print axioms" then actualPrintBlocks := actualPrintBlocks + 1
  if actualPrintBlocks != statedPrintBlockCount then
    bad := bad.push s!"prose says {statedPrintBlockCount} `#print axioms` blocks, source has {actualPrintBlocks}"
  if baseNPins != statedGatedNamesCount then
    bad := bad.push s!"prose says `gatedNames` holds {statedGatedNamesCount}, it holds {baseNPins}"
  if actualPrintBlocks != baseNPins + statedCodecPinsInExtras + statedEqDefBlocksInExtras then
    bad := bad.push s!"prose says the {statedPrintBlockCount} blocks are {statedGatedNamesCount} `gatedNames` + {statedCodecPinsInExtras} `Codec.*` + {statedEqDefBlocksInExtras} `eq_def`; measured {actualPrintBlocks} blocks against {baseNPins} `gatedNames`, i.e. {actualPrintBlocks - baseNPins} extras"
  if codecPins != statedCodecPinsInExtras then
    bad := bad.push s!"prose says {statedCodecPinsInExtras} of the extras are `Codec.*` pins, there are {codecPins}"
  -- **The footprint distribution sentence is asserted too** (§2 of round-six, same
  -- principle as the counts above: prose that states a three-way split of a total is
  -- three claims plus a sum). Each figure is recomputed from `collectAxioms` over the
  -- gated set; the `Codec.*` pins are counted with it and their 3 are subtracted, so
  -- one environment is the source for all four numbers.
  let mut distPS : Nat := 0
  let mut distP : Nat := 0
  let mut distZ : Nat := 0
  let mut distOther : Nat := 0
  for n in BaseNAxioms.gatedNames do
    let axs ← liftCoreM <| Lean.collectAxioms n
    let l := axs.toList.map toString
    if l.isEmpty then distZ := distZ + 1
    else if l == ["propext", "Quot.sound"] then distPS := distPS + 1
    else if l == ["propext"] then distP := distP + 1
    else distOther := distOther + 1
  -- The `Codec.*` pins are inside `distPS` because `collectAxioms` is what counts
  -- them; `gatedNames` does not contain them, so no subtraction is needed — this is
  -- measured, not assumed: a mismatch below prints all four.
  let statedDistPS := 573
  let statedDistP := 92
  let statedDistZ := 49
  if distPS != statedDistPS then
    bad := bad.push s!"distribution says {statedDistPS} [propext, Quot.sound], measured {distPS}"
  if distP != statedDistP then
    bad := bad.push s!"distribution says {statedDistP} [propext], measured {distP}"
  if distZ != statedDistZ then
    bad := bad.push s!"distribution says {statedDistZ} axiom-free, measured {distZ}"
  if distOther != 0 then
    bad := bad.push s!"distribution says nothing else, measured {distOther} other footprint(s)"
  if distPS + distP + distZ != baseNPins then
    bad := bad.push s!"distribution {distPS} + {distP} + {distZ} != {baseNPins} gated"
  if gated + allow != pub.size then
    bad := bad.push s!"prose says the universe is {gated} + {allow}, environment has {pub.size} public"
  if !bad.isEmpty then
    throwError m!"the prose paragraph is stale (update it and this check):\n{String.join (bad.toList.map fun s => s!"  {s}\n")}"
  logInfo m!"basen axiom gate: header numbers verified ({expectedPub} = {expectedGated} + {expectedAllow}); prose paragraph says {baseNPins + codecPins} pins = {baseNPins} BaseN + {codecPins} Codec"

/-! **Definition coverage — the third check.** Ported from `codec`'s `Axioms.lean`
(`codec-audit-round-four` §6.3). Every public `BaseN` `def` must be named by some
gated theorem's type, or appear in `definitionSurfaceAllowlist` with its reason in
place. Its property is the narrow one it can have: *no public definition is covered
by silence.* It can be satisfied vacuously, and it is **not** a soundness claim. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let defs := BaseNAxioms.publicDefs env
  let allow := Std.HashSet.ofList BaseNAxioms.definitionSurfaceAllowlist.toList
  let mentioned := BaseNAxioms.mentionedByGated env
  let silent := defs.filter fun n => !mentioned.contains n && !allow.contains n
  -- A stale allowlist entry (a name with no matching `def`) is a failure too: a
  -- rename or deletion must not leave a reason pointing at nothing.
  let stale := BaseNAxioms.definitionSurfaceAllowlist.filter fun n =>
    !defs.contains n
  if !stale.isEmpty then
    throwError m!"definitionSurfaceAllowlist names definitions that do not exist (rename or deletion?):\n{String.join (stale.toList.map fun n => s!"  {n}\n")}"
  if !silent.isEmpty then
    throwError m!"{silent.size} public definition(s) are named by no gated theorem's type and are absent from definitionSurfaceAllowlist. Either prove a law mentioning them, delete them if they are dead, or add them to the allowlist with a reason:\n{String.join (silent.toList.map fun n => s!"  {n}\n")}"
  -- **The `both` arm** (`codec-audit-round-seven` GC-07, ported from `codec`). A `def`
  -- that has gained a gated law must leave the allowlist, or the reason beside it
  -- silently becomes false. Without this branch `definitionSurfaceAllowlist` could only
  -- ever grow — it and the theorem allowlist were already one-directional.
  let both := defs.filter fun n => mentioned.contains n && allow.contains n
  if !both.isEmpty then
    throwError m!"definitions that HAVE a gated law but are also allowlisted (drop the entry, or delete the law):\n{String.join (both.toList.map fun n => s!"  {n}\n")}"
  let mentionedCount := defs.size - BaseNAxioms.definitionSurfaceAllowlist.size
  logInfo m!"basen axiom gate: {defs.size} public definitions covered, {mentionedCount} mentioned and {BaseNAxioms.definitionSurfaceAllowlist.size} allowlisted (mention proxy)"
  -- Asserted, like the theorem table: a stale def count is a build failure.
  -- **185, not 187** — `"go"` landed in `derivedDefPatterns` (`GC-N5`,
  -- `docs-truth-closure` §3.4) and the audit arm measured it **live**: it matches
  -- `B32.brecOn.go` and `B64.brecOn.go`, two compiler workers that were previously in
  -- the universe as authorial surface. Both are now in `derivedDefAllowlist` with reasons,
  -- so the public-`def` universe is 2 smaller and the mentioned side is 2 smaller.
  let expectedDefs := 190
  let expectedMentioned := 172
  let expectedDefAllow := 18
  let mut bad : Array String := #[]
  if defs.size != expectedDefs then
    bad := bad.push s!"public defs: table says {expectedDefs}, environment has {defs.size}"
  if mentionedCount != expectedMentioned then
    bad := bad.push s!"definitions mentioned: table says {expectedMentioned}, environment implies {mentionedCount}"
  if BaseNAxioms.definitionSurfaceAllowlist.size != expectedDefAllow then
    bad := bad.push s!"definitions allowlisted: table says {expectedDefAllow}, list has {BaseNAxioms.definitionSurfaceAllowlist.size}"
  -- `mentionedCount` is computed above as `defs.size - allow.size`, which is only
  -- the *mentioned* count if the allowlist really is a subset of the definitions and
  -- the two sets partition them. Asserting that sum is the check the comment always
  -- claimed. An earlier revision wrote `defs.size - allow + allow != defs.size`,
  -- which is `a - b + b ≠ a` — false for every pair of `Nat`s, so it was dead code
  -- that read exactly like the live theorem-side sum check beside it (R7-05,
  -- `codec-audit-round-six` §2.1).
  if mentionedCount + BaseNAxioms.definitionSurfaceAllowlist.size != defs.size then
    bad := bad.push s!"definition table does not add up: {mentionedCount} + {BaseNAxioms.definitionSurfaceAllowlist.size} != {defs.size}"
  -- **The prose table is READ, not transcribed** (`docs-truth-closure` §3.3, NB-S3).
  -- The three `expected*` above compared constants to the environment; nothing read the
  -- *table* that restates them, so the sentence `185 = 167 + 18` was bound by nothing.
  -- It agreed by freshness, not by check — a latent stale figure one edit away, in the
  -- exact state this file's own §8.5 paragraph says is impossible. This arm reads it.
  let src ← IO.FS.readFile "Axioms.lean"
  let docstring : String := Id.run do
    for seg in (String.splitOn src "/-!").drop 1 do
      let t := (String.splitOn seg "-/").head?.getD ""
      if t.contains "### Definitions, as measured" then return t
    return ""
  if docstring.isEmpty then
    bad := bad.push "the `### Definitions, as measured` section could not be located, so its table is unchecked"
  else
    -- The `**N**` that follows a table row's label up to the closing ` |`.
    let figAfter (marker : String) : Option Nat := Id.run do
      let parts := String.splitOn docstring marker
      if parts.length < 2 then return none
      let rest := (String.splitOn parts[1]! "**").drop 1
      let b := rest.head?.getD ""
      if b.isEmpty || !b.all Char.isDigit then none else b.toNat?
    let rows : List (String × Option Nat × Nat) := [
      ("public `def`s row", figAfter "dropping compiler machinery) | ", defs.size),
      ("mentioned row", figAfter "type — *mentioned* | ", mentionedCount),
      ("`definitionSurfaceAllowlist` row", figAfter "`definitionSurfaceAllowlist` | ", BaseNAxioms.definitionSurfaceAllowlist.size)
    ]
    for (label, found, actual) in rows do
      match found with
      | none => bad := bad.push s!"the definition table no longer states its {label} in the `**N**` form this arm reads, so the figure is unchecked"
      | some stated =>
          if stated != actual then
            bad := bad.push s!"definition table: {label} says {stated}, the environment has {actual}"
    -- The summed sentence `185 = 167 + 18` is three more figures in one line.
    let want := s!"{defs.size} = {mentionedCount} + {BaseNAxioms.definitionSurfaceAllowlist.size}"
    if (String.splitOn docstring want).length < 2 then
      bad := bad.push s!"the definition table's sum sentence `{want}` is not present verbatim, so it is unchecked"
  if !bad.isEmpty then
    throwError m!"the definition-coverage table is stale (update it and the expected* constants here):\n{String.join (bad.toList.map fun s => s!"  {s}\n")}"

/-! **A sanctioned construct's stated count is asserted — the fifth check.**
`codec-audit-round-five` §4.3 / R6-10, on the `basen` spec delta's rule that a
documented count of a construct the package *sanctions but does not gate* must be
computed, not remembered.

`Bench.lean` uses `native_decide`, which `AGENTS.md` and this file's header both
forbid inside the gate. Nothing here is in the gate — `Axioms.lean` imports `BaseN`,
never `Bench`, and the uses are `example`s rather than `theorem`s, so `publicTheorems`
cannot see them — and that is precisely why the count drifted (3 → **12**) with no
build failing. `Bench.lean` states the number, so the number is asserted here against
the source.

A failure names both figures: the prose and the source. Update *both* when the block
grows; do not delete the check to make a new example pass. -/
open Lean Elab Command in
run_cmd do
  -- The count `Bench.lean`'s prose states.
  let stated := 12
  -- The tactic occurrences in the source, read as text (there is no environment
  -- handle: the module is deliberately not imported).
  let path : System.FilePath := "Bench.lean"
  let text ← IO.FS.readFile path
  let uses := (String.splitOn text "native_decide").length - 1
  -- **The count must survive the legal spellings of the tactic** (R7-07, design
  -- §D5). Five formatting changes each evaded the original whole-line comparison,
  -- all reproduced before this fix:
  --   * a trailing `--` comment on the tactic line moved the count `12 → 11`;
  --   * an inline `:= by native_decide` was invisible;
  --   * two occurrences on one line counted as one;
  --   * a CRLF line ending was not stripped, so the line never matched;
  --   * and a `/- … -/` **block** comment containing the identifier — `Bench.lean`
  --     has one, describing the ban — inflated a naive raw count to 18.
  -- So the source is reduced to *code* first (both comment forms stripped, nesting
  -- tracked), then the identifier is counted by substring occurrence rather than by
  -- whole-line equality. The stripper is unit-checked against the six spellings above
  -- before it was installed; a counter that silently miscounts is the defect, so it
  -- is not trusted on a green run alone.
  let stripComments (src : String) : String := Id.run do
    let mut out : Array Char := #[]
    let mut depth : Nat := 0
    let mut inLine := false
    let mut prevDash := false
    let mut prevSlash := false
    for c in src.toList do
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        prevDash := false; prevSlash := false
      else if depth > 0 then
        if prevDash && c == '/' then
          depth := depth - 1
          prevDash := false; prevSlash := false
        else
          prevDash := (c == '-'); prevSlash := (c == '/')
      else if prevDash && c == '-' then
        inLine := true
        out := out.push ' '
        prevDash := false; prevSlash := false
      else if prevSlash && c == '-' then
        depth := depth + 1
        out := out.push ' '
        prevDash := false; prevSlash := false
      else
        out := out.push c
        prevDash := (c == '-')
        prevSlash := (c == '/')
    return String.ofList out.toList
  let code := stripComments text
  -- Trailing whitespace (including a stray CR) is irrelevant to a substring count,
  -- so no trim is needed; the count is over the whole comment-free text.
  let tacticLines := (String.splitOn code "native_decide").length - 1
  if tacticLines != stated then
    throwError m!"nativeDecideCount: `Bench.lean`'s prose states {stated} `native_decide` uses but the source has {tacticLines} ({uses} occurrences of the identifier, including comments). Update the prose AND this constant, or delete the sentence (the spec allows either, not a silent drift)."
  -- The other direction: a line parser that mis-joins lines could inflate the code
  -- count. Code occurrences cannot exceed raw occurrences, so this catches a parser
  -- that reads a comment as code.
  if tacticLines > uses then
    throwError m!"nativeDecideCount: counted {tacticLines} code occurrences but the raw text has only {uses} — the line parser is reading comments as code."
  logInfo m!"basen axiom gate: native_decide stated count verified ({stated} uses in Bench.lean, all bench-lane, none in the gate)"


/-! **The stated-footprint check** — `codec-audit-round-six` §6.6, porting
`codec`'s R7-01/R7-02 arm.

The five checks above assert set **counts** and pin **membership**. None of them reads
a docstring, so a docstring stating an axiom footprint the environment contradicts was
unaudited here — and `basen` has such docstrings on nearly every law. This check closes
that class.

**The rule the class teaches, and the reason it is not a syntactic test:** write a
footprint from `#print axioms`, never from inspection. No property of a statement
predicts its footprint — `codec` measured 25 axiom-free theorems that read `Bytes`
directly — because the footprint depends on which tactics the proof used.

**Attribution.** A claim attaches to the declaration whose docstring it is, *unless
the same segment, or the paragraph containing it, names a different declaration* —
a survey that tabulates several footprints is not claiming its own. Segments split on
newlines and sentence boundaries. A hedged lower bound ("`[propext]` or no axioms") is
satisfied by any footprint inside the hedge. A segment stating no declaration resolved
as a name is **silence**, not a claim, which is the safe direction. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut claims : Nat := 0
  for (nm, ci) in env.constants.toList do
    if (`BaseN).isPrefixOf nm && !ci.isUnsafe && !ci.isPartial then
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        let some doc ← Lean.findDocString? env nm | pure ()
        let selfName := nm.components.getLast!.toString
        let ns := nm.getPrefix
        let footprint ← liftCoreM <| Lean.collectAxioms nm
        let fp := footprint.toList.map toString
        let isFree := fp.isEmpty
        let isPropextOnly := fp == ["propext"]
        let isBothOnly := fp == ["propext", "Quot.sound"]
        let lines := String.splitOn doc "\n"
        let segs := lines.flatMap (String.splitOn · ". ")
        let paras := String.splitOn doc "\n\n"
        for seg in segs do
          let para := (paras.filter fun q => q.contains seg.trimAscii.toString).head?
          let low := seg.toLower
          let claim : Option String :=
            if low.contains "axiom-free" || low.contains "no axioms at all" then
              some "axiom-free"
            else if seg.contains "`[propext, Quot.sound]`-only" then
              some "[propext, Quot.sound]-only"
            else if seg.contains "`[propext]`-only" then some "[propext]-only"
            else if low.contains "`[propext]` or no axioms" then some "[propext]-or-cleaner"
            else none
          let some claim := claim | continue
          -- **Attribution, in the two shapes the corpus has.**
          -- (a) The claim sits in a segment that names *no* declaration (a bare
          --     "`[propext, Quot.sound]`-only" closing line): it belongs to self.
          -- (b) The claim's paragraph names another declaration: this is the survey
          --     shape (`LengthDet`'s four-way table) and the claim is *not* self's,
          --     **unless** the paragraph/segment also names self — which is the
          --     normal case, a law citing its own ingredients.
          let namesOwn :=
            BaseNAxioms.namesSelf selfName seg ||
            para.any fun q => BaseNAxioms.namesSelf selfName q
          let namesOther :=
            BaseNAxioms.namesAnotherDecl env selfName ns seg ||
            para.any fun q => BaseNAxioms.namesAnotherDecl env selfName ns q
          -- **Shape (a): a segment that is only the claim.** `` `[propext, Quot.sound]`-only ``
          -- alone on its sentence carries no declaration name, so there is nothing to
          -- attribute away and it is unambiguously this declaration's closing claim.
          -- This is the shape almost every law in this package uses.
          let bareSegment :=
            seg.replace "`[propext, Quot.sound]`-only" ""
              |>.replace "`[propext]`-only" ""
              |>.replace "axiom-free" "" |>.replace "Axiom-free" ""
              |>.replace "no axioms at all" "" |>.replace "No axioms at all" ""
              |>.trimAscii.toString
          let bareSegment := bareSegment.replace "." "" |>.replace "," "" |>.trimAscii.toString
          let isBare := bareSegment.isEmpty
          if !isBare && namesOther && !namesOwn then continue
          claims := claims + 1
          let measured := if isFree then "axiom-free"
            else "[" ++ String.intercalate ", " fp ++ "]"
          let ok := match claim with
            | "axiom-free" => isFree
            | "[propext, Quot.sound]-only" => isBothOnly
            | "[propext]-only" => isPropextOnly
            | "[propext]-or-cleaner" => isFree || isPropextOnly
            | _ => true
          unless ok do
            bad := bad.push s!"  {nm}: says {claim}, measured {measured}\n"
      | _ => pure ()
  unless bad.isEmpty do
    throwError m!"stated footprints disagree with the environment ({bad.size} claim site(s) of {claims}). Write the footprint from `#print axioms`, never from inspection:\n{String.join bad.toList}"
  logInfo m!"basen axiom gate: stated footprints verified against the environment ({claims} claim site(s))"
