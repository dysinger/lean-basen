# basen — verified base-N encodings

Copyright 2026 Department of Code LLC.
SPDX-License-Identifier: AGPL-3.0-or-later

A verified [Lean 4](https://lean-lang.org/) library of base-`N` byte encodings:
base **2, 4, 8, 10, 16, 32, 64**, each expressed as a
[`codec`](https://github.com/dysinger/lean-codec) `Codec` value over the
`Bytes n := Fin n → UInt8` substrate, and decoded/encoded by the **single
uniform** `Codec` operations — the radix lives in the value the caller holds,
never on a dispatch index. Every law is inside the axiom discipline — `[propext,
Quot.sound]`, `[propext]`-only, or axiom-free — none depends on `Classical.choice`,
and there is zero `sorry`.

This is the second leaf off the `codec` core in the Lean ecosystem ordering
(`codec` → `basen`), porting the four RFC 4648 encodings from `fstar-basen`
and adding Base2/4/10.

## Status

| Base   | RFC     | Alph. / padding                            | Status    |
| ------ | ------- | ------------------------------------------ | --------- |
| Base2  | —       | `0`/`1`, 8 chars/byte, MSB-first           | ✅ proven |
| Base4  | —       | `0-3`, 4 chars/byte                        | ✅ proven |
| Base8  | —       | `0-7`, 3 digits/byte                       | ✅ proven |
| Base10 | —       | `0-9`, 3 digits/byte, no sign              | ✅ proven |
| Base16 | 4648 §8 | `0-9A-F`, lowercase accepted on decode     | ✅ proven |
| Base32 | 4648 §6 | `A-Z2-7`, `=` padding, lowercase on decode | ✅ proven |
| Base64 | 4648 §4 | `A-Za-z0-9+/`, `=` padding                 | ✅ proven |

**Scope: the seven block codecs are digit encodings, not numeric ones — and a numeral
layer sits beside them.** The seven bases above are `Codec (List UInt8)`: bytes ↔ the
fixed-width digit blocks that spell them (`0x05` is always `"005"` in base10, three
digits). Length, not digit spelling, is what distinguishes their inputs: `[0x05]` and
`[0x00, 0x05]` are two different byte lists and encode to two different digit strings.

**The package also carries a numeral layer**, which is `Nat`-valued and is why the
earlier claim that "there is no `Nat`/`Int`-valued codec anywhere in this tree" was
false of it (`UX-1`): `BaseN.Radix.toNat`/`ofNat`/`readNumeral` (see **Numerals**
below), `BaseN.RadixCodec.numeralIso : (b : Nat) → IsRadix b → Iso Nat (Normal
(List UInt8) (normF b))`, and `BaseN.Varint.varintValue : List UInt8 → Option Nat`.
The toolchain needs both because the `[D12]` failure `../fstar-codec` records — a
numeral reader that accepts `"01"` while its encoder emits `"1"`, making `Iso.law`
_false_ — happens the moment a `Nat` is decoded, and the numeral layer is the two
functions that make it not happen. It is **not** impossible here; it is **solved
here**, by keeping the lax fold and the strict reader as separate functions (there is
no single `Nat` codec, and that is deliberate).

That boundary is worth stating rather than leaving implicit because the numeral layer
now sits on the other side of it. **A numeral is not an `Iso` until its spelling is
canonical.** Leading zeros (and, for LEB128, overlong forms such
as `[0x80; 0x00]` vs `[0x00]`) are _padding_, not digits: they carry no numeric
information, so a decoder that accepts them and an encoder that emits one spelling are
a contradictory pair. The two sound answers, both already used here, are:

- **strict** — reject the non-canonical spelling in the decoder, so `dec` accepts
  exactly `enc`'s image and the law is true (this is `[D12]`/`[D13]`'s choice);
- **lenient** — keep the tolerance in a separately proved layer composed **outside**
  the `Iso`, which is exactly what `decodeHexFold` (base16) and `decodeB32Fold`
  (base32) do with the case pre-pass below. Lax input is absorbed by the `Normal`
  layer, never by weakening `Iso.law`.

**Which decoder owns which law — base16 and base32 are the two rows where it differs.**
For the other five bases there is exactly one decoder, so "proven" is unambiguous.
Base16 has two: the strict `decodeFull hexElem hexConsumesByte` and the tolerant
`decodeHexFold`. Base32 likewise has `decodeFullB32` and `decodeB32Fold`. In both, the
tolerant one is the strict one composed with the shared case pre-pass
(`BaseN.Common.upperBytes`) applied **outside** the `Iso`. The ownership is:

- **the strict decoder owns** `roundtrip`, `decodeFull_canonical`,
  `decodeFull_B16_char`, `decode_encode_inverse` and `encode_injective` — every one of
  them is stated over the strict alphabet, which rejects lowercase;
- **the tolerant decoder owns** `decodeHexFold_lowercase_eq` / `decodeB32Fold_lowercase_eq`
  and `decodeHexFold_roundtrip`, which is the one that ties the tolerant reading back to
  `encodeHex` — so the reading is a decoder of this package's format, not merely a
  case-folding function.

**Lowercase acceptance is a convenience, not a conformance obligation.** RFC 4648 §8
says base 16 "does not require case insensitivity; however, Base 16 decoders **MAY**
accept lowercase letters" — `MAY`, not `MUST`. The strict uppercase-only decoder is
conformant on its own. An earlier revision of this file and of `Base16.lean` claimed
§8 _required_ both cases, and a 24-theorem case-folding tier was built to satisfy the
obligation; `basen-uppercase-prepass` removed it. `codec` corrected the same misquote
in `codec-audit-round-eight` M-1.

**Base64 has no case pre-pass and must not get one**, because its alphabet uses all 64
symbols including 26 lowercase letters — there, case is _data_. See `BaseN/Base64.lean`'s
header and `Bench.b64Lower_decodes`, which asserts the difference.

The `BaseN` module **re-exports the seven per-base modules and nothing else**.
There is deliberately **no** `Base` inductive and **no** `BaseN.roundtrip`
dispatcher: each base is its own value, and a dispatcher over a radix enum would
re-introduce exactly the dispatch index this design removes.

**The law is per base, and its shape is worth stating exactly**, because the
obvious paraphrase is wrong. For the five fixed-width bases it is

```lean
theorem roundtrip (bs : List UInt8) {n : Nat} {s : Bytes n} :
    encode{X} bs = some ⟨n, s⟩ → decodeFull {x}Elem {x}ConsumesByte n s = some bs
```

i.e. _given_ the encoder's output `⟨n, s⟩`, the whole-input decoder returns the
original bytes. It is not `decode (encode bs) = some bs` — there is no total
`decode : List UInt8 → Option (List UInt8)` in this surface. The two padded
bases prove the same fact under the names
`decodeFullB32_roundtrip` / `decodeFullB64_roundtrip`, whose statement is
`encodeB{32,64} bs = some ⟨n, s⟩ → decodeFullB{32,64} s = some bs`.

`Bench.lean` (the `bench` executable) value-checks each base byte-for-byte
against RFC 4648 §10 (16/32/64) and hand vectors (2/4/8/10), plus the
rejection/canonicality cases. The checks are `example … := rfl`, so they run at
**elaboration** time: a wrong vector fails the build.

## Usage

Each base exposes a block-level `apply`/`unapply` pair (characters → bytes and
back) plus the `Codec` value and its run. The block pair has a `Repr`, so it is
what you can print directly:

```lean
import BaseN

-- Base16: one byte → two uppercase hex chars, and back.
#eval BaseN.Base16.hexBlockUnapply 0x66            -- some [54, 54] = "66"
#eval BaseN.Base16.hexBlockApply [0x36, 0x36]      -- some 102   = 0x66

-- Base64: three bytes → four base64 chars, and back.
#eval BaseN.Base64.b64BlockUnapply [0x66, 0x6F, 0x6F]        -- some [90,109,57,118] = "Zm9v"
#eval BaseN.Base64.b64BlockApply [0x5A, 0x6D, 0x39, 0x76]    -- some [102,111,111]  = [0x66,0x6F,0x6F]
```

For whole strings use the run: `encodeHex : List UInt8 → Option (Sigma fun n =>
Bytes n)` with `decodeFull hexElem hexConsumesByte : … → Option (List UInt8)`,
and `encodeB64` / `decodeFullB64` for base64. (Those return `Sigma`/`Bytes`,
which have no `Repr`, so they are checked in `Bench.lean` rather than `#eval`'d
here.)

## Numerals

The seven block codecs above speak digits. A **numeral layer** beside them speaks
`Nat`, and it is two functions on purpose, not one:

- `BaseN.Radix.toNat : Nat → List UInt8 → Option Nat` — the **lax positional fold**.
  It reads `"01"` as `1`, `"007"` as `7`, leading zeros and all.
- `BaseN.RadixCodec.readNumeral : Nat → List UInt8 → Option Nat` — the **strict
  reader**. It _rejects_ a non-canonical spelling: `readNumeral 10 "01" = none`.
- `BaseN.Radix.ofNat : Nat → Nat → List UInt8` — the encoder, which emits the
  minimal-width numeral: `ofNat 10 1 = [49] = "1"`.
- `BaseN.RadixCodec.numeralIso : (b : Nat) → IsRadix b → Iso Nat (Normal (List UInt8) (normF b))`
  — the `Iso` a numeral codec needs, stated over the **`Normal` quotient** so its
  `law` holds: `apply`/`unapply` agree because non-canonical spellings are collapsed
  by `normF` before the comparison, not accepted as distinct values.

Measured (this tree):

```lean
#eval BaseN.Radix.toNat 10 [0x30, 0x31]             -- some 1     ("01" reads as 1)
#eval BaseN.Radix.ofNat 10 1                        -- [49]       ("1")
#eval BaseN.RadixCodec.readNumeral 10 [0x30, 0x31]  -- none       (the strict reader rejects "01")
#eval BaseN.RadixCodec.readNumeral 10 [0x31]        -- some 1
```

- `BaseN.RadixCodec.readNumeralDigits : Nat → Nat → List UInt8 → Option Nat` — the
  **wire reader**: 1..`hi` alphabet digits, **no canonicality rule**, where `hi` is the
  digit-count bound the grammar states (`hexdig` is 4 at radix 16, a DNS label 63).
- `BaseN.RadixCodec.readNumeralNat : Nat → Nat → Nat → List UInt8 → Option (Fin (n+1))`
  — the same, with an **inclusive value bound** in the type (`dec-octet`'s `0..255`).

**Why `readNumeral` is not the reader a wire grammar wants.** Its canonicality rule is
`dec-octet`'s — a _decimal_ convention — and it is imposed at every radix, so
`readNumeral 16 "0007" = none` rejects a legal IPv6 group (RFC 3986's `hexdig` has no
leading-zero rule). `readNumeralDigits` is that reader, and `readNumeral` is
`readNumeralDigits` filtered by `isReduced`-strength canonicality. Measured:

```lean
#eval BaseN.RadixCodec.readNumeralDigits 16 4 [0x30,0x30,0x30,0x37]  -- some 7    (hexdig accepts "0007")
#eval BaseN.RadixCodec.readNumeral 16 [0x30,0x30,0x30,0x37]         -- none      (the strict reader does not)
#eval BaseN.RadixCodec.readNumeralDigits 10 3 [0x32,0x35,0x36]      -- some 256  (no value bound)
#eval BaseN.RadixCodec.readNumeralNat 10 3 255 [0x32,0x35,0x36]     -- none      (bound: 256 > 255)
#eval BaseN.RadixCodec.readNumeralNat 10 3 255 [0x30,0x31,0x30]     -- some 10   ("010" is a legal dec-octet)
```

**Where these live, and why there** (recorded at task 4.1 of
`codec-consumer-surface`): `RadixCodec.lean`, beside `readNumeral`, not a new
`BaseN/Numeral/Reader.lean`. The reader is made of that file's vocabulary (`digitVal`,
`toNat`, the canonicality predicates and their laws), and a new module would split
`readNumeral` from the reader that subsumes it while duplicating its imports.

**The fork, and why it exists.** `toNat` is the fold every positional base gets for
free, and it accepts `"01"`. `readNumeral` is the reader a text format should call
when it must be strict, and it accepts exactly `ofNat`'s image. If you need a total
`Nat` codec, take `numeralIso` — it is an `Iso` only because its domain is the
`Normal` quotient; a `Nat` codec over raw `List UInt8` is **false**, not merely
unproved.

### Writing a leaf `Iso`: the two theorems that close its `law`

A numeral leaf (`lean-ip`'s octet, `lean-text`'s code point) is an `Iso (List UInt8) α`
whose `apply` reads a strict numeral and whose `unapply` emits `ofNat`. Its `law` used to
be ~20 hand-written lines; these two theorems close it by rewriting:

- `BaseN.RadixCodec.isDigitsOnly_ofNat hr : isNumeralSpelling b (ofNat b n) = true` — the
  encoder's output is in the reader's domain.
- `BaseN.RadixCodec.eq_ofNat_of_toNat hr hdig h : ds = ofNat b n` from
  `isNumeralSpelling b ds = true` and `toNat b ds = some n` — a strict spelling that converts
  _is_ the encoder's output.

Both are `[propext, Quot.sound]`-only and proved from the layer's own lemmas
(`trimFor_ofNat`, `ofNat_isBlank_false`, `fixed_eq_ofNat`), not by unfolding `trimFor`.
`scratch/s51-leaf.lean` is a worked hex-digit leaf whose whole `Iso.law` is two rewrites
with these two names.

### `isReduced` means "already reduced", not "is the canonical form of"

Two predicates name a spelling's status. `isReduced b ds` is
`decide (trimFor b ds = some ds)` — "is this spelling already its own reduced form" —
so a spelling that _collapses into_ the canonical form is **not** reduced:

```lean
#eval BaseN.RadixCodec.trimFor 10 [0x30, 0x30, 0x37]           -- some [55]  ("007" -> "7")
#eval BaseN.RadixCodec.isReduced 10 [0x30, 0x30, 0x37]         -- false      ("007" is NOT reduced)
#eval BaseN.RadixCodec.isReduced 10 [0x37]                     -- true       ("7" is)
#eval BaseN.RadixCodec.isNumeralSpelling 10 [0x30, 0x30, 0x37] -- false      (`isReduced && no blank`)
```

So `isReduced 10 "007"` is **`false`**, even though `"007"` denotes the canonical value
`7`. Use `readNumeral` if what you want is "parse this strictly"; use `isReduced` only to
ask "is this string already reduced".

### The three renames, and the aliases they left behind (`UX-2`)

| old name       | new name                | why                                                                                                                                                                                 |
| -------------- | ----------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `isCanonical`  | **`isReduced`**         | it read as "is this an acceptable numeral" and meant "is this already reduced"; `isCanonical 10 "007" = false` is the opposite of the name. Two sessions stopped to re-litigate it. |
| `isDigitsOnly` | **`isNumeralSpelling`** | it is not "digits only" — it is `isReduced` and blank-free                                                                                                                          |
| `numeralText`  | **`readNumeral`**       | it is the reader, not the text                                                                                                                                                      |

Each old name is kept as a **`def` alias**, not a second theorem, and each has a `rfl`
law (`isCanonical_eq_isReduced`, `isDigitsOnly_eq_isNumeralSpelling`,
`numeralText_eq_readNumeral`) so a consumer migrating off it has something to rewrite
with. **The alias is what makes the rename safe**: `basen` is consumed by rev, so a
consumer pinning an older revision must not break on a bump.

**Removal condition, not "eventually":** each alias is removed at the first `basen`
revision that **no consumer pins** — once `lean-ip` and `lean-text`'s `flake.lock` files
name a `basen` rev at or after this change. That is checkable, and until it holds the
aliases stay.

## Varint

`BaseN.Varint.varintValue : List UInt8 → Option Nat` decodes LEB128 (a maximal
high-bit-set run plus a terminator, folded least-significant-group first).
`BaseN.Varint.varintValueAt : List UInt8 → Option (Nat × Nat)` is the single pass a
stream loop should call: it returns the **value and the number of bytes consumed**.

Measured:

```lean
#eval BaseN.Varint.varintValue [0x80, 0x80, 0x01]  -- some 16384
#eval BaseN.Varint.varintValue [0x80]              -- none  (truncated: no terminator)
#eval BaseN.Varint.varintValue []                  -- none  (empty)
```

Two things the type does not say and the module header does: **varint is not
`toNat 128`** — on `[0x80, 0x80, 0x01]` the LEB128 fold gives `16384` and a
plain base-128 `toNat` would give `1`, because the two folds reverse the group order.
And the layer **imposes no width bound**: `varintValue_lt` states the bound its run
size implies (`< 128^(k+1)`) and claims no rejection past any fixed width. A consumer
that needs a `u64` bound checks it itself.

## The substrate and proof discipline

Every codec is a pure function over the `codec` `Bytes n` (= `Fin n → UInt8`)
substrate — no `String`, no opaque buffer, no `@[extern]` C seam, no per-format
C. The `Option` in the encoder is the only partiality; a malformed input decodes
to `none`.

Beyond roundtrip, each base proves the properties that make the encoding a
**bijection with a canonical form**, not merely an invertible function:

- `encode_injective` (and `encodeB{32,64}_injective`) — encode is injective;
- the converse / canonicality law — roundtrip alone does **not** imply it — stated
  at the library's real types (`decodeFull : … → Bytes n → Option (List UInt8)`,
  `encode… : List UInt8 → Option (Σ n, Bytes n)`), e.g.

  ```
  decodeFullB32 s = some v  →  encodeB32 v = some ⟨n, s⟩     (decodeFullB32_conv)
  decodeFull digElem digConsumesByte n s = some v → encodeDig v = some ⟨n, s⟩
                                                             (decode_encode_inverse)
  ```

  **An earlier revision rendered this as `decode c = some b → encode b = c`**, and
  that matches **no declaration** in the package (`BaseN.Base16.decode` does not
  exist; `` `decode `` is `Codec.decode` in the dependency, a _list_-returning
  decoder, not this partial one). It also used the shorthand this very README
  forbids further down (`codec-audit-round-five` R6-20/R6-32). The `Σ n, Bytes n`
  in the encoder's result is the length index: the two sides are different types, so
  an equation between `c` and `b` cannot be stated without it;

- `decodeFull*_char` — a string decodes **iff** it is the canonical encoding of
  some byte list, which is what rejects non-zero pad bits
  (§3.5: `"Zh=="` and `"Zm9="` are not canonical and decode to `none`);
- per-base `rejects_overflow` **only where an overflow is reachable, which is base8
  and base10 alone** — `Base8.rejects_overflow` (`"400"` → `none`) and
  `Base10.rejects_overflow` (`"256"` → `none`). The other five bases have **no such
  theorem and no such input**: base2 (8 digits) and base4 (4 digits) top out at
  exactly 255, and base16 (2 digits), base32 (2 chars → 1 byte's worth after the
  block bijection) and base64 (2 chars) each map a _full_ block onto exactly one
  byte, so every well-formed full block is ≤ 255 by construction. The earlier
  revision named base2/base4 only, which read as though base16/32/64 were unchecked
  rather than unreachable (`codec-audit-round-six` R7-29).

The digit math is done in `Nat` (`UInt8.toNat`) with a thin `UInt8` surface; the
alphabet characters are ASCII and the **union across the seven bases is 43-122**
(`+`=43 and `/`=47 for base64, `0`-`9`=48-57, `A`-`Z`=65-90, `a`-`z`=97-122), all
`< 256`, so `UInt8.ofNat`/`.toNat` are transparent. (An earlier revision said
"48-122"; that is the union **excluding** base64's two symbols, so it was wrong for
the base where the range matters most — `codec-audit-round-five` R6-21. The `< 256`
conclusion is true either way, which is why nothing in the proofs moves.) See
`AGENTS.md`/`PAPER.md` in the sibling `lean-codec` for the
two-layer trust-seam posture this package inherits (pure-Lean spec, no Layer-2 C
here).

## Build

```bash
nix develop            # lean + lake + elan + clang on PATH
lake build             # the proof gate: zero `sorry`, zero warnings
lake build bench       # the vector lane (a wrong vector fails the build)
nix build .#native     # the Nix verification gate
nix build .#bench      # the vector lane, sandboxed (builds and runs it)
```

`Axioms.lean` is a `@[default_target]` library, so `lake build` also runs its
`#guard_msgs` gates: a `Classical.choice` regression fails the build.

## License

AGPL-3.0-or-later (or a commercial license from the author). See `LICENSE.md`.
