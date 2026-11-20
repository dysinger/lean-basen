// Copyright 2026 Department of Code LLC.
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// The hand-written C reference parser for LEB128 varint: `basen_cRefVarintDecode`.
//
// WHY THIS FILE EXISTS
//
// `BaseN.Varint.varintValue` is a *proved* fold with an unmeasured cost. Every
// performance statement this package makes needs a yardstick in the same run, and
// `AGENTS.md` records that the honest reference for a per-element codec is a
// hand-written C parser, not `memcpy` (a `memcpy` ratio is a category error: memcpy
// moves a byte, a parser does per-element work). `lean-codec` has `Codec/CRef.c` for
// exactly this reason; this is the same object for varint, and `AGENTS.md`'s
// "one bench-only reference parser per package" rule names both.
//
// WHAT IT DOES — and it must be the SAME job, or the ratio is meaningless:
//
// `BaseN.Varint.varintValue bs` decodes the *first* numeral and returns its value:
//
//     varintRun   : List UInt8 → Option (List UInt8 × UInt8)    -- (members, terminator)
//     varintValue : List UInt8 → Option Nat
//                   = shiftFold ((ms ++ [t]).map group)
//
// where `group c = c % 128` and `shiftFold gs = gs.foldr (fun g acc => acc*128 + g) 0`.
// So the value is Σ gᵢ·128ⁱ over the groups least-significant-first, and the run ends
// at the first byte whose high bit is clear (the terminator, included as the top group).
//
// This C side reads the buffer with a cursor and folds the same groups in the same
// order. It returns `(value, consumed)` where `consumed = members + 1` — the same pair
// the Lean single pass (`varintValueAt`) returns and the same length `varintRun_consumed`
// pins, so the lane can compare the two without either side converting.
//
// **THERE IS NO WIDTH REJECTION, DELIBERATELY** (design D2). The archived §11.6 said a
// future C path "should adopt `fstar`'s `EC_Overflow`-at-2^32"; this change *withdraws*
// that reading. The pure layer keeps stating its bound (`varintValue_lt`) and claims no
// rejection, so a C reference that rejected at 2^32 would be **a different function** on
// the measured domain — and a yardstick that disagrees with the spec on the inputs it
// measures is not a yardstick, it is a second implementation being compared to itself.
// The value is accumulated in `unsigned long long`, which is exact below 2^64: every
// input the lane feeds it (≤ 9 groups) is well inside that. An input long enough to
// overflow is outside the measured domain and is documented as such rather than silently
// wrapped — see the guard.
//
// WHAT IT IS NOT. It is **not** Layer 2. This is not a trust seam: nothing in the proven
// library calls it, it carries no `@[extern]` in `BaseN/`, and it is **not** part of the
// `#print axioms` gate. It is a benchmark *reference* linked only into the `bench`
// executable. The library remains pure Lean; this file parses bytes and is therefore
// deliberately outside the library's design rule — it exists to be measured against,
// never used. The `@[extern]` declaration lives in `Bench.lean`, exactly as
// `Codec/CRef.c`'s does in `lean-codec`'s `Bench.lean`.
//
// UNTERMINATED INPUT returns `none` (a `lean_object` with tag 0), matching
// `varintRun_none_of_all_high`: a run with every byte high-bit-set and no terminator has
// no value. The lane value-checks both arms.

#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>

// Decode the first LEB128 varint in `a` (a `ByteArray`).
//
// Returns `some (value, consumed)` as a `Prod Nat Nat` (a ctor with two boxed `Nat`s), or
// `none` when the buffer is exhausted before a clear-high-bit terminator.
//
// `consumed` is the number of bytes the numeral occupies, i.e. members + 1.
LEAN_EXPORT lean_obj_res basen_cRefVarintDecode(b_lean_obj_arg a) {
    size_t n = lean_sarray_size(a);
    const uint8_t *src = lean_sarray_cptr(a);

    uint64_t value = 0;
    size_t shift = 0;
    size_t i = 0;
    int terminated = 0;

    for (; i < n; i++) {
        uint8_t b = src[i];
        value |= (uint64_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0) {
            terminated = 1;
            i++;  // the terminator is consumed
            break;
        }
        shift += 7;
        // The measured domain is ≤ 9 groups, so this never fires for any input the lane
        // feeds. It is here so an out-of-domain input is a defined answer rather than
        // silent wrap-around — and it is deliberately NOT a width *rejection* (D2): it is
        // a statement about this reference's accumulator width, not about varint.
        if (shift >= 64) {
            break;
        }
    }

    if (!terminated) {
        // `none` — an unterminated run has no value (`varintRun_none_of_all_high`).
        return lean_box(0);
    }

    // `some (Prod.mk value consumed)`. `lean_box` is the scalar boxer — a `Nat` below
    // `2^63` is one tagged word, so this is the same box the Lean side's `Nat` accumulator
    // costs, and on the measured domain (≤ 9 groups ⇒ value < 2^63) it is exact.
    lean_object *consumed = lean_box((size_t)i);
    lean_object *val = lean_box((size_t)value);
    lean_object *prod = lean_alloc_ctor(0, 2, 0);  // Prod.mk
    lean_ctor_set(prod, 0, val);
    lean_ctor_set(prod, 1, consumed);
    lean_object *some = lean_alloc_ctor(1, 1, 0);  // Option.some
    lean_ctor_set(some, 0, prod);
    return some;
}
