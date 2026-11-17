/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-
# BaseN.Varint — a terminator-delimited numeral, served as a run

Every numeral in `BaseN.Radix` is **positional**: its width is a parameter of the
conversion, so `toNat b ds` is `Σ dᵢ · bⁱ` over a fixed-length digit string and
`ofNat b` emits a minimal fixed-radix numeral.

A **varint** (LEB128) is not that. Its width is determined by a *byte property*: it is
a maximal run of bytes with the high bit set, followed by one byte with the high bit
clear — the **terminator**. Nothing about the radix says where the numeral ends; the
data does. So this module serves varint as a **run with a terminator**, exactly as
`codec`'s spec prescribes under _"Runs are derived, not constructors"_: the run is a
`takeWhile`, and the value is a fold of the 7-bit groups.

## Why `varintValue` is **not** `toNat 128`

This is the point of the module and it is easy to get wrong in the direction that
happens to prove.

`toNat b ds` reads a digit string **most-significant-first**, with the *last* digit
carrying weight `b⁰`. LEB128 reads a run **least-significant-group-first**, each group
shifted by `7k`, with the terminator carrying the *highest* weight. The two agree on
every **palindromic** group list — which includes every all-equal one — so the natural
test vectors prove an equality that does not hold.

**Both columns are labelled with their type, because they are different objects.** The
left column is a `List UInt8` (bytes); the middle column is a `List Nat` (`group` of each
byte, `group c := c.toNat % 128`). The splice is easy to make and it is the defect an
earlier draft of this table contained: `[0x80, 0x80, 0x01]` as **bytes** has groups
`[0, 0, 1]`, while `[0x80, 0x80, 0x80]` as bytes has groups `[0, 0, 0]` and
`toNat 128` of it is `some 0`, not `some 1`. Measured:

| `bytes : List UInt8`       | `groups : List Nat`    | shift-fold | `toNat 128 bytes` | agree? |
| -------------------------- | ---------------------- | ---------: | ----------------: | ------ |
| `[0x01]`                   | `[1]`                  |          1 |                 1 | yes    |
| `[0x81, 0x01]`             | `[1, 1]`               |        129 |               129 | yes    |
| `[0x81, 0x81, 0x01]`       | `[1, 1, 1]`            |      16513 |             16513 | yes    |
| `[0xFF, 0xFF, 0xFF, 0x7F]` | `[127, 127, 127, 127]` |  268435455 |         268435455 | yes    |
| **`[0x80, 0x80, 0x01]`**   | `[0, 0, 1]`            | **16384**  |             **1** | **NO** |
| `[0x81, 0x00]`             | `[1, 0]`               |     **1**  |           **128** | **NO** |

The fifth row is LEB128's canonical encoding of `16384`
(`16384 = 0b100_0000_0000_0000`, groups LSB-first `0, 0, 1`). The sixth is the *simplest*
non-palindromic witness — its group list `[1, 0]` breaks the palindromic symmetry in two
elements — and it is the vector the scenario _The terminator's bits are part of the value_
already pins, so the module states both rather than choosing. The divergence shows at the
first vector whose leading group is zero, and `varintValue_ne_toNat_128` below pins the
fifth as a theorem so no later "simplification" can collapse the fold into the positional
one.

`numeralIso 128` is therefore **not built and must not be**: it would give a bijection
`Nat ↔ canonical base-128 numeral`, and a varint is not that object — its length
encodes a continuation structure, not a digit count.

## The 128 alphabet is what the run needs

`Radix.digitVal 128` is **total over bytes**, its value the byte's low seven bits
(`Radix.digitVal_128`). That is not an arbitrary choice: the run's *members* are
precisely the high-bit-set bytes, so a `c < 128` alphabet would reject the very bytes
the run is made of. The alphabet and the run agree by construction
(`group_eq_digitVal`).

## What is established, and what is not

Established: the run split and its reassembly, the fold and its range bound, the
rejection law (no terminator ⇒ `none`), the encoder, the roundtrip
`varintValue (varintEncode n) = some n` for every `Nat`, and the divergence from
`toNat 128`. Not established, deliberately:

  * any canonicity law about *which* byte strings decode to a value — a non-minimal
    encoding such as `[0x81, 0x00]` for `1` is accepted (`varintValue [0x81, 0x00] =
    some 1` while `varintEncode 1 = [0x01]`), which is LEB128's own reading and a
    property of the format rather than of this layer. **A draft of this bullet said
    `[0x81, 0x01]`, which is `129` and minimal for it** — the same splice of a byte list
    and a group list that the table above exists to prevent, in the paragraph that
    declares what this module does not claim, and nothing reads prose (§11.1);
  * **a width**: `varintValue` returns an unbounded `Nat`, so every well-terminated input
    decodes at any length — `[0xFF,0xFF,0xFF,0xFF,0x1F]` is `some 8589934591` and a ten-byte
    run is `some (2^70-1)`. There is no overflow case and no `UInt32` analogue. `fstar-codec`
    bounds differently at each of its two layers (pure: encodes `[0, 2^35)`, decodes
    unbounded; C: rejects at `2^32` with `EC_Overflow`), so there is no single behaviour to
    copy — this layer states that it has none rather than inheriting one silently (§11.2);
  * any law about **what follows** a numeral. `varintValue` decodes the **first** numeral
    and does not inspect the rest, so `[0x81,0x01,0x82,0x02]` gives `some 129` (the second
    numeral is dropped) and `[0x05,0x80,0x80]` gives `some 5` (a truncated continuation
    sequence after a complete numeral is dropped). Composing numerals in a stream is the
    run layer's job, not this fold's.

Every law here is `[propext, Quot.sound]`-only, stdlib-only.
-/

import BaseN.Radix

namespace BaseN.Varint

open BaseN.Radix

/-! ## The 7-bit group of a byte, and the continuation flag -/

/-- `group c` — the seven-bit group a byte contributes to a varint. The high bit is the
continuation flag, so it is masked off. This is the mask `fstar-codec`'s decoders write as
`b % 128`; neither package uses a shift, and on a small constant they are the same
instruction. -/
def group (c : UInt8) : Nat := c.toNat % 128

/-- `group` is exactly `digitVal 128` — the run's members are readable digits at the
digit-served radix, which is the composition this module rests on. -/
theorem group_eq_digitVal (c : UInt8) : some (group c) = digitVal 128 c := by
  unfold group
  exact (digitVal_128 c).symm

/-- The group of a byte is below 128, so `shiftFold`'s range bound applies to any run. -/
theorem group_lt (c : UInt8) : group c < 128 := by
  unfold group
  exact Nat.mod_lt _ (by omega)

/-- `highBitSet c` — `c` is a continuation byte: its value is at least `0x80`. -/
def highBitSet (c : UInt8) : Bool := decide (128 ≤ c.toNat)
def emit (gs : List Nat) : List UInt8 :=
  match gs with
  | [] => []
  | [g] => [UInt8.ofNat g]
  | g :: gs' => UInt8.ofNat (g + 128) :: emit gs'
def varintRun : List UInt8 → Option (List UInt8 × UInt8)
  | [] => none
  | c :: cs =>
    if highBitSet c then
      match varintRun cs with
      | none => none
      | some (ms, t) => some (c :: ms, t)
    else some ([], c)
def shiftFold (gs : List Nat) : Nat := gs.foldr (fun g acc => acc * 128 + g) 0

-- emit of a non-empty group list: recursive description
theorem emit_cons_cons (g x : Nat) (xs : List Nat) :
    emit (g :: x :: xs) = UInt8.ofNat (g + 128) :: emit (x :: xs) := rfl

theorem group_emit_snoc_high (g : Nat) (hlt : g < 128) :
    group (UInt8.ofNat (g + 128)) = g := by
  unfold group
  rw [UInt8.toNat_ofNat']
  omega

theorem group_emit_last (g : Nat) (hlt : g < 128) : group (UInt8.ofNat g) = g := by
  unfold group
  rw [UInt8.toNat_ofNat']
  omega

theorem high_emit_snoc (g : Nat) (hlt : g < 128) :
    highBitSet (UInt8.ofNat (g + 128)) = true := by
  unfold highBitSet
  rw [UInt8.toNat_ofNat']
  rw [decide_eq_true_eq]
  omega

theorem clear_emit_last (g : Nat) (hlt : g < 128) :
    highBitSet (UInt8.ofNat g) = false := by
  unfold highBitSet
  rw [UInt8.toNat_ofNat']
  rw [decide_eq_false_iff_not]
  omega

-- Main: varintRun of emit gs (gs non-empty, all < 128) recovers (init, last)
/-- **The run's members all have their high bit set** — "the run's members are exactly
the high-bit-set prefix", the first half, and the reason a run is not a subsequence. -/
theorem varintRun_member_high : ∀ (bs : List UInt8) (ms : List UInt8) (t : UInt8),
    varintRun bs = some (ms, t) → ∀ m ∈ ms, highBitSet m = true := by
  intro bs
  induction bs with
  | nil => intro ms t h; simp [varintRun] at h
  | cons c cs ih =>
    intro ms t h m hm
    have hstep : varintRun (c :: cs) =
        (if highBitSet c then
           match varintRun cs with
           | none => none
           | some (ms, t) => some (c :: ms, t)
         else some ([], c)) := rfl
    rw [hstep] at h
    split at h
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · next ms' t' heq =>
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hc
        · exact ih ms' t' heq m hm
    · next hc =>
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd hm (by simp)

/-- **The terminator is the first clear-high-bit byte** — the second half, and the
reason the split point is decided by the bytes rather than by a width parameter. -/
theorem varintRun_term_clear : ∀ (bs : List UInt8) (ms : List UInt8) (t : UInt8),
    varintRun bs = some (ms, t) → highBitSet t = false := by
  intro bs
  induction bs with
  | nil => intro ms t h; simp [varintRun] at h
  | cons c cs ih =>
    intro ms t h
    have hstep : varintRun (c :: cs) =
        (if highBitSet c then
           match varintRun cs with
           | none => none
           | some (ms, t) => some (c :: ms, t)
         else some ([], c)) := rfl
    rw [hstep] at h
    split at h
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · next ms' t' heq =>
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ih ms' t' heq
    · next hc =>
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact Bool.not_eq_true _ ▸ hc

/-- **A run consumes exactly its numeral and no more**: the members followed by the
terminator is a **prefix** of the input, and the remainder is trailing data that belongs
to whatever follows the numeral. This is the honest statement — a numeral does not own
the whole byte string, which is precisely what a `Codec`-level `Run` would add and this
layer does not claim. -/
theorem varintRun_reassemble : ∀ (bs : List UInt8) (ms : List UInt8) (t : UInt8),
    varintRun bs = some (ms, t) → ∃ rest, bs = ms ++ t :: rest := by
  intro bs
  induction bs with
  | nil => intro ms t h; simp [varintRun] at h
  | cons c cs ih =>
    intro ms t h
    have hstep : varintRun (c :: cs) =
        (if highBitSet c then
           match varintRun cs with
           | none => none
           | some (ms, t) => some (c :: ms, t)
         else some ([], c)) := rfl
    rw [hstep] at h
    split at h
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · next ms' t' heq =>
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rest, hrest⟩ := ih ms' t' heq
        exact ⟨rest, by rw [hrest, List.cons_append]⟩
    · next hc =>
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨cs, rfl⟩

theorem varintRun_emit : ∀ (gs : List Nat), (∀ g ∈ gs, g < 128) → gs ≠ [] →
    ∃ (ms : List UInt8) (t : UInt8), varintRun (emit gs) = some (ms, t)
      ∧ (ms ++ [t]).map group = gs := by
  intro gs
  induction gs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons g gs ih =>
    intro h _
    have hg : g < 128 := h g (List.mem_cons_self ..)
    cases gs with
    | nil =>
      -- emit [g] = [UInt8.ofNat g], single clear byte
      refine ⟨[], UInt8.ofNat g, ?_, ?_⟩
      · show varintRun [UInt8.ofNat g] = some ([], UInt8.ofNat g)
        unfold varintRun
        rw [clear_emit_last g hg]
        rfl
      · show ([] ++ [UInt8.ofNat g]).map group = [g]
        simp [group_emit_last g hg]
    | cons x xs =>
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (List.cons_ne_nil x xs)
      obtain ⟨ms, t, hrun, hmap⟩ := ih'
      refine ⟨UInt8.ofNat (g + 128) :: ms, t, ?_, ?_⟩
      · show varintRun (emit (g :: x :: xs)) = some (UInt8.ofNat (g+128) :: ms, t)
        rw [emit_cons_cons]
        unfold varintRun
        rw [high_emit_snoc g hg, ite_eq_left rfl, hrun]
      · show List.map group ((UInt8.ofNat (g + 128) :: ms) ++ [t]) = g :: x :: xs
        rw [show (UInt8.ofNat (g+128) :: ms) ++ [t] = UInt8.ofNat (g+128) :: (ms ++ [t]) from rfl]
        rw [List.map_cons, group_emit_snoc_high g hg, hmap]

def varintValue (bs : List UInt8) : Option Nat :=
  match varintRun bs with
  | none => none
  | some (ms, t) => some (shiftFold ((ms ++ [t]).map group))

def natGroups (n : Nat) : List Nat :=
  if n < 128 then [n] else n % 128 :: natGroups (n / 128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

def varintEncode (n : Nat) : List UInt8 := emit (natGroups n)

theorem natGroups_ne_nil (n : Nat) : natGroups n ≠ [] := by
  rw [natGroups]
  by_cases h : n < 128
  · rw [ite_eq_left h]; exact List.cons_ne_nil _ _
  · rw [ite_eq_right h]; exact List.cons_ne_nil _ _

theorem natGroups_lt (n : Nat) : ∀ g ∈ natGroups n, g < 128 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natGroups]
    by_cases h : n < 128
    · rw [ite_eq_left h]
      intro g hg
      rw [List.mem_singleton] at hg
      subst hg; exact h
    · rw [ite_eq_right h]
      intro g hg
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Nat.mod_lt _ (by omega)
      · exact ih (n / 128) (Nat.div_lt_self (by omega) (by omega)) g hg

theorem shiftFold_cons (g : Nat) (gs : List Nat) :
    shiftFold (g :: gs) = shiftFold gs * 128 + g := by
  unfold shiftFold; rw [List.foldr_cons]

theorem shiftFold_singleton (g : Nat) : shiftFold [g] = g := by
  rw [shiftFold_cons]
  have : shiftFold ([] : List Nat) = 0 := rfl
  rw [this]; omega

/-- **`shiftFold` is in range**: a run of `k` groups is below `128 ^ k`, which is what
makes the value a numeral of a known width. -/
theorem shiftFold_lt (gs : List Nat) (h : ∀ g ∈ gs, g < 128) :
    shiftFold gs < 128 ^ gs.length := by
  induction gs with
  | nil => show shiftFold ([] : List Nat) < 128 ^ ([] : List Nat).length
           rw [show shiftFold ([] : List Nat) = 0 from rfl]
           exact Nat.one_le_pow _ _ (by decide)
  | cons g gs ih =>
      rw [shiftFold_cons, List.length_cons, Nat.pow_succ]
      have hg : g < 128 := h g (List.mem_cons_self ..)
      have htl : ∀ x ∈ gs, x < 128 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hih := ih htl
      have hlt : shiftFold gs * 128 + g < (shiftFold gs + 1) * 128 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hle : shiftFold gs + 1 ≤ 128 ^ gs.length := by omega
      calc shiftFold gs * 128 + g < (shiftFold gs + 1) * 128 := hlt
        _ ≤ 128 ^ gs.length * 128 := Nat.mul_le_mul_right _ hle
        _ = 128 ^ gs.length * 128 ^ 1 := by rw [Nat.pow_one]
        _ = 128 ^ (gs.length + 1) := (Nat.pow_add _ _ _).symm

theorem shiftFold_natGroups : ∀ n, shiftFold (natGroups n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natGroups]
    by_cases h : n < 128
    · rw [ite_eq_left h, shiftFold_singleton]
    · rw [ite_eq_right h, shiftFold_cons, ih (n / 128) (Nat.div_lt_self (by omega) (by omega))]
      rw [Nat.mul_comm]
      rw [Nat.div_add_mod]

theorem varintValue_varintEncode (n : Nat) : varintValue (varintEncode n) = some n := by
  unfold varintEncode
  obtain ⟨ms, t, hrun, hmap⟩ := varintRun_emit (natGroups n) (natGroups_lt n) (natGroups_ne_nil n)
  unfold varintValue
  rw [hrun]
  show some (shiftFold (List.map group (ms ++ [t]))) = some n
  rw [hmap, shiftFold_natGroups]


/-! ## The rejection law, and the vectors the spec names

The rejection law is `varintRun`'s `[]` case: a run with **no** terminator — every byte
high-bit-set and the input exhausted — is `none`, not a partial value.

**`none` means exactly that and nothing more.** `varintValue bs = none` holds iff
`varintRun bs = none`, so the two absences coincide (`varintValue_none_iff`) — but that
is a statement about *unterminated input*, not a claim that `none` is the only way a byte
string can fail to be a single well-formed numeral. It is not: `varintValue` decodes the
**first** numeral and never inspects what follows, so `[0x05, 0x80, 0x80]` is
`some 5` with two bytes of truncated continuation discarded, and `[0x81, 0x01, 0x82,
0x02]` is `some 129` with a whole second numeral discarded. Rejecting either is the
stream layer's job, and this layer does not claim it. -/

/-- **No terminator ⇒ no value.** A byte list in which every byte has its high bit set
has no terminator, so `varintRun` is `none` and `varintValue` is `none`. -/
theorem varintRun_none_of_all_high : ∀ (bs : List UInt8), (∀ b ∈ bs, highBitSet b = true) →
    varintRun bs = none := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    have hc : highBitSet c = true := h c (List.mem_cons_self ..)
    have hcs : ∀ b ∈ cs, highBitSet b = true := fun b hb => h b (List.mem_cons_of_mem _ hb)
    show (if highBitSet c then
            match varintRun cs with
            | none => none
            | some (ms, t) => some (c :: ms, t)
          else some ([], c)) = none
    rw [hc, ite_eq_left rfl, ih hcs]

/-- The rejection law at the value: an unterminated run is `none`, not a truncated
number. -/
theorem varintValue_no_terminator (bs : List UInt8) (h : ∀ b ∈ bs, highBitSet b = true) :
    varintValue bs = none := by
  unfold varintValue
  rw [varintRun_none_of_all_high bs h]

/-- **What `none` actually means**: the absence of a value and the absence of a run split
are the *same* fact, in both directions. This is the honest version of the claim the
section docstring used to make in prose — `varintValue` is `varintRun` composed with the
fold, so it can only answer `none` when the run has none.

It is deliberately **not** a claim that `none` covers every malformed input: a
well-terminated numeral followed by anything at all still answers `some`, which is why
`varintValue` is not a validator. -/
theorem varintValue_none_iff (bs : List UInt8) :
    varintValue bs = none ↔ varintRun bs = none := by
  unfold varintValue
  cases varintRun bs with
  | none => simp
  | some p => simp

/-! ### The boundary vectors the spec names

Each is an `example` closed by `decide`, so the number is the library's and not a
comment: the three value vectors, the shared-members pair, and the divergence from
`toNat 128`. -/

/-- `[0x81, 0x01]` — groups `[1, 1]`, value `129`. -/
example : varintValue [0x81, 0x01] = some 129 := by decide

/-- `[0x81, 0x00]` shares its **members** with `[0x81, 0x01]` and takes a different
value, so folding the members alone would lose the final group. -/
example : varintValue [0x81, 0x00] = some 1 := by decide

/-- `[0xFF, 0xFF, 0xFF, 0x7F]` — the maximum a four-byte varint carries. -/
example : varintValue [0xFF, 0xFF, 0xFF, 0x7F] = some 268435455 := by decide

/-- `[0x80, 0x80, 0x01]` as **bytes** — LEB128's canonical `16384`, groups `[0, 0, 1]`. -/
example : varintValue [0x80, 0x80, 0x01] = some 16384 := by decide

/-- `[0x81, 0x00]` — the simplest **non-palindromic** witness: groups `[1, 0]`, value
`1`, and `toNat 128` over the same bytes is `128`. Two elements are enough to break the
palindromic symmetry, so a reader who wants the smallest counterexample needs this row,
not the four-element one. -/
example : varintValue [0x81, 0x00] = some 1 := by decide
example : toNat 128 [0x81, 0x00] = some 128 := by decide

/-- **The folds differ where they differ.** On `[0x80, 0x80, 0x01]` the shift-fold gives
`16384` and the positional `toNat 128` gives `1`, which is why this module states its
value with a dedicated fold and never claims `varintValue = toNat 128` at any radix.

The witness is deliberate: the two folds agree whenever the group list is palindromic,
so an all-equal-group vector would prove the opposite of the claim. -/
theorem varintValue_ne_toNat_128 :
    varintValue [0x80, 0x80, 0x01] ≠ toNat 128 [0x80, 0x80, 0x01] := by
  rw [show varintValue [0x80, 0x80, 0x01] = some 16384 from by decide]
  rw [show toNat 128 [0x80, 0x80, 0x01] = some 1 from by decide]
  simp

/-! ## The width contract, stated as theorems

`varintValue` returns an **unbounded** `Nat`: there is no overflow case, because the
return type cannot overflow. That is not the absence of a contract — it is a contract
stated at the wrong place, so the section above declares it in prose and this section
states it in theorems, which is where a contract belongs.

The composition a fixed-width consumer needs is: *if the run's member count is bounded,
the value is bounded.* `varintValue_lt` gives it, and `varintWidth` is the module's only
statement of a width — a `Nat` bound the caller chooses, not one this layer assumes. A
caller targeting a `UInt32` wire format instantiates it at `k = 5` and must discharge the
member-count hypothesis itself, because *this layer does not check it*: running a vat's
worth of high-bit-set bytes is a well-terminated numeral here, and rejecting it is the
wire format's job. `fstar-codec` splits the same question across two layers (pure encodes
`[0, 2^35)`, C rejects at `2^32`); this package has one layer, so it states the bound and
the hypothesis separately and lets the caller join them. -/

/-- **The value is bounded by the member count.** A run of `k + 1` bytes (members plus
terminator) decodes below `128 ^ (k + 1)`, which is the width contract a fixed-size
consumer needs — stated as a function of the input's length, not assumed. -/
theorem varintValue_lt {bs : List UInt8} {ms : List UInt8} {t : UInt8} {k : Nat}
    (h : varintRun bs = some (ms, t)) (hk : ms.length = k) :
    ∃ v, varintValue bs = some v ∧ v < 128 ^ (k + 1) := by
  refine ⟨shiftFold ((ms ++ [t]).map group), ?_, ?_⟩
  · unfold varintValue; rw [h]
  · have hall : ∀ g ∈ (ms ++ [t]).map group, g < 128 := by
      intro g hg
      rw [List.mem_map] at hg
      obtain ⟨c, -, rfl⟩ := hg
      exact group_lt c
    have hlen : ((ms ++ [t]).map group).length = k + 1 := by
      rw [List.length_map, List.length_append, hk]
      rfl
    have := shiftFold_lt ((ms ++ [t]).map group) hall
    rw [hlen] at this
    exact this

/-- **The consumed length is computable and it is `ms.length + 1`.** `fstar-codec`'s
decoder returns `out_pos` directly; this one returns the members, from which the count is
`length + 1`. Stating it as a theorem is what makes the value a cursor advance rather than
a fact about a prefix — and it is the fact `varintRun_reassemble` states only
existentially (`∃ rest`). -/
theorem varintRun_consumed {bs : List UInt8} {ms : List UInt8} {t : UInt8}
    (h : varintRun bs = some (ms, t)) :
    ∃ rest, bs = ms ++ t :: rest ∧ ms.length + 1 + rest.length = bs.length := by
  obtain ⟨rest, hrest⟩ := varintRun_reassemble bs ms t h
  refine ⟨rest, hrest, ?_⟩
  rw [hrest, List.length_append, List.length_cons]
  omega

/-- **A consumed run is non-empty.** At least the terminator is consumed, so a cursor
always advances — the property a stream loop would need to terminate. -/
theorem varintRun_consumed_pos {bs : List UInt8} {ms : List UInt8} {t : UInt8}
    (_h : varintRun bs = some (ms, t)) : 0 < ms.length + 1 := Nat.succ_pos _

end BaseN.Varint
