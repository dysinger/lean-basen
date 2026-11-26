/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

import Codec.Combinators
import Codec.Normal

/-!
# BaseN.Common — generic fixed-width leaf lemmas

The uniform-leaf recipe (established in `BaseN.Base8`) decomposes into a *generic*
part — productivity and unambiguity lemmas over `satisfy`/`count`/`iso`/`seq` that
hold for any byte predicate and any block width — and a *per-base* part (digit
arithmetic, the block `Iso`, and the `Rel <elem> …` length-pinning).  This module
holds the generic part so each base reuses it verbatim rather than re-deriving it.

Everything here is `[propext, Quot.sound]`-only, stdlib-only (no mathlib, no
`norm_num`/`Classical.choice`).
-/

namespace BaseN.Common

open Codec

/-! ## Generic productivity lemmas (composition preserves `Productive`) -/

/-- `iso` preserves productivity. -/
theorem Productive_iso {α β : Type} (i : Iso α β) (d : Codec α) (h : Productive d) :
    Productive (Codec.iso i d) := by
  intro x n s hrel
  rw [Rel_iso] at hrel
  rcases hrel with ⟨a, _, hda⟩
  exact h a s hda

/-- `seq` is productive when the left component is. -/
theorem Productive_seq_left {α β : Type} (d₁ : Codec α) (d₂ : Codec β)
    (h : Productive d₁) : Productive (Codec.seq d₁ d₂) := by
  intro x n s hrel
  rw [Rel_seq] at hrel
  rcases hrel with ⟨m, hm, s₁, _s₂, _, hr₁, _⟩
  have hmpos : m ≠ 0 := h _ s₁ hr₁
  omega

/-- `count (k+1) p` is productive when `p` is. -/
theorem Productive_count_succ {α : Type} (p : Codec α) (k : Nat) (h : Productive p) :
    Productive (count (k + 1) p) := by
  rw [count]
  exact Productive_iso (Iso.cons) (Codec.seq p (count k p))
        (Productive_seq_left p (count k p) h)

/-- `satisfy p` is productive. -/
theorem Productive_satisfy (p : UInt8 → Bool) : Productive (Codec.satisfy p) :=
  (productive_iff_consumesByte (Codec.satisfy p)).2 (satisfyConsumesByte p)

/-- `count (k+1) (satisfy p)` is productive. -/
theorem Productive_count_satisfy_succ (p : UInt8 → Bool) (k : Nat) :
    Productive (count (k + 1) (Codec.satisfy p)) :=
  Productive_count_succ (Codec.satisfy p) k (Productive_satisfy p)

/-! ## Generic unambiguity lemmas -/

/-- `satisfy p` is unambiguous: the byte it relates is the unique content of the
single-byte string. -/
theorem Unambiguous_satisfy (p : UInt8 → Bool) :
    Unambiguous (Codec.satisfy p) := by
  intro x y n s hx hy
  rw [Rel_satisfy] at hx hy
  rcases hx with ⟨hpx, hn, hxs⟩
  rcases hy with ⟨hpy, hn', hys⟩
  subst n
  have hxs' : s = single x := by simpa using hxs
  have hys' : s = single y := by simpa using hys
  rw [hys'] at hxs'
  have hxy : single y ⟨0, Nat.zero_lt_one⟩ = single x ⟨0, Nat.zero_lt_one⟩ :=
    congrFun hxs' ⟨0, Nat.zero_lt_one⟩
  simp [single] at hxy
  exact hxy.symm

/-- `satisfy p` is functional: a `p`-byte relates to a unique (length-1) string. -/
theorem Functional_satisfy (p : UInt8 → Bool) : Functional (Codec.satisfy p) := by
  intro x n₁ n₂ s₁ s₂ h₁ h₂
  rw [Rel_satisfy] at h₁ h₂
  rcases h₁ with ⟨_, hn₁, hs₁⟩
  rcases h₂ with ⟨_, hn₂, hs₂⟩
  subst n₁; subst n₂
  have hs₁' : s₁ = single x := by simpa using hs₁
  have hs₂' : s₂ = single x := by simpa using hs₂
  rw [hs₁', hs₂']

/-- `count k (satisfy p)` is functional: a list value relates to a unique `Bytes k`. -/
theorem Functional_count_satisfy (p : UInt8 → Bool) (k : Nat) :
    Functional (count k (Codec.satisfy p)) := by
  intro xs n₁ n₂ s₁ s₂ h₁ h₂
  induction k generalizing xs n₁ n₂ s₁ s₂ with
  | zero =>
      rw [Rel_count_zero] at h₁ h₂
      rcases h₁ with ⟨hx₁, hn₁⟩; rcases h₂ with ⟨hx₂, hn₂⟩
      subst n₁; subst n₂
      apply Sigma.ext
      · rfl
      · apply heq_of_eq; apply Bytes.ext; intro i; exact Fin.elim0 i
  | succ k ih =>
      rw [count, Rel_iso] at h₁ h₂
      rcases h₁ with ⟨a₁, ha₁, hseq₁⟩
      rcases h₂ with ⟨a₂, ha₂, hseq₂⟩
      rw [Rel_seq] at hseq₁ hseq₂
      rcases hseq₁ with ⟨m₁, hm₁, s₁₁, s₁₂, hsp₁, hr₁₁, hr₁₂⟩
      rcases hseq₂ with ⟨m₂, hm₂, s₂₁, s₂₂, hsp₂, hr₂₁, hr₂₂⟩
      rw [Rel_satisfy] at hr₁₁ hr₂₁
      rcases hr₁₁ with ⟨_, hn₁₁, hs₁₁⟩
      rcases hr₂₁ with ⟨_, hn₂₁, hs₂₁⟩
      subst m₁; subst m₂
      have hx : a₁.1 :: a₁.2 = xs := by simpa [Iso.cons] using ha₁
      have hy : a₂.1 :: a₂.2 = xs := by simpa [Iso.cons] using ha₂
      have hhead : a₁.1 = a₂.1 := (List.cons.inj (hx.trans hy.symm)).1
      have htail : a₁.2 = a₂.2 := (List.cons.inj (hx.trans hy.symm)).2
      have hpre : s₁₁ = s₂₁ := by
        have hs₁₁' : s₁₁ = single a₁.1 := by simpa using hs₁₁
        have hs₂₁' : s₂₁ = single a₂.1 := by simpa using hs₂₁
        rw [hs₁₁', hs₂₁', hhead]
      have htail' : (⟨n₁ - 1, s₁₂⟩ : Sigma fun k => Bytes k) = ⟨n₂ - 1, s₂₂⟩ :=
        ih a₁.2 s₁₂ s₂₂ hr₁₂ (by simpa [htail] using hr₂₂)
      have hfst : n₁ - 1 = n₂ - 1 := by simpa using (congrArg Sigma.fst htail')
      have hn : n₁ = n₂ := by omega
      subst n₂
      have hb : s₁₂ = s₂₂ := by
        cases htail'
        rfl
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        rw [hsp₁, hsp₂]
        rw [hpre, hb]

/-- `iso` preserves functionality: a functional inner description yields a
functional iso-description (`i.unapply` being a total function makes the
pre-image unique). -/
theorem Functional_iso {α β : Type} (i : Iso α β) (d : Codec α) (hd : Functional d) :
    Functional (Codec.iso i d) := by
  intro b n₁ n₂ s₁ s₂ h₁ h₂
  rw [Rel_iso] at h₁ h₂
  rcases h₁ with ⟨a₁, ha₁, hr₁⟩
  rcases h₂ with ⟨a₂, ha₂, hr₂⟩
  have hu₁ : i.unapply b = some a₁ := (i.law a₁ b).1 ha₁
  have hu₂ : i.unapply b = some a₂ := (i.law a₂ b).1 ha₂
  have ha : a₁ = a₂ := Option.some.inj (hu₁.symm.trans hu₂)
  subst a₂
  exact hd a₁ s₁ s₂ hr₁ hr₂

/-- `Rel (count k (satisfy p)) xs s` pins the byte length: `n = k`. -/
theorem Rel_count_satisfy_len (p : UInt8 → Bool) (k : Nat) (xs : List UInt8)
    {n : Nat} (s : Bytes n) :
    Rel (count k (Codec.satisfy p)) xs s → n = k := by
  induction k generalizing xs n s with
  | zero =>
      intro h
      rw [Rel_count_zero] at h
      exact h.2
  | succ k ih =>
      intro h
      rw [count, Rel_iso] at h
      rcases h with ⟨a, ha, hseq⟩
      rw [Rel_seq] at hseq
      rcases hseq with ⟨m, hm, s₁, s₂, hs, hr₁, hr₂⟩
      rw [Rel_satisfy] at hr₁
      rcases hr₁ with ⟨_, hn1, _⟩
      subst hn1
      have htail : n - 1 = k := ih a.2 s₂ hr₂
      omega

/-- Every byte of a `count k (satisfy p)`-related string satisfies `p` (the
*backward* direction of the alphabet-only encoding property): if the relation
holds, each of the `k` bytes is a `p`-byte. This is the primitive the
canonical-encoding and rejection theorems descend through. -/
theorem Rel_count_satisfy_forall (p : UInt8 → Bool) (k : Nat) (xs : List UInt8)
    {n : Nat} (s : Bytes n) :
    Rel (count k (Codec.satisfy p)) xs s → ∀ i : Fin n, p (s i) = true := by
  intro h
  induction k generalizing xs n s with
  | zero =>
      rw [Rel_count_zero] at h
      rcases h with ⟨_, hn⟩
      subst n
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      rw [count, Rel_iso] at h
      rcases h with ⟨a, ha, hseq⟩
      rw [Rel_seq] at hseq
      rcases hseq with ⟨m, hm, s₁, s₂, hs, hr₁, hr₂⟩
      rw [Rel_satisfy] at hr₁
      rcases hr₁ with ⟨hp1, hn1, hs1⟩
      subst m
      intro i
      have hs1' : s₁ = single a.1 := by simpa using hs1
      by_cases hi : i.val < 1
      · have hle : i.val = 0 := by omega
        have hbv : s ⟨i.val, i.isLt⟩ = a.1 := by
          rw [hs]
          rw [splice_prefix_read (by omega : 1 ≤ n) s₁ s₂ ⟨i.val, i.isLt⟩ (by omega)]
          rw [hs1']
          rfl
        rw [hbv]
        exact hp1
      · have hbv : s ⟨i.val, i.isLt⟩ = s₂ ⟨i.val - 1, by omega⟩ := by
          rw [hs]
          rw [splice_apply]
          unfold concat
          rw [cast_fin_symm]
          · dsimp
            simp [hi]
          · omega
        rw [hbv]
        exact ih a.2 s₂ hr₂ ⟨i.val - 1, by omega⟩

/-- `Rel (count k (satisfy p)) xs s` forces `xs.length = k` (the mirror of
`Rel_count_satisfy_len`, which pins the byte length `n = k`). Together they give
`n = xs.length`, the fact the content-extraction lemma needs for `List` indexing. -/
theorem Rel_count_satisfy_length (p : UInt8 → Bool) (k : Nat) (xs : List UInt8)
    {n : Nat} (s : Bytes n) :
    Rel (count k (Codec.satisfy p)) xs s → xs.length = k := by
  intro h
  induction k generalizing xs n s with
  | zero =>
      rw [Rel_count_zero] at h
      rcases h with ⟨hxs, _⟩
      rw [hxs]
      rfl
  | succ k ih =>
      rw [count] at h
      rw [Rel_iso] at h
      rcases h with ⟨a, ha, hseq⟩
      have hxssplit : a.1 :: a.2 = xs := by
        unfold Iso.cons at ha
        cases ha
        rfl
      rw [Rel_seq] at hseq
      rcases hseq with ⟨m, _hm, s₁, s₂, _hs, _hr₁, hr₂⟩
      rw [← hxssplit]
      simp
      exact ih a.2 s₂ hr₂

/-- **Content extraction**: `Rel (count k (satisfy p)) xs s` pins `s` to the byte image
of `xs` exactly (`List.ofFn s = xs`). The `Rel_count_satisfy_forall` predicate form
only gives `p (s i) = true`; this sharper form recovers the actual bytes, which is
what the padded-base block/tail split needs to separate a full-block run from a
terminal tail at the pad boundary. `[propext, Quot.sound]`-only. -/
theorem Rel_count_satisfy_ofFn (p : UInt8 → Bool) (k : Nat) (xs : List UInt8)
    {n : Nat} (s : Bytes n)
    (h : Rel (count k (Codec.satisfy p)) xs s) :
    List.ofFn s = xs := by
  induction k generalizing xs n s with
  | zero =>
      rw [Rel_count_zero] at h
      rcases h with ⟨hxs, hn⟩
      subst xs
      subst n
      simp
  | succ k ih =>
      rw [count] at h
      rw [Rel_iso] at h
      rcases h with ⟨a, ha, hseq⟩
      have hxssplit : a.1 :: a.2 = xs := by
        unfold Iso.cons at ha
        cases ha
        rfl
      rw [Rel_seq] at hseq
      rcases hseq with ⟨m, hm, s₁, s₂, hs, hr₁, hr₂⟩
      rw [Rel_satisfy] at hr₁
      rcases hr₁ with ⟨_hp, hn1, hs1⟩
      cases hn1
      have hs1' : s₁ = single a.1 := by simpa using hs1
      have htail : List.ofFn s₂ = a.2 := ih a.2 s₂ hr₂
      rw [← hxssplit]
      rw [hs]
      change List.ofFn (splice hm s₁ s₂) = a.1 :: a.2
      rw [← htail]
      rw [hs1']
      change List.ofFn (splice hm (single a.1) s₂) = a.1 :: List.ofFn s₂
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_ofFn]
      by_cases hi : i < n
      · simp [hi]
        by_cases h1 : i < 1
        · have hb : (splice hm (single a.1) s₂) ⟨i, hi⟩ = a.1 := by
            rw [splice_prefix_read hm (single a.1) s₂ ⟨i, hi⟩ (by omega)]
            rfl
          have iz : i = 0 := by omega
          subst i
          simp
          exact hb
        · have hb : (splice hm (single a.1) s₂) ⟨i, hi⟩ = s₂ ⟨i - 1, by omega⟩ := by
            rw [splice_apply]
            unfold concat
            rw [cast_fin_symm]
            · dsimp
              simp [show ¬ i < 1 by omega]
            · omega
          rw [hb]
          rw [List.getElem?_cons]
          have hne : i ≠ 0 := by omega
          simp [hne, show i - 1 < n - 1 by omega]
      · simp [hi]
        omega
theorem relRepeat_forall {α : Type} {R : α → {m : Nat} → Bytes m → Prop}
    (p : UInt8 → Bool)
    (hstep : ∀ x {m : Nat} (s : Bytes m), R x s → ∀ i : Fin m, p (s i) = true) :
    ∀ (xs : List α) (n : Nat) (s : Bytes n),
      relRepeat R xs n s → ∀ i : Fin n, p (s i) = true := by
  intro xs
  induction xs with
  | nil =>
      intro n s h i
      rw [relRepeat_nil] at h
      subst n
      exact Fin.elim0 i
  | cons x rest ih =>
      intro n s h i
      rw [relRepeat_cons] at h
      rcases h with ⟨m, hm, s₁, s₂, hs, hx, hr⟩
      by_cases hi : i.val < m
      · have hbv : s i = s₁ ⟨i.val, hi⟩ := by
          rw [hs]
          exact splice_prefix_read hm s₁ s₂ i hi
        rw [hbv]
        exact hstep x s₁ hx ⟨i.val, hi⟩
      · have hbv : s i = s₂ ⟨i.val - m, by omega⟩ := by
          rw [hs]
          rw [splice_apply]
          unfold concat
          rw [cast_fin_symm]
          · dsimp
            simp [hi]
          · omega
        rw [hbv]
        exact ih (n - m) s₂ hr ⟨i.val - m, by omega⟩

/-- `relRepeat` is functional when its step relation is (`relFunctional R`): a list
value relates to at most one length+bytes pair. This is the repeat-level mirror of
`relFunctional`, and it is the single lemma the converse theorems (decode→encode)
close with (together with `encodeRepeat_ne_none`/`encodeRepeat_rel`). -/
theorem relRepeat_functional {α : Type} {R : α → {m : Nat} → Bytes m → Prop} (hR : relFunctional R) :
    ∀ (xs : List α) {n₁ n₂ : Nat} (s₁ : Bytes n₁) (s₂ : Bytes n₂),
      relRepeat R xs n₁ s₁ → relRepeat R xs n₂ s₂ → (⟨n₁, s₁⟩ : Sigma fun k => Bytes k) = ⟨n₂, s₂⟩ := by
  intro xs
  induction xs with
  | nil =>
      intro n₁ n₂ s₁ s₂ h₁ h₂
      rw [relRepeat_nil] at h₁ h₂
      subst n₁; subst n₂
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Bytes.ext; intro i; exact Fin.elim0 i
  | cons x rest ih =>
      intro n₁ n₂ s₁ s₂ h₁ h₂
      rw [relRepeat_cons] at h₁ h₂
      rcases h₁ with ⟨m₁, hm₁, s₁₁, s₁₂, hs₁, hx₁, hr₁⟩
      rcases h₂ with ⟨m₂, hm₂, s₂₁, s₂₂, hs₂, hx₂, hr₂⟩
      have hp : (⟨m₁, s₁₁⟩ : Sigma fun k => Bytes k) = ⟨m₂, s₂₁⟩ := hR x s₁₁ s₂₁ hx₁ hx₂
      cases hp
      have hfull := ih s₁₂ s₂₂ hr₁ hr₂
      have hl : n₁ - m₁ = n₂ - m₁ := congrArg (Sigma.fst (β := fun k => Bytes k)) hfull
      have hn : n₁ = n₂ := by omega
      subst n₂
      have hb : s₁₂ = s₂₂ := by
        cases hfull
        rfl
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        rw [hs₁, hs₂]
        rw [hb]

/-- Encoder completeness for repetition: if `relRepeat (Rel p) xs n s` and `Rel p` is
functional, then `encodeRepeat p xs = some ⟨n, s⟩`. This is the repetition mirror of
`encode_of_decode` (the decode→encode converse), and it is what the per-base
converse theorems (`decodeFull … = some v → encode{X} v = some ⟨n, s⟩`) reduce to. -/
theorem encodeRepeat_of_rel {α : Type} (p : Codec α) (hR : relFunctional (Rel p)) :
    ∀ (xs : List α) {n : Nat} (s : Bytes n), relRepeat (Rel p) xs n s → encodeRepeat p xs = some ⟨n, s⟩ := by
  intro xs n s hrel
  have hne : encodeRepeat p xs ≠ none := encodeRepeat_ne_none p xs s hrel
  cases he : encodeRepeat p xs with
  | none => exact False.elim (hne he)
  | some e =>
      rcases e with ⟨n', s'⟩
      have hrel' : relRepeat (Rel p) xs n' s' := encodeRepeat_rel p xs he
      have hpin : (⟨n, s⟩ : Sigma fun k => Bytes k) = ⟨n', s'⟩ := relRepeat_functional hR xs s s' hrel hrel'
      cases hpin
      rfl

/-- `count k (satisfy p)` is unambiguous: the list of bytes is uniquely
determined by the byte string. -/
theorem count_satisfy_unambiguous (p : UInt8 → Bool) (k : Nat) :
    Unambiguous (count k (Codec.satisfy p)) := by
  intro xs ys n s hx hy
  induction k generalizing xs ys n s with
  | zero =>
      rw [Rel_count_zero] at hx hy
      exact hx.1.trans hy.1.symm
  | succ k ih =>
      rw [count, Rel_iso] at hx hy
      rcases hx with ⟨ax, hax, hseqx⟩
      rcases hy with ⟨ay, hay, hseqy⟩
      rw [Rel_seq] at hseqx hseqy
      rcases hseqx with ⟨mx, hmx, s₁x, s₂x, hsx, hr₁x, hr₂x⟩
      rcases hseqy with ⟨my, hmy, s₁y, s₂y, hsy, hr₁y, hr₂y⟩
      rw [Rel_satisfy] at hr₁x hr₁y
      rcases hr₁x with ⟨_, hnx, hs₁x⟩
      rcases hr₁y with ⟨_, hny, hs₁y⟩
      subst mx
      subst my
      have hs₁x' : s₁x = single ax.1 := by simpa using hs₁x
      have hs₁y' : s₁y = single ay.1 := by simpa using hs₁y
      rw [Iso.cons] at hax hay
      dsimp at hax hay
      have hax' : ax.1 :: ax.2 = xs := Option.some.inj hax
      have hay' : ay.1 :: ay.2 = ys := Option.some.inj hay
      have h0lt : 0 < n := by omega
      have hx0 : s ⟨0, h0lt⟩ = ax.1 := by
        rw [hsx]
        rw [splice_prefix_read hmx s₁x s₂x ⟨0, h0lt⟩ (by simp)]
        rw [hs₁x']
        rfl
      have hy0 : s ⟨0, h0lt⟩ = ay.1 := by
        rw [hsy]
        rw [splice_prefix_read hmy s₁y s₂y ⟨0, h0lt⟩ (by simp)]
        rw [hs₁y']
        rfl
      have hhead : ax.1 = ay.1 := by
        rw [← hx0, ← hy0]
      have htailEq : s₂x = s₂y := by
        rw [← bdrop_splice hmx s₁x s₂x, ← bdrop_splice hmy s₁y s₂y]
        congr 1
        rw [← hsx]
        rw [hsy]
      have htail : ax.2 = ay.2 := by
        exact ih s₂x hr₂x (by simpa [htailEq] using hr₂y)
      rw [← hax', ← hay']
      rw [hhead, htail]

/-- `iso` preserves unambiguity: if `d` is unambiguous, so is `iso i d`. -/
theorem Unambiguous_iso {α β : Type} (i : Iso α β) (d : Codec α) (h : Unambiguous d) :
    Unambiguous (Codec.iso i d) := by
  intro x y n s hx hy
  rw [Rel_iso] at hx hy
  rcases hx with ⟨ax, hax, hx⟩
  rcases hy with ⟨ay, hay, hy⟩
  have ha : ax = ay := h s hx hy
  subst ha
  have hxy : some x = some y := by rw [← hax, hay]
  exact Option.some.inj hxy

/-- The generic `ConsumesByte` witness for a fixed-width `count (k+1) (satisfy p)`
leaf: productivity follows from the generic productivity lemmas (each step consumes
`k+1 ≥ 1` bytes, so a `count 0` leaf — which would match the empty string — is
correctly excluded). -/
theorem consumesByte_count_satisfy_succ (p : UInt8 → Bool) (k : Nat) :
    ConsumesByte (count (k + 1) (Codec.satisfy p)) := by
  rw [← productive_iff_consumesByte (count (k + 1) (Codec.satisfy p))]
  exact Productive_count_satisfy_succ p k

/-! ## The first-class run value (`Run`)

`many` is a *derived* combinator (the paper §3.4 derives `many p = nil $ pure ()
| cons $ p ∗ many p`; F\* has no `many`, just `satisfy_many0`), realized by the
already-proved `relRepeat`/`decodeRepeat`/`encodeRepeat` triple.  A concrete
format surfaces unbounded repetition as a **first-class `Run` value** — a
`structure` bundling the element description and its productivity witness, with
the three interpretations *inherited* (never re-defined) — so a consumer holds
one value and calls one `decode`/`encode`, never names a bespoke per-format
function.

`Run` is polymorphic in the element value type `α`: the fixed-width bases
(2/4/8/10/16) have `α = UInt8` (one byte per element, a `Codec UInt8`); the
cross-byte bit-packing bases (32/64) have `α = List UInt8` (a whole block per
element, a `Codec (List UInt8)`).  The value of a `Run α` is `List α`; there is
**no** facade, so the padded bases `Codec (List UInt8)` value stays `List (List UInt8)`
(a list of blocks) and the whole-input surface flattens it to `List UInt8` via the
`B32`/`B64` canonical block/tail spine. -/
structure Run (α : Type) where
  /-- The element (or block) description. -/
  elem : Codec α
  /-- The productivity witness: every element step consumes ≥ 1 byte, which is
  the guard under which `decodeRepeat` is total. -/
  step : ConsumesByte elem

namespace Run

/-- The inherited whole-input decoder: `decodeRepeat elem step` with
full-consumption. Yields `Option (List α)` over a `Bytes n`. -/
def decodeFull (r : Run α) {n : Nat} (s : Bytes n) : Option (List α) :=
  Codec.decodeFull r.elem r.step n s

/-- The inherited repetition decoder (all prefixes, for a `Bytes n`). -/
def decode (r : Run α) {n : Nat} (s : Bytes n) : List (List α × Suffix n) :=
  decodeRepeat r.elem r.step n s

/-- The inherited encoder: `encodeRepeat elem`. Yields the concatenated
length-indexed bytes. -/
def encode (r : Run α) (xs : List α) : Option (Sigma fun n => Bytes n) :=
  encodeRepeat r.elem xs

/-- The inherited least-fixpoint relation: `relRepeat (Rel elem)`. -/
def rel (r : Run α) : List α → (n : Nat) → Bytes n → Prop :=
  relRepeat (Rel r.elem)

end Run

/-! ## The second run shape (`RunThenTail`)

`Run` describes **unbounded repetition and nothing else**: its decoder is
`Codec.decodeFull r.elem r.step n s`, whose codomain is `Option (List α)`.  For an
element of type `List UInt8` that is `Option (List (List UInt8))` — **a list of
blocks** — while every base in this package decodes whole input to
`Option (List UInt8)`.  So a `Run` **cannot** carry the padded pair's whole-input
decoder: the type says so, before any question of spelling arises.

A structure *extending* `Run` inherits that projection and does not help (proved by
`rfl` in `basen-consumer-surface`'s probe).  Overriding it would mean overriding
`decodeFull`, `encode` **and** `rel` — three of the four interpretations — after which
the value is a different type wearing `Run`'s constructor.

So the composition gets its own value: a full-block element and its witness, then a
terminal tail and its witness, then the tail's arity bound.  Its `decodeFull` **is**
the composition by definition, which is what lets each instantiation prove
*equality* with the committed `decodeFullB32`/`decodeFullB64` by `rfl` rather than by
restating it.

**The fields are flattened on purpose.**  A first attempt held the block layer as a
nested `blocks : Run α` field; the projections then do not reduce, and both
`decodeFull r.blocks` and `decodeFull r.tail` fail to close.  Holding `elem` and `step`
directly is what makes the `rfl` go through — do not "tidy" this into a nested field. -/
structure RunThenTail (α : Type) where
  /-- The full-block (full-width) element description. -/
  elem : Codec α
  /-- The productivity witness for the block layer. -/
  step : ConsumesByte elem
  /-- The terminal tail: the bounded remainder element. -/
  tail : Codec α
  /-- The productivity witness for the tail. -/
  htail : ConsumesByte tail
  /-- The tail holds at most this many elements. -/
  arity : Nat

namespace RunThenTail

/-- The whole-input decoder: the full-block run followed by the terminal tail,
flattened, with the tail bounded by `arity`.  For `α := List UInt8` this is
`Option (List UInt8)` — the codomain `Run.decodeFull` cannot give. -/
def decodeFull (r : RunThenTail (List UInt8)) {n : Nat} (s : Bytes n) : Option (List UInt8) :=
  List.head? ((decodeRepeat r.elem r.step n s).filterMap fun p =>
    match Codec.decodeFull r.tail r.htail p.2.remaining p.2.bytes with
    | some ts => if ts.length ≤ r.arity then some (p.1.flatten ++ ts.flatten) else none
    | none => none)

/-- The encoder: the full-block repetition encoder.  (The tail is the encoder's
business at the base level — `encodeB32`/`encodeB64` — so this is the block layer,
exactly as `Run.encode` is.) -/
def encode (r : RunThenTail α) (xs : List α) : Option (Sigma fun n => Bytes n) :=
  encodeRepeat r.elem xs

end RunThenTail

/-! ## The prefix-transport lemma (full-block run + terminal tail)

The whole-input roundtrip of the padded bases (32/64) composes the *full-block
run* (an unbounded `decodeRepeat` over the non-padded block element) with the
*terminal tail* (a bounded `decodeFull` over the padded tail element).  The one
new transport fact that composition needs: a full-consumption decode of a prefix
`sb : Bytes m₁` (`(xs, Suffix.empty m₁) ∈ decodeRepeat p h m₁ sb`) lifts to a
prefix-match over the larger `concat sb st` — the same `xs` decode now leaves the
suffix `st` (`Suffix.drop m₁ (concat sb st)`).  `[propext, Quot.sound]`-only. -/

/-- Dropping the first `m₁` bytes of a `concat` recovers the second component. -/
theorem bdrop_concat {m₁ m₂ : Nat} (sb : Bytes m₁) (st : Bytes m₂) :
    bdrop m₁ (concat sb st) = cast (congrArg Bytes (Nat.add_sub_cancel_left m₁ m₂).symm) st := by
  apply Bytes.ext
  intro i
  rw [cast_bytes_val' (e := (Nat.add_sub_cancel_left m₁ m₂).symm)]
  dsimp [bdrop, concat]
  have hnot : ¬ i.val + m₁ < m₁ := by omega
  simp [hnot]

/-- `concat sb st` re-assembles from its own `Suffix.drop m₁` and the original prefix. -/
theorem concat_eq_drop_prepend {m₁ m₂ : Nat} (sb : Bytes m₁) (st : Bytes m₂) :
    concat sb st =
      (Suffix.drop m₁ (concat sb st)).prepend
        (cast (congrArg Bytes (show m₁ = (m₁ + m₂) - (Suffix.drop m₁ (concat sb st)).remaining by
          dsimp [Suffix.drop]
          exact (Nat.sub_sub_self (Nat.le.intro rfl : m₁ ≤ m₁ + m₂)).symm)) sb) := by
  apply Bytes.ext
  intro i
  rw [prepend_apply]
  dsimp [Suffix.drop]
  rw [bdrop_concat sb st]
  dsimp [concat]
  rw [cast_fin_symm]
  · by_cases hi : i.val < m₁ <;> simp [hi]
  · omega

/-- The prefix-transport lemma: a full-consumption `decodeRepeat` of a prefix lifts
to a prefix-match over the concatenation (the freshly consumed suffix is `st`). -/
theorem decodeRepeat_prefix_concat {α : Type} (p : Codec α) (h : ConsumesByte p) :
    ∀ (xs : List α) {m₁ m₂ : Nat} (sb : Bytes m₁) (st : Bytes m₂),
      (xs, Suffix.empty m₁) ∈ decodeRepeat p h m₁ sb →
      (xs, Suffix.drop m₁ (concat sb st)) ∈ decodeRepeat p h (m₁ + m₂) (concat sb st) := by
  intro xs m₁ m₂ sb st hmem
  rcases (decodeRepeat_spec p h xs m₁ sb (Suffix.empty m₁)).1 hmem with ⟨s₀, hsb, hrel⟩
  let srel : Bytes ((m₁ + m₂) - (Suffix.drop m₁ (concat sb st)).remaining) :=
    cast (congrArg Bytes (show m₁ = (m₁ + m₂) - (Suffix.drop m₁ (concat sb st)).remaining by
      dsimp [Suffix.drop]
      exact (Nat.sub_sub_self (Nat.le.intro rfl : m₁ ≤ m₁ + m₂)).symm)) sb
  refine (decodeRepeat_spec p h xs (m₁ + m₂) (concat sb st) (Suffix.drop m₁ (concat sb st))).2 ?_
  refine ⟨srel, ?_, ?_⟩
  · simpa [srel] using (concat_eq_drop_prepend sb st)
  · have hidx : (m₁ + m₂) - (Suffix.drop m₁ (concat sb st)).remaining = m₁ := by
      dsimp [Suffix.drop]
      exact Nat.sub_sub_self (Nat.le.intro rfl : m₁ ≤ m₁ + m₂)
    have hsb' : sb = s₀ := by
      rw [hsb]
      apply Bytes.ext
      intro i
      simp [Suffix.prepend, Suffix.empty, splice, concat]
    have hsrel : srel = cast (congrArg Bytes hidx.symm) s₀ := by
      dsimp [srel]
      rw [hsb']
    rw [hsrel]
    exact (relRepeat_cast (Rel p) xs hidx.symm s₀).2 hrel

/-! ## `head?`-of-`filterMap` singleton

For the padded-base whole-input roundtrip, the decoder is `head?` of the
`filterMap` over the all-prefix `decodeRepeat`.  When a value `b` is in the
filtered list and every filtered element equals `b`, the head is `some b`. -/

/-- If `b` is a member of `L` and every element of `L` equals `b`, then
`L.head? = some b`. -/
theorem head?_eq_some_of_mem_eq {α : Type} (b : α) (L : List α)
    (hmem : b ∈ L) (hall : ∀ x ∈ L, x = b) : L.head? = some b := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
      simp [List.head?_cons]
      rw [hall hd (by simp)]

/-- A concrete `Nat` below `4` is `0`, `1`, `2`, or `3` — the clean (`omega`-free,
`[propext, Quot.sound]`-only) case analysis for a `Fin 4` index.  We spell this out
rather than let `omega` discharge it, because `omega`'s disjunction search turns
`Nat.lt_or_gt_of_ne` (trichotomy), which is `Classical.choice`-dependent. -/
theorem nat_lt_four (k : Nat) (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  cases k with
  | zero => simp
  | succ k1 =>
      cases k1 with
      | zero => simp
      | succ k2 =>
          cases k2 with
          | zero => simp
          | succ k3 =>
              cases k3 with
              | zero => simp
              | succ k4 => exfalso; omega

/-- The empty-blocks result of `decodeRepeat` is exactly the identity suffix:
`([], t) ∈ decodeRepeat p h n s` forces `t = Suffix.id n s` (every other result
carries a non-empty block list, so it cannot match `[]`).  This is the clean
"nothing consumed" bridge a rejection proof uses to relate the remaining bytes
to the whole input. -/
theorem decodeRepeat_nil_mem_eq_id {α : Type} (p : Codec α) (h : ConsumesByte p)
    {n : Nat} (s : Bytes n) (t : Suffix n) :
    ([], t) ∈ decodeRepeat p h n s → t = Suffix.id n s := by
  intro hmem
  rw [decodeRepeat_eq] at hmem
  rw [List.mem_cons] at hmem
  rcases hmem with hmem | hmem
  · -- ([], t) = ([], Suffix.id n s): project to the suffix
    have hpair := congrArg (fun pr : List α × Suffix n => pr.2) hmem
    simpa using hpair
  · exfalso
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨a, _, ha⟩
    rcases a with ⟨⟨x, _⟩, _⟩
    rw [List.mem_map] at ha
    rcases ha with ⟨b, _, hb⟩
    rcases b with ⟨xs, _⟩
    simp at hb

/-! ## Block-run facts shared by the padded bases (task 6.8)

The padded bases (base32/base64) each run a block element through `relRepeat`,
and both need the same two facts: every value in a block run has a fixed byte
length, and the split-back that recovers `(blocks, tail)`.  The *length* fact is
fully generic — it needs only `Rel elem x s → x.length = len` — so it lives here
and each base instantiates it.  The *split-back* is **not** hoistable: it is a
statement about the base's own `b64Split`/`b32Split` `defining equations`
(different block sizes 3 vs 5, tail bounds 2 vs 4, and different per-base
`def`s), so it stays per-base with the mirror documented there.
-/

/-- **Every block of a block run has length `len`.**  If a single step's value
is always `len` bytes, then every block of a `relRepeat` run is `len` bytes.
This is the generic form of the per-base `relB64Block_len3` /
`relB32Block_len5`; those are one-line instantiations. -/
theorem relRepeat_block_len {R : List UInt8 → {m : Nat} → Bytes m → Prop}
    {len : Nat} (hstep : ∀ x {m : Nat} (s : Bytes m), R x s → x.length = len) :
    ∀ (xs : List (List UInt8)) {m : Nat} (s : Bytes m),
      relRepeat R xs m s → ∀ b ∈ xs, b.length = len := by
  intro xs
  induction xs with
  | nil =>
      intro m s _ b hb
      simp at hb
  | cons x rest ih =>
      intro m s hrel b hb
      rw [relRepeat_cons] at hrel
      rcases hrel with ⟨m₁, _hm₁, s₁, s₂, _hs, hx, hxs⟩
      rw [List.mem_cons] at hb
      rcases hb with hbeq | hbmem
      · subst b
        exact hstep x s₁ hx
      · exact ih (m := m - m₁) (s := s₂) hxs b hbmem

/-! ## Totality of the element encoders (task 6.2)

The fixed-width bases' `encode{X}` is `encodeRepeat {x}Elem`, and `encodeRepeat`
returns `none` only when the element encoder does. The element is
`iso {x}BlockIso (count k (satisfy {x}Digit))`, and every base's
`{x}BlockUnapply` is *total* on its `UInt8` domain (`some` of exactly the `k`
digits of the byte). So the element encoder's only failure mode is a digit
failing the `satisfy` test — which cannot happen, since the produced digits are
valid by construction. The three lemmas below are that argument, generic over
the digit predicate and the block width; each base supplies only its
`{x}BlockUnapply_digits` (total + length + validity) and instantiates.

This is what makes `encode{X}_ne_none` — and hence the spec's plain
`Option`-equality injectivity law — provable without `Classical.choice`: the
`count` width is derived from the list's own `length` (never an abstract index
`k` threaded through `cases`), which is the shape that keeps dependent
elimination out of the proof term. -/

/-- `encode (satisfy p) d` succeeds whenever `d` is a `p`-byte. -/
theorem encode_satisfy_ne_none (p : UInt8 → Bool) (d : UInt8) (hd : p d = true) :
    Codec.encode (Codec.satisfy p) d ≠ none := by
  simp [Codec.encode, hd]

/-- `encode (seq d₁ d₂)` succeeds as soon as both components do. -/
theorem encode_seq_ne_none {α β : Type} (d₁ : Codec α) (d₂ : Codec β) (x₁ : α) (x₂ : β)
    (h₁ : Codec.encode d₁ x₁ ≠ none) (h₂ : Codec.encode d₂ x₂ ≠ none) :
    Codec.encode (Codec.seq d₁ d₂) (x₁, x₂) ≠ none := by
  simp only [Codec.encode]
  cases he₁ : Codec.encode d₁ x₁ with
  | none => exact absurd he₁ h₁
  | some e₁ =>
      cases he₂ : Codec.encode d₂ x₂ with
      | none => exact absurd he₂ h₂
      | some e₂ => simp

/-- **`count` of `satisfy` is a total encoder on its own digit lists.**  A list all
of whose bytes satisfy `p` encodes through `count ds.length (satisfy p)`.

The `count` width is `ds.length` — *derived* from the list rather than passed as a
separate index. That is deliberate: an abstract `k` with a hypothesis
`ds.length = k` forces a dependent `cases` on `ds`, whose `Eq.ndrec` path pulls in
`Classical.choice` and breaks the `[propext, Quot.sound]`-only gate. -/
theorem count_satisfy_encode_ne_none (p : UInt8 → Bool) :
    ∀ (ds : List UInt8), (∀ d ∈ ds, p d = true) →
      Codec.encode (count ds.length (Codec.satisfy p)) ds ≠ none
  | [], _ => by
      show Codec.encode (Codec.iso Iso.nil (Codec.pure ())) [] ≠ none
      simp [Codec.encode, Iso.nil]
  | d :: rest, hpd => by
      have hd : p d = true := hpd d (by simp)
      have hrest : ∀ e ∈ rest, p e = true := fun e he => hpd e (by simp [he])
      show Codec.encode (count (rest.length + 1) (Codec.satisfy p)) (d :: rest) ≠ none
      unfold count
      simp only [Codec.encode, Iso.cons]
      exact encode_seq_ne_none _ _ d rest
        (encode_satisfy_ne_none p d hd)
        (count_satisfy_encode_ne_none p rest hrest)

/-! ## The case pre-pass (`basen-uppercase-prepass`)

**One operation, two bases.** Base 16 and base 32 both want a decoder that accepts
lowercase input, and in both the lowercase letters carry **no** information: `a`–`f`
are lax spellings of `A`–`F`, and `b32ToVal` has no branch at all for `97`–`122`. So
the operation is "uppercase the bytes, then run the existing strict decoder" — a total
idempotent pre-pass, which is exactly what `Codec/Normal.lean`'s `Normalizer` models.

Base 64 is **excluded**, and that is measured rather than judged: its alphabet uses all
64 symbols including 26 lowercase letters, so case is *data*. `TWFu` decodes to
`[77, 97, 110]` ("Man") while `twfu` decodes to `[183, 7, 238]` — a different, equally
valid value. Uppercasing a base64 payload is silent corruption, not normalisation.

The pre-pass lives here, in `basen`, rather than in `codec`: it is a **concrete alphabet
operation**, and `codec` ships no concrete format by design (`[S3]`). What `codec`
supplies is the *mechanism* — `Normalizer`/`decodeNormal` — which these instances use
rather than re-derive. -/

/-- `upperByte c` — the byte for `a`–`z` moved to `A`–`Z`; every other byte fixed. -/
def upperByte (c : UInt8) : UInt8 :=
  if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then UInt8.ofNat (c.toNat - 32) else c

/-- The pre-pass lifted pointwise over a byte string. -/
def upperBytes {n : Nat} (s : Codec.Bytes n) : Codec.Bytes n := fun i => upperByte (s i)

/-- On a byte that is **not** a lowercase letter, `upperByte` is the identity. Stated
as its own equation so callers never unfold `upperByte` at a `Bool`-valued `if`. -/
theorem upperByte_eq_self_of_not_lower (c : UInt8)
    (h : ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 122)) : upperByte c = c := by
  unfold upperByte
  rw [ite_eq_right h]

theorem upperByte_toNat (c : UInt8) :
    (upperByte c).toNat =
      (if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 32 else c.toNat) := by
  unfold upperByte
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · have hlt : c.toNat - 32 < 256 := by omega
    rw [ite_eq_left h, ite_eq_left h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right h]
    rw [ite_eq_right h]

/-- A lowercase byte is moved into the uppercase range. -/
theorem upperByte_lower (c : UInt8) (h : 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    (upperByte c).toNat = c.toNat - 32 := by
  rw [upperByte_toNat, ite_eq_left h]

/-- **The pre-pass is idempotent.** Uppercasing an already-uppercased byte is the
identity, so `upperBytes` is a normaliser in `codec`'s sense and may be used with
`decodeNormal`. -/
theorem upperByte_idem (c : UInt8) : upperByte (upperByte c) = upperByte c := by
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · have hv := upperByte_lower c h
    exact upperByte_eq_self_of_not_lower (upperByte c) (by rw [hv]; omega)
  · exact congrArg upperByte (upperByte_eq_self_of_not_lower c h)

/-- `upperBytes` is idempotent, pointwise. -/
theorem upperBytes_idem {n : Nat} (s : Codec.Bytes n) :
    upperBytes (upperBytes s) = upperBytes s := by
  funext i
  exact upperByte_idem (s i)

/-- The `Normalizer` instance the decoders use: the pre-pass, with its idempotence. -/
theorem upperNormalizer {n : Nat} : Codec.Normalizer (Codec.Bytes n) upperBytes where
  idem := upperBytes_idem

end BaseN.Common
