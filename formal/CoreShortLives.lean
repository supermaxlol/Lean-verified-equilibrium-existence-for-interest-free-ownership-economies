/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRangeInfinite

/-!
# Lives that end with no heir, and a failed repair

In the core a claim has a holder for ever: a household, or a line in which each
holder cares for the next one as for itself. Here people are born at each date, live
`L` dates and leave nothing to anybody. The rule after a failed repair is the
core's: nobody may take up new claims, so nobody carries out more than what wear
leaves of the claims they brought in.

## Results

- `nobody_holds` (**PROVED**): after `L - 1` closures in a row nobody carries out any
  claim. Whoever still held one was born before the first of them, and has died.
- `short_lives_NEGATIVE` (**PROVED**): so capital is zero at the node after the
  closures in every such economy, whatever people want and earn. Nothing here says
  it stays zero at later nodes. With lives of two dates one closure is
  enough. The core's equilibrium with no last date, whose capital stays above a
  floor, does not carry over to lives without heirs.
- `three_dates_witness` (**PROVED**): the count is exact. With lives of three dates and
  one closure, claims can be carried through.

## What it says about the plan

The old want to sell and the young want to buy, but after a failed repair the rule
has no trade in old claims. So lives without heirs need either a named heir, or
claims that change hands at a price while financing is closed.

## Limits

- Nothing is said about lives longer than the closures. That an equilibrium exists
  there is open. The missing step is a floor on the claims of those who live on.
- People are counted by date of birth. Prices and best plans are not needed for the
  result and are not here.

## Label

**PROVED** as a NEGATIVE for lives without heirs.
-/

namespace CoreShortLives

open Finset
open CompleteLoopTree CompleteLoopTreeInf
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)

variable {S H : Type*}

/-- Claims that a person brings into a node: the start's, or what was carried out of
the node before. -/
def brought (x0 : H → ℝ) (b : H → IHist S → ℝ) (h : H) (n : IHist S) : ℝ :=
  match ipar n with
  | none => x0 h
  | some m => b h m

/-- **Plans of people who live `L` dates and leave nothing.** `born h` is the date of
birth. Nobody holds a claim before birth, and nobody carries one past their last
date. After a failed repair nobody carries out more than wear leaves of what they
brought in. -/
structure Lives (L : ℕ) (δ : ℝ) (kap : IHist S → ℝ) (born : H → ℕ) (x0 : H → ℝ)
    (b : H → IHist S → ℝ) : Prop where
  nonneg : ∀ h n, 0 ≤ b h n
  unborn : ∀ h n, n.1 < born h → b h n = 0
  /-- the last date is `born h + L - 1` -/
  ends : ∀ h n, born h + L ≤ n.1 + 1 → b h n = 0
  closed : ∀ h n, kap n = 0 → b h n ≤ (1 - δ) * brought x0 b h n

/-- Financing is closed at `n` and at the `r - 1` nodes before it. -/
def ClosedRow (kap : IHist S → ℝ) : ℕ → IHist S → Prop
  | 0, _ => True
  | r + 1, n => kap n = 0 ∧ ∃ m, ipar n = some m ∧ ClosedRow kap r m

variable {L : ℕ} {δ : ℝ} {kap : IHist S → ℝ} {born : H → ℕ} {x0 : H → ℝ} {b : H → IHist S → ℝ}

/-- Whoever carries a claim out of a row of closures carried one before it. -/
theorem held_before (h : Lives L δ kap born x0 b) (r : ℕ) : ∀ n, ClosedRow kap r n → ∀ i,
    0 < b i n → ∃ m, m.1 + r = n.1 ∧ 0 < b i m := by
  induction r with
  | zero => exact fun n _ i hi => ⟨n, rfl, hi⟩
  | succ r ih =>
    rintro n ⟨h0, m, hm, hr⟩ i hi
    have h1 := h.closed i n h0
    have h2 : brought x0 b i n = b i m := by unfold brought; rw [hm]
    rw [h2] at h1
    have h3 : 0 < b i m := by
      rcases (h.nonneg i m).eq_or_lt with e | e
      · rw [← e, mul_zero] at h1; linarith
      · exact e
    obtain ⟨m', e1, e2⟩ := ih m hr i h3
    have h4 : n.1 = m.1 + 1 := (itree S).rank_par n m hm
    exact ⟨m', by omega, e2⟩

/-- **After `L - 1` closures in a row nobody holds a claim (PROVED).** -/
theorem nobody_holds (h : Lives (L + 1) δ kap born x0 b) {n : IHist S} (hr : ClosedRow kap L n)
    (i : H) : b i n = 0 := by
  by_contra hne
  have hi := lt_of_le_of_ne (h.nonneg i n) (Ne.symm hne)
  obtain ⟨m, e1, e2⟩ := held_before h L n hr i hi
  have h1 : born i ≤ m.1 := by
    by_contra hlt
    exact e2.ne' (h.unborn i m (by omega))
  exact hne (h.ends i n (by omega))

/-- **NEGATIVE: lives that end with no heir (PROVED).** People live `L + 1` dates. Take
any node at which financing has been closed `L` times in a row. The claims of any
people add up to nothing there, so no capital is carried on. With lives of two
dates one closure does it, and capital above any floor `m0 > 0` is refuted. -/
theorem short_lives_NEGATIVE (h : Lives (L + 1) δ kap born x0 b) {n : IHist S}
    (hr : ClosedRow kap L n) {m0 K : ℝ} (hm : 0 < m0) (F : Finset H) (hK : K = ∑ i ∈ F, b i n) :
    ¬ m0 ≤ K := by
  rw [hK, sum_eq_zero fun i _ => nobody_holds h hr i]
  exact not_le.2 hm

/-- With lives of two dates a single closure after the start is enough. -/
theorem two_dates_NEGATIVE (h : Lives 2 δ kap born x0 b) (n : IHist S) (s : S)
    (hc : kap (ich n s) = 0) (i : H) : b i (ich n s) = 0 :=
  nobody_holds (L := 1) h ⟨hc, n, ipar_ich n s, trivial⟩ i

/-- **Witness: the count is exact (PROVED).** Lives of three dates, wear of 8% and one
closure, at the second date. The person born at the first date carries a claim out
of the first date, and what wear leaves of it out of the closed one. -/
theorem three_dates_witness : ∃ (kap : IHist Unit → ℝ) (b : ℕ → IHist Unit → ℝ),
    Lives 3 (2 / 25) kap id (fun _ => 0) b ∧ ∃ n, kap n = 0 ∧ 0 < b 0 n := by
  refine ⟨fun n => if n.1 = 1 then 0 else 1,
    fun i n => if i = 0 then (if n.1 = 0 then 1 else if n.1 = 1 then 23 / 25 else 0) else 0,
    ⟨fun i n => ?_, fun i n hi => ?_, fun i n hi => ?_, fun i n hc => ?_⟩, ich ⟨0, Fin.elim0⟩ (), ?_, ?_⟩
  · split_ifs <;> norm_num
  · have : i ≠ 0 := by simp only [id] at hi; omega
    simp [this]
  · by_cases h0 : i = 0
    · subst h0
      simp only [id] at hi
      simp [show n.1 ≠ 0 by omega, show n.1 ≠ 1 by omega]
    · simp [h0]
  · have h1 : n.1 = 1 := by
      by_contra hne; simp [hne] at hc
    unfold brought
    rcases hp : ipar n with _ | m
    · have := (itree Unit).rank_root n hp
      exact absurd (this.symm.trans h1) (by norm_num)
    · have h2 : n.1 = m.1 + 1 := (itree Unit).rank_par n m hp
      have h3 : m.1 = 0 := by omega
      by_cases h0 : i = 0
      · simp [h0, h1, h3]; norm_num
      · simp [h0]
  · simp [ich]
  · simp [ich]

end CoreShortLives

#print axioms CoreShortLives.held_before
#print axioms CoreShortLives.nobody_holds
#print axioms CoreShortLives.short_lives_NEGATIVE
#print axioms CoreShortLives.two_dates_NEGATIVE
#print axioms CoreShortLives.three_dates_witness
