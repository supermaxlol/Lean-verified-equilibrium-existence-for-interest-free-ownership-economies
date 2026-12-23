/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRange

/-!
# Households on the event tree at given returns and incomes

`CompleteLoopTree` solves the household's problem in an economy whose
returns and incomes are fixed functions of the capital at a node. When
capacity and two ballots move them too, that is not enough. This file
states the household's side at given numbers: a return `r n` and an income
`y j n` at each node (`atNum`). Every use, the core's production, chosen
hours or the votes, only has to supply the numbers.

- `clm_best`, `clm_unique`, `clm_floor` (**PROVED**): at any numbers in the
  range `Num` a household has a best plan of claims, it is the only one, and
  it never consumes below the floor.
- `clm_cont` (**PROVED**): the best claims move continuously with the
  returns and the incomes together. This is Berge's theorem in the form of
  `CompleteLoopTree.argmax_value_continuousAt`.
- `first_order` (**PROVED**): at a best plan, moving toward any plan that
  keeps the limits does not raise expected utility, to first order. It
  covers households at zero claims and closed nodes, and needs no Euler
  equation.
- `gain_le` (**PROVED**): when incomes change, what a household can gain by
  any new plan is at most the change in incomes, valued at its own marginal
  utility and chances. This is what replaces lifetime wealth when a
  household may be at its borrowing limit.

## NEGATIVE

- `wealth_ranking_NEGATIVE`: drop the household's own marginal utility and
  value the change at the return on claims. A household at zero claims gives
  up half of its consumption now for one unit at the next date. Its wealth
  rises by a half, and no plan it can follow is as good as before.

## Limits

The tree is finite. Curvature is one number per household and is not one.
Production and prices are not in this file: the numbers are given.
-/

namespace CompleteLoopVoteTreeHouse

open Finset Filter Topology
open CompleteLoopTree CrraGeneralSigma

variable {Nd I : Type*}

/-- **The economy at given returns and incomes.** -/
def atNum (E : TreeEcon Nd I) (r : Nd → ℝ) (y : I → Nd → ℝ) : TreeEcon Nd I :=
  { E with R := fun n _ => r n, y := fun j n _ => y j n }

/-- Consumption under a plan in claims, at given numbers. -/
def cN (E : TreeEcon Nd I) (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  r n * ain E j a n + y j n - a n

theorem cN_eq (E : TreeEcon Nd I) (r : Nd → ℝ) (y : I → Nd → ℝ) (S : Nd → ℝ) (j : I) (a : Nd → ℝ)
    (n : Nd) : cnsA (atNum E r y) S j a n = cN E r y j a n := rfl

/-- **The limits on a plan, apart from income**: claims are never negative,
and at a closed node at most the undepreciated claims are carried out. -/
def Limits (E : TreeEcon Nd I) (j : I) (a : Nd → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ (E.κ n = 0 → a n ≤ (1 - E.dep) * ain E j a n)

/-- With financing open or closed at each node, a plan with positive
consumption is feasible exactly when it keeps the limits. -/
theorem feasible_iff {E : TreeEcon Nd I} (hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1) {r : Nd → ℝ}
    {y : I → Nd → ℝ} {S : Nd → ℝ} {j : I} {a : Nd → ℝ} (hc : ∀ n, 0 < cN E r y j a n) :
    Feasible (atNum E r y) S j a ↔ Limits E j a := by
  have hV : ∀ n, a n ≤ r n * ain E j a n + y j n := fun n => by
    have := hc n; unfold cN at this; linarith
  refine forall_congr' fun n => and_congr_right fun _ => ?_
  show a n ≤ min (E.κ n * (r n * ain E j a n + y j n) + (1 - E.κ n) * (1 - E.dep) * ain E j a n)
    (r n * ain E j a n + y j n) ↔ _
  rcases hκ n with h | h
  · rw [h, zero_mul, zero_add, sub_zero, one_mul, le_min_iff]
    exact ⟨fun h1 _ => h1.1, fun h1 => ⟨h1 rfl, hV n⟩⟩
  · rw [h, one_mul, sub_self, zero_mul, zero_mul, add_zero, min_self]
    exact ⟨fun _ h1 => absurd h1 one_ne_zero, fun _ => hV n⟩

/-! ## First order -/

section First

variable {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ}

theorem ain_mix (ε : ℝ) (n : Nd) : ain E j (fun m => a m + ε * (b m - a m)) n
    = ain E j a n + ε * (ain E j b n - ain E j a n) := by
  unfold ain; rcases E.tr.par n with _ | m <;> simp

/-- The change in consumption along the way from plan `a` to plan `b`. -/
def dir (E : TreeEcon Nd I) (r : Nd → ℝ) (j : I) (a b : Nd → ℝ) (n : Nd) : ℝ :=
  r n * (ain E j b n - ain E j a n) - (b n - a n)

theorem cN_mix (ε : ℝ) (n : Nd) : cN E r y j (fun m => a m + ε * (b m - a m)) n
    = cN E r y j a n + ε * dir E r j a b n := by
  unfold cN dir; rw [ain_mix]; ring

theorem limits_mix (ha : Limits E j a) (hb : Limits E j b) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Limits E j (fun m => a m + ε * (b m - a m)) := fun n => by
  have h2 : 0 ≤ 1 - ε := by linarith
  refine ⟨?_, fun hκ => ?_⟩
  · show 0 ≤ a n + ε * (b n - a n)
    have := mul_nonneg h2 (ha n).1
    have := mul_nonneg h0 (hb n).1
    linarith
  · rw [ain_mix]
    show a n + ε * (b n - a n) ≤ _
    have := mul_le_mul_of_nonneg_left ((ha n).2 hκ) h2
    have := mul_le_mul_of_nonneg_left ((hb n).2 hκ) h0
    linarith

variable [Fintype Nd]

/-- Expected utility at given numbers, for true CRRA utility. -/
noncomputable def uN (E : TreeEcon Nd I) (σ : ℝ) (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I)
    (a : Nd → ℝ) : ℝ := ∑ n, E.π j n * crraUtility σ (cN E r y j a n)

/-- Plan `a` is best for true CRRA utility among the plans that keep the
limits and consume a positive amount everywhere. -/
def BestN (E : TreeEcon Nd I) (σ : ℝ) (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I) (a : Nd → ℝ) : Prop :=
  Limits E j a ∧ (∀ n, 0 < cN E r y j a n) ∧
    ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → uN E σ r y j b ≤ uN E σ r y j a

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < E.π j n)
include hσ hσ1 hπ

/-- **The first-order inequality at a best plan (PROVED).** -/
theorem first_order (h : BestN E σ r y j a) (hb : Limits E j b) :
    ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n) ≤ 0 := by
  obtain ⟨ha, hc, hbest⟩ := h
  have hcont : ∀ n, Tendsto (fun ε : ℝ => cN E r y j a n + ε * dir E r j a b n) (𝓝[>] 0)
      (𝓝 (cN E r y j a n)) := fun n => by
    have h1 : Continuous fun ε : ℝ => cN E r y j a n + ε * dir E r j a b n := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun ε : ℝ => ∑ n, E.π j n
      * ((cN E r y j a n + ε * dir E r j a b n) ^ (-σ) * dir E r j a b n)) (𝓝[>] 0)
      (𝓝 (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n))) :=
    tendsto_finsetSum _ fun n _ =>
      (((hcont n).rpow_const (Or.inl (hc n).ne')).mul_const _).const_mul _
  refine le_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Iic_mem_nhds one_pos) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1),
    eventually_all.mpr fun n => (hcont n).eventually_const_lt (hc n)] with ε h0 h1 h2
  have h0 : 0 < ε := h0
  have h3 := hbest _ (limits_mix ha hb h0.le h1) (fun n => by rw [cN_mix]; exact h2 n)
  have h4 : ∀ n, E.π j n * crraUtility σ (cN E r y j a n)
      + ε * (E.π j n * ((cN E r y j a n + ε * dir E r j a b n) ^ (-σ) * dir E r j a b n))
      ≤ E.π j n * crraUtility σ (cN E r y j (fun m => a m + ε * (b m - a m)) n) := fun n => by
    rw [cN_mix]
    have h5 := (crra_supergradient_general hσ hσ1 (h2 n)).2 _ (hc n)
    have h6 := mul_le_mul_of_nonneg_left h5 (hπ n).le
    linarith
  have h7 := sum_le_sum fun n (_ : n ∈ univ) => h4 n
  rw [sum_add_distrib, ← mul_sum] at h7
  have h8 := h7.trans h3
  unfold uN at h8
  by_contra hne
  push Not at hne
  linarith [mul_pos h0 hne]

/-- **What a change in incomes is worth at most (PROVED).** Whatever new
plan the household follows, it gains at most the change in its incomes,
valued at its own marginal utility. -/
theorem gain_le (h : BestN E σ r y j a) {y' : I → Nd → ℝ} (hb : Limits E j b)
    (hbc : ∀ n, 0 < cN E r y' j b n) :
    uN E σ r y' j b - uN E σ r y j a
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * (y' j n - y j n)) := by
  have h1 := first_order hσ hσ1 hπ h hb
  have h2 : ∀ n, E.π j n * crraUtility σ (cN E r y' j b n)
      ≤ E.π j n * crraUtility σ (cN E r y j a n)
        + (E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n)
          + E.π j n * (cN E r y j a n ^ (-σ) * (y' j n - y j n))) := fun n => by
    have h3 := (crra_supergradient_general hσ hσ1 (h.2.1 n)).2 _ (hbc n)
    have h4 := mul_le_mul_of_nonneg_left h3 (hπ n).le
    have e : cN E r y' j b n - cN E r y j a n = dir E r j a b n + (y' j n - y j n) := by
      unfold cN dir; ring
    rw [e] at h4
    linarith
  have h5 := sum_le_sum fun n (_ : n ∈ univ) => h2 n
  rw [sum_add_distrib, sum_add_distrib] at h5
  unfold uN
  linarith

omit hσ hσ1 hπ in
/-- More income somewhere and less nowhere is worth something: the household
can keep its claims and consume more. -/
theorem more_income (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < E.π j n)
    (hc : ∀ n, 0 < cN E r y j a n) {y' : I → Nd → ℝ} (hle : ∀ n, y j n ≤ y' j n) {n0 : Nd}
    (hlt : y j n0 < y' j n0) :
    (∀ n, 0 < cN E r y' j a n) ∧ uN E σ r y j a < uN E σ r y' j a := by
  have h1 : ∀ n, cN E r y j a n ≤ cN E r y' j a n := fun n => by
    unfold cN; linarith [hle n]
  have h2 : cN E r y j a n0 < cN E r y' j a n0 := by unfold cN; linarith
  have hmono : ∀ {x z : ℝ}, 0 < x → x < z → crraUtility σ x < crraUtility σ z := fun hx hxz => by
    obtain ⟨h3, h4⟩ := crra_supergradient_general hσ hσ1 (hx.trans hxz)
    have h5 := h4 _ hx
    nlinarith
  refine ⟨fun n => (hc n).trans_le (h1 n), ?_⟩
  refine sum_lt_sum (fun n _ => mul_le_mul_of_nonneg_left ?_ (hπ n).le)
    ⟨n0, mem_univ _, mul_lt_mul_of_pos_left (hmono (hc n0) h2) (hπ n0)⟩
  rcases (h1 n).eq_or_lt with h | h
  · rw [h]
  · exact (hmono (hc n) h).le

omit hσ hσ1 hπ in
/-- **A best plan is never too poor at a node (PROVED).** With curvature above
one, take any plan that keeps the limits and consumes at least `low` at each
node. If the discounted chances weighted by `low ^ (1 - σ)` add up to at most
`B`, then the best plan consumes at least `(π n / B) ^ (1 / (σ - 1))` at `n`. -/
theorem best_low {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a b low : Nd → ℝ}
    {σ B : ℝ} (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (h : BestN E σ r y j a) (hb : Limits E j b)
    (hl : ∀ n, 0 < low n) (hlow : ∀ n, low n ≤ cN E r y j b n)
    (hB : ∑ k, E.π j k * low k ^ (1 - σ) ≤ B) (n : Nd) :
    (E.π j n / B) ^ (1 / (σ - 1)) ≤ cN E r y j a n := by
  have hs : 0 < σ - 1 := by linarith
  have hbest := h.2.2 b hb fun n => (hl n).trans_le (hlow n)
  -- utility, up to a constant, is minus a negative power
  have hu : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have h2 : ∑ k, E.π j k * cN E r y j a k ^ (1 - σ) ≤ ∑ k, E.π j k * cN E r y j b k ^ (1 - σ) := by
    unfold uN at hbest
    simp only [hu, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div] at hbest
    exact (div_le_div_iff_of_pos_right hs).mp (by linarith)
  have h3 : ∑ k, E.π j k * cN E r y j b k ^ (1 - σ) ≤ B := (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hl k) (hlow k) (by linarith))
      (hπ k).le).trans hB
  have hc := h.2.1 n
  have h4 : E.π j n * cN E r y j a n ^ (1 - σ) ≤ B :=
    (single_le_sum (f := fun k => E.π j k * cN E r y j a k ^ (1 - σ))
      (fun k _ => mul_nonneg (hπ k).le (Real.rpow_nonneg (h.2.1 k).le _)) (mem_univ n)).trans
      (h2.trans h3)
  have hB0 : 0 < B := (mul_pos (hπ n) (Real.rpow_pos_of_pos hc _)).trans_le h4
  have hq := div_pos (hπ n) hB0
  by_contra hlt
  push Not at hlt
  have h5 := Real.rpow_lt_rpow_of_neg hc hlt (by linarith : 1 - σ < 0)
  rw [← Real.rpow_mul hq.le, show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring,
    Real.rpow_neg_one, inv_div, div_lt_iff₀ (hπ n)] at h5
  linarith

end First

/-! ## The best plan and its continuity -/

section Best

variable [Fintype Nd] [Fintype I]

/-- **Conditions that do not mention returns or incomes**, but for the least
income `ybar`. -/
structure NHyp (E : TreeEcon Nd I) (δ Λ ybar : ℝ) : Prop where
  π_pos : ∀ j n, 0 < E.π j n
  u_cont : ∀ j, Continuous (E.u j)
  u_mono : ∀ j, Monotone (E.u j)
  u_sconc : ∀ j, StrictConcaveOn ℝ (Set.Ici δ) (E.u j)
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ ybar
  ybar_pos : 0 < ybar
  floor : δ = 0 ∨ ((∀ j c, E.u j c ≤ Λ) ∧
    ∀ j n, E.π j n * E.u j δ + ((∑ m, E.π j m) - E.π j n) * Λ < (∑ m, E.π j m) * E.u j ybar)
  K0_nonneg : 0 ≤ E.K0
  F0_nonneg : ∀ j, 0 ≤ E.F0 j
  F0_sum : ∑ j, E.F0 j = E.K0
  κ_nonneg : ∀ n, 0 ≤ E.κ n
  κ_le : ∀ n, E.κ n ≤ 1
  dep_nonneg : 0 ≤ E.dep
  dep_le : E.dep ≤ 1

/-- **The range of the numbers**: returns in `[0, Rb]`, each income at least
`ybar`, all incomes together at most `Yb`. -/
def Num (Nd I : Type*) [Fintype I] (ybar Rb Yb : ℝ) : Set ((Nd → ℝ) × (I → Nd → ℝ)) :=
  {p | (∀ n, 0 ≤ p.1 n ∧ p.1 n ≤ Rb) ∧ (∀ j n, ybar ≤ p.2 j n) ∧ ∀ n, ∑ j, p.2 j n ≤ Yb}

/-- A bound on capital anywhere on the tree. -/
noncomputable def topM (E : TreeEcon Nd I) (Rb Yb : ℝ) : ℝ :=
  E.K0 + ∑ n, Btop Rb Yb E.K0 (E.tr.rank n)

/-- The numbers meet the conditions of `CompleteLoopTree`. -/
theorem num_hyp {E : TreeEcon Nd I} {δ Λ ybar Rb Yb : ℝ} (H : NHyp E δ Λ ybar)
    {p : (Nd → ℝ) × (I → Nd → ℝ)} (hp : p ∈ Num Nd I ybar Rb Yb) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb) :
    THyp (atNum E p.1 p.2) (topM E Rb Yb) δ Λ ybar Rb Yb := by
  have hB := CompleteLoopTreeRange.Btop_nonneg hRb hYb H.K0_nonneg
  exact
    { π_pos := H.π_pos
      R_cont := fun _ => continuous_const
      y_cont := fun _ _ => continuous_const
      u_cont := H.u_cont
      u_mono := H.u_mono
      u_sconc := H.u_sconc
      δ_nonneg := H.δ_nonneg
      δ_le := H.δ_le
      ybar_pos := H.ybar_pos
      floor := H.floor
      K0_nonneg := H.K0_nonneg
      K0_le := le_add_of_nonneg_right (sum_nonneg fun n _ => hB _)
      R_nonneg := fun n _ _ _ => (hp.1 n).1
      R_le := fun n _ _ _ => (hp.1 n).2
      y_ge := fun j n _ _ _ => hp.2.1 j n
      y_le := fun n _ _ _ => hp.2.2 n
      F0_nonneg := H.F0_nonneg
      F0_sum := H.F0_sum
      κ_nonneg := H.κ_nonneg
      κ_le := H.κ_le
      dep_nonneg := H.dep_nonneg
      dep_le := H.dep_le
      top := fun n => by
        have h1 := single_le_sum (f := fun n => Btop Rb Yb E.K0 (E.tr.rank n))
          (fun i _ => hB (E.tr.rank i)) (mem_univ n)
        show Btop Rb Yb E.K0 (E.tr.rank n) ≤ E.K0 + _
        linarith [H.K0_nonneg] }

/-! ### Joint continuity -/

omit [Fintype Nd] [Fintype I] in
theorem aF_num_cont (E : TreeEcon Nd I) (j : I) : ∀ k n,
    Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
      aF (atNum E q.1.1 q.1.2) 0 j q.2 k n
  | 0, _ => continuous_const
  | k + 1, n => by
      have hx : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
          (match E.tr.par n with
            | none => E.F0 j
            | some m => aF (atNum E q.1.1 q.1.2) 0 j q.2 k m) := by
        rcases E.tr.par n with _ | m
        · exact continuous_const
        · exact aF_num_cont E j k m
      have hV : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
          q.1.1 n * (match E.tr.par n with
            | none => E.F0 j
            | some m => aF (atNum E q.1.1 q.1.2) 0 j q.2 k m) + q.1.2 j n :=
        ((by fun_prop : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) => q.1.1 n).mul
          hx).add (by fun_prop)
      have hκ : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
          min (E.κ n * (q.1.1 n * (match E.tr.par n with
              | none => E.F0 j
              | some m => aF (atNum E q.1.1 q.1.2) 0 j q.2 k m) + q.1.2 j n)
            + (1 - E.κ n) * (1 - E.dep) * (match E.tr.par n with
              | none => E.F0 j
              | some m => aF (atNum E q.1.1 q.1.2) 0 j q.2 k m))
          (q.1.1 n * (match E.tr.par n with
              | none => E.F0 j
              | some m => aF (atNum E q.1.1 q.1.2) 0 j q.2 k m) + q.1.2 j n) :=
        ((continuous_const.mul hV).add (continuous_const.mul hx)).min hV
      have hs : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) => q.2 n := by fun_prop
      exact (hs.mul hκ :)

omit [Fintype Nd] [Fintype I] in
theorem acl_num_cont (E : TreeEcon Nd I) (j : I) (n : Nd) :
    Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
      acl (atNum E q.1.1 q.1.2) 0 j q.2 n := aF_num_cont E j (E.tr.rank n + 1) n

omit [Fintype I] in
theorem val_num_cont (E : TreeEcon Nd I) (hu : ∀ j, Continuous (E.u j)) (j : I) :
    Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
      val (atNum E q.1.1 q.1.2) 0 j q.2 := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ((hu j).comp ?_)
  have hx : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) =>
      ain E j (acl (atNum E q.1.1 q.1.2) 0 j q.2) n := by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact continuous_const
    · exact acl_num_cont E j m
  exact (((by fun_prop : Continuous fun q : ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ) => q.1.1 n).mul
    hx).add (by fun_prop)).sub (acl_num_cont E j n)

/-! ### The best plan -/

omit [Fintype I] in
theorem exists_bst (E : TreeEcon Nd I) (hu : ∀ j, Continuous (E.u j))
    (p : (Nd → ℝ) × (I → Nd → ℝ)) (j : I) :
    ∃ s ∈ (Frac : Set (Nd → ℝ)), ∀ s' ∈ Frac,
      val (atNum E p.1 p.2) 0 j s' ≤ val (atNum E p.1 p.2) 0 j s := by
  have hc : Continuous fun s : Nd → ℝ => val (atNum E p.1 p.2) 0 j s :=
    (val_num_cont E hu j).comp (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨s, hs, hmax⟩ := (Frac_compact (Nd := Nd)).exists_isMaxOn ⟨0, zero_mem_Frac⟩ hc.continuousOn
  exact ⟨s, hs, fun s' hs' => hmax hs'⟩

/-- A best plan in saved fractions. -/
noncomputable def bst {E : TreeEcon Nd I} (hu : ∀ j, Continuous (E.u j))
    (p : (Nd → ℝ) × (I → Nd → ℝ)) (j : I) : Nd → ℝ := Classical.choose (exists_bst E hu p j)

/-- **The best claims** at given returns and incomes. -/
noncomputable def clm {E : TreeEcon Nd I} (hu : ∀ j, Continuous (E.u j))
    (p : (Nd → ℝ) × (I → Nd → ℝ)) (j : I) : Nd → ℝ :=
  acl (atNum E p.1 p.2) 0 j (bst hu p j)

section Props

variable {E : TreeEcon Nd I} {δ Λ ybar Rb Yb : ℝ} (H : NHyp E δ Λ ybar)
  {p : (Nd → ℝ) × (I → Nd → ℝ)} (hp : p ∈ Num Nd I ybar Rb Yb) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
include H hp hRb hYb

theorem zero_box : (0 : Nd → ℝ) ∈ CBox (topM E Rb Yb) :=
  Set.mem_univ_pi.mpr fun _ => ⟨le_rfl, M_nonneg (num_hyp H hp hRb hYb)⟩

theorem clm_feas (j : I) : Feasible (atNum E p.1 p.2) 0 j (clm H.u_cont p j) :=
  feasible_acl (num_hyp H hp hRb hYb) (zero_box H hp hRb hYb) j
    (Classical.choose_spec (exists_bst E H.u_cont p j)).1

theorem clm_nonneg (j : I) (n : Nd) : 0 ≤ clm H.u_cont p j n := (clm_feas H hp hRb hYb j n).1

omit hp hRb hYb in
/-- **Best among all feasible plans (PROVED).** -/
theorem clm_best (j : I) {a : Nd → ℝ} (ha : Feasible (atNum E p.1 p.2) 0 j a) :
    valA (atNum E p.1 p.2) 0 j a ≤ valA (atNum E p.1 p.2) 0 j (clm H.u_cont p j) := by
  rw [valA_sOf j ha]
  exact (Classical.choose_spec (exists_bst E H.u_cont p j)).2 _ (sOf_mem j ha)

/-- **Consumption never falls below the floor (PROVED).** -/
theorem clm_floor (j : I) (n : Nd) : δ ≤ cN E p.1 p.2 j (clm H.u_cont p j) n :=
  best_floor (num_hyp H hp hRb hYb) (zero_box H hp hRb hYb) j
    (Classical.choose_spec (exists_bst E H.u_cont p j)).1
    (Classical.choose_spec (exists_bst E H.u_cont p j)).2 n

/-- **The best claims are the only ones (PROVED).** -/
theorem clm_unique (j : I) {s : Nd → ℝ} (hs : s ∈ (Frac : Set (Nd → ℝ)))
    (hmax : ∀ s' ∈ (Frac : Set (Nd → ℝ)),
      val (atNum E p.1 p.2) 0 j s' ≤ val (atNum E p.1 p.2) 0 j s) :
    acl (atNum E p.1 p.2) 0 j s = clm H.u_cont p j :=
  best_unique (num_hyp H hp hRb hYb) (zero_box H hp hRb hYb) j hs
    (Classical.choose_spec (exists_bst E H.u_cont p j)).1 hmax
    (Classical.choose_spec (exists_bst E H.u_cont p j)).2

/-- All claims together stay below the bound on capital. -/
theorem clm_sum_le (n : Nd) : ∑ j, clm H.u_cont p j n ≤ topM E Rb Yb := by
  have h := num_hyp H hp hRb hYb
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (le_trans (tot_bound h (zero_box H hp hRb hYb) (clm_feas H hp hRb hYb) n) (h.top n))
  have := (clm_feas H hp hRb hYb j n).2
  unfold capA capOf at this
  exact le_trans this (min_le_right _ _)

end Props

/-- **The best claims move continuously with returns and incomes together
(PROVED).** -/
theorem clm_cont {E : TreeEcon Nd I} {δ Λ ybar Rb Yb : ℝ} (H : NHyp E δ Λ ybar) (hRb : 0 ≤ Rb)
    (hYb : 0 ≤ Yb) (j : I) (n : Nd) :
    ContinuousOn (fun p => clm H.u_cont p j n) (Num Nd I ybar Rb Yb) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun p0 => ?_
  have hq : Continuous fun q : Num Nd I ybar Rb Yb × (Nd → ℝ) =>
      ((q.1 : (Nd → ℝ) × (I → Nd → ℝ)), q.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact argmax_value_continuousAt (P := Num Nd I ybar Rb Yb) Frac Frac_compact
    (fun q => val (atNum E q.1.1.1 q.1.1.2) 0 j q.2) ((val_num_cont E H.u_cont j).comp hq)
    (fun q => acl (atNum E q.1.1.1 q.1.1.2) 0 j q.2 n) ((acl_num_cont E j n).comp hq)
    (fun p => bst H.u_cont p.1 j)
    (fun p => (Classical.choose_spec (exists_bst E H.u_cont p.1 j)).1)
    (fun p x hx => (Classical.choose_spec (exists_bst E H.u_cont p.1 j)).2 x hx)
    (fun p x hx hmx => congrFun (clm_unique H p.2 hRb hYb j hx hmx) n) p0

end Best

/-! ## The core's utility -/

section Crra

open CompleteLoopTreeRange (flat flat_eq crra_le_flat)

variable [Fintype Nd] [Fintype I]

/-- **The best plan is best for true CRRA utility (PROVED)**, among all plans
that keep the limits and consume a positive amount everywhere. The flattened
utility is a device of the proof. -/
theorem clm_bestN {E : TreeEcon Nd I} {δ Λ ybar Rb Yb : ℝ} (H : NHyp E δ Λ ybar) (hδ : 0 < δ)
    (hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1) {σ : I → ℝ} (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≠ 1)
    (hu : ∀ j, E.u j = flat (σ j) δ) {p : (Nd → ℝ) × (I → Nd → ℝ)}
    (hp : p ∈ Num Nd I ybar Rb Yb) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb) (j : I) :
    BestN E (σ j) p.1 p.2 j (clm H.u_cont p j) := by
  have hc : ∀ n, δ ≤ cN E p.1 p.2 j (clm H.u_cont p j) n := clm_floor H hp hRb hYb j
  have hc0 : ∀ n, 0 < cN E p.1 p.2 j (clm H.u_cont p j) n := fun n => hδ.trans_le (hc n)
  refine ⟨(feasible_iff hκ hc0).mp (clm_feas H hp hRb hYb j), hc0, fun b hb hbc => ?_⟩
  have h1 := clm_best H j ((feasible_iff (S := 0) hκ hbc).mpr hb)
  have h2 : uN E (σ j) p.1 p.2 j b ≤ valA (atNum E p.1 p.2) 0 j b :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (by
      show _ ≤ E.u j _
      rw [hu j]; exact crra_le_flat (hσ j) (hσ1 j) δ (hbc n)) (H.π_pos j n).le
  have h3 : valA (atNum E p.1 p.2) 0 j (clm H.u_cont p j)
      = uN E (σ j) p.1 p.2 j (clm H.u_cont p j) :=
    sum_congr rfl fun n _ => by
      show _ * E.u j _ = _
      rw [hu j]; exact congrArg _ (flat_eq (hc n))
  exact h2.trans (h1.trans h3.le)

end Crra

/-! ## NEGATIVE: wealth does not rank options at the limit -/

section Neg

/-- Two dates, one after the other. -/
def twoTree : CompleteLoopTree.Tree (Fin 2) where
  par := ![none, some 0]
  rank := ![0, 1]
  rank_par := by decide
  rank_root := by decide

/-- One household with patience `1/2` and no claims to start with. -/
noncomputable def lone : TreeEcon (Fin 2) Unit where
  tr := twoTree
  K0 := 0
  R := fun _ _ => 1
  y := fun _ _ _ => 0
  F0 := fun _ => 0
  π := fun _ => ![1, 1 / 2]
  u := fun _ => crraUtility 2
  κ := fun _ => 1
  dep := 0

theorem crra_two {c : ℝ} (hc : 0 < c) : crraUtility 2 c = 1 - 1 / c := by
  unfold crraUtility
  rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp
  ring

/-- Expected utility of a plan of the lone household at the return one. -/
theorem lone_u {y : Unit → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (hb : ∀ n, 0 < cN lone (fun _ => 1) y () b n) :
    uN lone 2 (fun _ => 1) y () b
      = (1 - 1 / (y () 0 - b 0)) + 1 / 2 * (1 - 1 / (b 0 + y () 1 - b 1)) ∧
      0 < y () 0 - b 0 ∧ 0 < b 0 + y () 1 - b 1 := by
  have e0 : cN lone (fun _ => 1) y () b 0 = y () 0 - b 0 := by
    show 1 * (0 : ℝ) + y () 0 - b 0 = _; ring
  have e1 : cN lone (fun _ => 1) y () b 1 = b 0 + y () 1 - b 1 := by
    show 1 * b 0 + y () 1 - b 1 = _; ring
  have h0 := hb 0
  have h1 := hb 1
  rw [e0] at h0
  rw [e1] at h1
  refine ⟨?_, h0, h1⟩
  unfold uN
  rw [Fin.sum_univ_two, e0, e1, crra_two h0, crra_two h1]
  show (1 : ℝ) * _ + 1 / 2 * _ = _
  ring

/-- **NEGATIVE: wealth at the return on claims does not rank options.** The
household consumes `1` now and `2` at the next date, holds no claims, and
this is its best plan. An option takes `1/2` from its income now and adds
`1` at the next date. At the return one its lifetime wealth rises by `1/2`.
Under every plan it can follow it is worse off. -/
theorem wealth_ranking_NEGATIVE :
    BestN lone 2 (fun _ => 1) (fun _ => ![1, 2]) () 0 ∧
      (1 / 2 - 1 : ℝ) + (3 - 2) / 1 = 1 / 2 ∧
      ∀ b, Limits lone () b → (∀ n, 0 < cN lone (fun _ => 1) (fun _ => ![1 / 2, 3]) () b n) →
        uN lone 2 (fun _ => 1) (fun _ => ![1 / 2, 3]) () b
          < uN lone 2 (fun _ => 1) (fun _ => ![1, 2]) () 0 := by
  have hc : ∀ n, 0 < cN lone (fun _ => 1) (fun _ => ![1, 2]) () 0 n := fun n => by
    fin_cases n
    · show (0 : ℝ) < 1 * 0 + 1 - 0; norm_num
    · show (0 : ℝ) < 1 * 0 + 2 - 0; norm_num
  have hv : uN lone 2 (fun _ => 1) (fun _ => ![1, 2]) () 0 = 1 / 4 := by
    rw [(lone_u hc).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  refine ⟨⟨fun n => ⟨le_rfl, fun h => absurd h one_ne_zero⟩, hc, fun b hb hbc => ?_⟩, by norm_num,
    fun b hb hbc => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := lone_u hbc
    rw [hv, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3 ⊢
    have b0 := (hb 0).1
    have b1 := (hb 1).1
    have k1 : 1 + b 0 ≤ 1 / (1 - b 0) := by rw [le_div_iff₀ h2]; nlinarith
    have k2 : 1 / 2 * (1 - b 0 / 2) ≤ 1 / (b 0 + 2 - b 1) := by
      rw [le_div_iff₀ h3]
      rcases le_or_gt (1 - b 0 / 2) 0 with h | h
      · nlinarith
      · nlinarith [mul_nonneg h.le b1]
    linarith
  · obtain ⟨h1, h2, h3⟩ := lone_u hbc
    rw [hv, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3 ⊢
    have b0 := (hb 0).1
    have k1 : 2 ≤ 1 / (1 / 2 - b 0) := by rw [le_div_iff₀ h2]; linarith
    have k2 : 0 < 1 / (b 0 + 3 - b 1) := one_div_pos.mpr h3
    linarith

end Neg

end CompleteLoopVoteTreeHouse

#print axioms CompleteLoopVoteTreeHouse.cN_eq
#print axioms CompleteLoopVoteTreeHouse.feasible_iff
#print axioms CompleteLoopVoteTreeHouse.ain_mix
#print axioms CompleteLoopVoteTreeHouse.cN_mix
#print axioms CompleteLoopVoteTreeHouse.limits_mix
#print axioms CompleteLoopVoteTreeHouse.first_order
#print axioms CompleteLoopVoteTreeHouse.gain_le
#print axioms CompleteLoopVoteTreeHouse.more_income
#print axioms CompleteLoopVoteTreeHouse.best_low
#print axioms CompleteLoopVoteTreeHouse.num_hyp
#print axioms CompleteLoopVoteTreeHouse.aF_num_cont
#print axioms CompleteLoopVoteTreeHouse.acl_num_cont
#print axioms CompleteLoopVoteTreeHouse.val_num_cont
#print axioms CompleteLoopVoteTreeHouse.exists_bst
#print axioms CompleteLoopVoteTreeHouse.zero_box
#print axioms CompleteLoopVoteTreeHouse.clm_feas
#print axioms CompleteLoopVoteTreeHouse.clm_nonneg
#print axioms CompleteLoopVoteTreeHouse.clm_best
#print axioms CompleteLoopVoteTreeHouse.clm_floor
#print axioms CompleteLoopVoteTreeHouse.clm_unique
#print axioms CompleteLoopVoteTreeHouse.clm_sum_le
#print axioms CompleteLoopVoteTreeHouse.clm_cont
#print axioms CompleteLoopVoteTreeHouse.clm_bestN
#print axioms CompleteLoopVoteTreeHouse.crra_two
#print axioms CompleteLoopVoteTreeHouse.lone_u
#print axioms CompleteLoopVoteTreeHouse.wealth_ranking_NEGATIVE
