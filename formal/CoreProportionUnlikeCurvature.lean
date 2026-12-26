/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreUnlikeCurvature

/-!
# Proportion with unlike curvature: the bounds do the work

`CoreUnlikePatience.proportion_forces_equal_patience` proves that two
holders who eat in a fixed proportion have one patience, when they also
have one curvature. `CoreUnlikeCurvature` left the proportion step with
unlike curvature open. This file closes that step, and shows exactly
what it costs: with unlike curvature, proportion on its own does not
force one patience. A floor and a top on what one of them eats do.

## PROVED

- `proportion_step_unlike_curvature`: two holders, unlike patience and
  unlike curvature allowed, the first eating a fixed part `θ` of what
  the second eats. Then what the second eats next, over what it eats
  now, to the power of the difference of the curvatures, is the ratio
  of the patiences. This reuses
  `CoreUnlikeCurvature.weighted_step`; the fixed part cancels and the
  two curvatures meet only in that difference. With one curvature the
  power is zero, so the ratio of the patiences is one, which is
  `proportion_forces_equal_patience`. With unlike curvature the second
  household's eating must move by one fixed factor at every date.
- `proportion_forces_equal_patience_unlike_curvature`: so if what the
  second holder eats also stays between a fixed floor and a fixed top,
  the two patiences are equal, whatever the curvatures are. This is
  `CoreUnlikeCurvature.no_two_holders_unlike_curvature` read both ways:
  whichever patience were the larger, the less patient would have the
  floor and the more patient the top, the top and the floor passing
  through the fixed proportion. No equality of curvatures is asked.
  This is the proportion step of `hold_all`, extended past one
  curvature at the price of the two bounds.
- `proportion_bounded_witness`: the bounded case is not empty at the
  level of the margin equations. Both eating `1` at every date, one
  patience, curvatures `2` and `3`, proportion `1`, floor and top
  both `1`. These are paths meeting the equations, not an outcome of
  the core, and no outcome is claimed from them.

## NEGATIVE

- `proportion_no_floor_NEGATIVE`: the floor cannot be dropped. Two
  paths meeting the margin equations at one return, in proportion `1`
  at every date, patiences `2 / 3` and `5 / 9`, curvatures `2` and
  `3`, both eating `(5 / 6) ^ t`. The top `1` holds, the patiences
  differ, and what they eat falls below every positive floor. So
  proportion with only a top does not force one patience when
  curvature differs.
- `proportion_no_top_NEGATIVE`: the top cannot be dropped either. Two
  paths meeting the margin equations at one return, in proportion `1`
  at every date, patiences `24 / 25` and `4 / 5`, curvatures `3` and
  `2`, both eating `(6 / 5) ^ t`. The floor `1` holds, the patiences
  differ, and what they eat passes every top.
- Both are paths meeting the margin equations, not outcomes of the
  core. No two outcomes are claimed from them, and no quantity is
  received in them, so nothing is left unpaid. In the two proved
  theorems above, what is eaten is `eatN` in an outcome already
  given, and the floor and the top are hypotheses, not receipts. In
  the band setting of `CoreUnlikeCurvature`, a floor under a working
  household is paid for by its pay and a top by the band, as
  `somebody_runs_out_unlike_curvature` already names; this file adds
  no new receipt and no new payment line.

## Limits

- Both households holding claims at every date is assumed, as in
  `proportion_forces_equal_patience`. Who runs out of claims, and
  whether they stay out, is not shown here.
- The floor and the top are on what the second holder eats, at the
  level of a vote equilibrium with financing open. Joining them to
  the band for a named pair, with the proportion derived rather than
  assumed, is not done here.
- A certain future with financing open is used. Real risk, and nodes
  where financing closes, are not covered.

## OPEN

- Whether savers who differ in patience, or in curvature, can give
  two outcomes with the split fixed, in a certain future or under
  real risk. By `somebody_runs_out_unlike_curvature`, in a certain
  future any such outcome has somebody out of claims at some date.
  The two NEGATIVE paths above show the proportion step cannot rule
  a second outcome out on its own when curvature differs and eating
  is unbounded on one side. They are not outcomes, so two outcomes
  remain OPEN, with no example known here and none claimed.
-/

namespace CoreProportionUnlikeCurvature

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma
  CorePriceWhenShut CoreOneWhenUnlike CoreUnlikePatience CoreUnlikeCurvature
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- The fixed part is positive, since both eat a positive amount. -/
theorem proportion_pos (h : W.VoteEq c z a) {i j : I} {θ : ℝ}
    (hprop : ∀ n, eatN W c z a i n = θ * eatN W c z a j n) : 0 < θ := by
  have h1 := hprop ⟨0, fun _ => ()⟩
  have h2 : 0 < eatN W c z a i ⟨0, fun _ => ()⟩ := h.pos i ⟨0, fun _ => ()⟩
  have h3 : 0 < eatN W c z a j ⟨0, fun _ => ()⟩ := h.pos j ⟨0, fun _ => ()⟩
  rw [h1] at h2
  exact pos_of_mul_pos_left h2 h3.le

/-- **The proportion step with unlike curvature (PROVED).** Two holders
in a certain future with financing open, the first eating a fixed part
of what the second eats. What the second eats next, over what it eats
now, to the power of the difference of the curvatures, is the ratio of
the patiences. The fixed part and the return both cancel. -/
theorem proportion_step_unlike_curvature (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n)
    {θ : ℝ} (hprop : ∀ n, eatN W c z a i n = θ * eatN W c z a j n)
    (n : IHist Unit) :
    (eatN W c z a j (ich n ()) / eatN W c z a j n) ^ (W.σ i - W.σ j)
      = W.P.β i / W.P.β j := by
  have hθ : 0 < θ := proportion_pos h hprop
  have hx : 0 < eatN W c z a j n := h.pos j n
  have hy : 0 < eatN W c z a j (ich n ()) := h.pos j (ich n ())
  have hw := weighted_step b ho h hk hi hj n
  rw [hprop (ich n ()), hprop n] at hw
  have key : ∀ u : ℝ, 0 < u →
      (θ * u) ^ W.σ i / u ^ W.σ j = θ ^ W.σ i * u ^ (W.σ i - W.σ j) := by
    intro u hu
    rw [Real.mul_rpow hθ.le hu.le, Real.rpow_sub hu]
    ring
  rw [key _ hy, key _ hx] at hw
  have hθσ : (0 : ℝ) < θ ^ W.σ i := Real.rpow_pos_of_pos hθ _
  have hstep : eatN W c z a j (ich n ()) ^ (W.σ i - W.σ j)
      = (W.P.β i / W.P.β j) * eatN W c z a j n ^ (W.σ i - W.σ j) := by
    refine mul_left_cancel₀ hθσ.ne' ?_
    rw [hw]
    ring
  rw [Real.div_rpow hy.le hx.le, hstep,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']

/-- **Proportion kept, with a floor and a top, forces one patience
(PROVED)**, with unlike curvature allowed. Two holders in a certain
future with financing open, the first eating a fixed part of what the
second eats, and what the second eats staying between a fixed floor
and a fixed top. Then the two patiences are equal. This is
`proportion_forces_equal_patience` with the one-curvature hypothesis
removed and the two bounds added, and the NEGATIVE paths below show
neither bound can be dropped. -/
theorem proportion_forces_equal_patience_unlike_curvature
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n)
    {θ fl top : ℝ} (hprop : ∀ n, eatN W c z a i n = θ * eatN W c z a j n)
    (hfl : 0 < fl) (hflj : ∀ n, fl ≤ eatN W c z a j n)
    (htopj : ∀ n, eatN W c z a j n ≤ top) :
    W.P.β i = W.P.β j := by
  have hθ : 0 < θ := proportion_pos h hprop
  rcases lt_trichotomy (W.P.β i) (W.P.β j) with hlt | heq | hgt
  · -- the second is the more patient: the first has the floor,
    -- through the proportion, and the second has the top
    exact (no_two_holders_unlike_curvature b ho h hk (i := j) (j := i) hlt hj hi
        (mul_pos hθ hfl)
        (fun n => by
          rw [hprop n]
          exact mul_le_mul_of_nonneg_left (hflj n) hθ.le)
        htopj).elim
  · exact heq
  · -- the first is the more patient: the second has the floor and
    -- the first has the top, through the proportion
    exact (no_two_holders_unlike_curvature b ho h hk (i := i) (j := j) hgt hi hj
        hfl hflj
        (fun n => by
          rw [hprop n]
          exact mul_le_mul_of_nonneg_left (htopj n) hθ.le)).elim

/-- **The bounded proportion case is not empty (witness, for the
margin equations).** Both eating `1` at every date, one patience,
curvatures `2` and `3`, proportion `1`, floor and top both `1`, at one
return. Paths meeting the equations, not an outcome of the core. -/
theorem proportion_bounded_witness :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σi σj θ : ℝ,
      0 < θ ∧ 0 < βi ∧ βi < 1 ∧ βi = βj ∧ 0 < r ∧
      1 < σi ∧ 1 < σj ∧ σi ≠ σj ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t = θ * cj t) ∧ (∀ t, 1 ≤ cj t ∧ cj t ≤ 1) ∧
      (∀ t, ci t ^ (-σi) = βi * r * ci (t + 1) ^ (-σi)) ∧
      (∀ t, cj t ^ (-σj) = βj * r * cj (t + 1) ^ (-σj)) := by
  refine ⟨fun _ => 1, fun _ => 1, 24 / 25, 24 / 25, 25 / 24, 2, 3, 1,
    one_pos, by norm_num, by norm_num, rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, fun t => one_pos, fun t => one_pos,
    fun t => by norm_num, fun t => ⟨le_rfl, le_rfl⟩,
    fun t => by norm_num, fun t => by norm_num⟩

/-- **The floor cannot be dropped (NEGATIVE, for the margin
equations).** Proportion `1` at every date, patiences `2 / 3` and
`5 / 9`, curvatures `2` and `3`, both eating `(5 / 6) ^ t` at one
return. The top `1` holds and the patiences differ, but what they eat
falls below every positive floor. So proportion with only a top does
not force one patience when curvature differs. Paths meeting the
equations, not an outcome of the core. -/
theorem proportion_no_floor_NEGATIVE :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σi σj θ : ℝ,
      0 < θ ∧ 0 < βj ∧ βj < βi ∧ βi < 1 ∧ 0 < r ∧
      1 < σi ∧ 1 < σj ∧ σi ≠ σj ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t = θ * cj t) ∧ (∀ t, cj t ≤ 1) ∧
      (∀ t, ci t ^ (-σi) = βi * r * ci (t + 1) ^ (-σi)) ∧
      (∀ t, cj t ^ (-σj) = βj * r * cj (t + 1) ^ (-σj)) ∧
      ∀ fl : ℝ, 0 < fl → ∃ t, cj t < fl := by
  refine ⟨fun t => (5 / 6 : ℝ) ^ t, fun t => (5 / 6 : ℝ) ^ t,
    2 / 3, 5 / 9, 25 / 24, 2, 3, 1,
    one_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun t => pow_pos (by norm_num) t, fun t => pow_pos (by norm_num) t,
    fun t => by norm_num,
    fun t => pow_le_one₀ (by norm_num) (by norm_num),
    fun t => ?_, fun t => ?_, fun fl hfl => ?_⟩
  · have hx : (0 : ℝ) < (5 / 6) ^ t := pow_pos (by norm_num) t
    show ((5 / 6 : ℝ) ^ t) ^ (-(2 : ℝ))
      = 2 / 3 * (25 / 24) * ((5 / 6 : ℝ) ^ (t + 1)) ^ (-(2 : ℝ))
    rw [pow_succ, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0 : ℝ) < 5 / 6)).le,
      Real.rpow_natCast]
    field_simp [hx.ne']
    ring
  · have hx : (0 : ℝ) < (5 / 6) ^ t := pow_pos (by norm_num) t
    show ((5 / 6 : ℝ) ^ t) ^ (-(3 : ℝ))
      = 5 / 9 * (25 / 24) * ((5 / 6 : ℝ) ^ (t + 1)) ^ (-(3 : ℝ))
    rw [pow_succ, show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0 : ℝ) < 5 / 6)).le,
      Real.rpow_natCast]
    field_simp [hx.ne']
    ring
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / fl) (by norm_num : (1 : ℝ) < 6 / 5)
    refine ⟨t, ?_⟩
    show (5 / 6 : ℝ) ^ t < fl
    have e : (5 / 6 : ℝ) ^ t = 1 / (6 / 5) ^ t := by
      rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num, inv_pow, one_div]
    rw [e, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 6 / 5) t)]
    have h1 : fl * (1 / fl) < fl * (6 / 5) ^ t :=
      mul_lt_mul_of_pos_left ht hfl
    rw [mul_one_div_cancel hfl.ne'] at h1
    linarith

/-- **The top cannot be dropped (NEGATIVE, for the margin
equations).** Proportion `1` at every date, patiences `24 / 25` and
`4 / 5`, curvatures `3` and `2`, both eating `(6 / 5) ^ t` at one
return. The floor `1` holds and the patiences differ, but what they
eat passes every top. So proportion with only a floor does not force
one patience when curvature differs. Paths meeting the equations, not
an outcome of the core. -/
theorem proportion_no_top_NEGATIVE :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σi σj θ : ℝ,
      0 < θ ∧ 0 < βj ∧ βj < βi ∧ βi < 1 ∧ 0 < r ∧
      1 < σi ∧ 1 < σj ∧ σi ≠ σj ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t = θ * cj t) ∧ (∀ t, 1 ≤ cj t) ∧
      (∀ t, ci t ^ (-σi) = βi * r * ci (t + 1) ^ (-σi)) ∧
      (∀ t, cj t ^ (-σj) = βj * r * cj (t + 1) ^ (-σj)) ∧
      ∀ top : ℝ, ∃ t, top < cj t := by
  refine ⟨fun t => (6 / 5 : ℝ) ^ t, fun t => (6 / 5 : ℝ) ^ t,
    24 / 25, 4 / 5, 9 / 5, 3, 2, 1,
    one_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun t => pow_pos (by norm_num) t, fun t => pow_pos (by norm_num) t,
    fun t => by norm_num,
    fun t => one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6 / 5),
    fun t => ?_, fun t => ?_,
    fun top => pow_unbounded_of_one_lt top (by norm_num : (1 : ℝ) < 6 / 5)⟩
  · have hx : (0 : ℝ) < (6 / 5) ^ t := pow_pos (by norm_num) t
    show ((6 / 5 : ℝ) ^ t) ^ (-(3 : ℝ))
      = 24 / 25 * (9 / 5) * ((6 / 5 : ℝ) ^ (t + 1)) ^ (-(3 : ℝ))
    rw [pow_succ, show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0 : ℝ) < 6 / 5)).le,
      Real.rpow_natCast]
    field_simp [hx.ne']
    ring
  · have hx : (0 : ℝ) < (6 / 5) ^ t := pow_pos (by norm_num) t
    show ((6 / 5 : ℝ) ^ t) ^ (-(2 : ℝ))
      = 4 / 5 * (9 / 5) * ((6 / 5 : ℝ) ^ (t + 1)) ^ (-(2 : ℝ))
    rw [pow_succ, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0 : ℝ) < 6 / 5)).le,
      Real.rpow_natCast]
    field_simp [hx.ne']
    ring

end CoreProportionUnlikeCurvature

#print axioms CoreProportionUnlikeCurvature.proportion_pos
#print axioms CoreProportionUnlikeCurvature.proportion_step_unlike_curvature
#print axioms CoreProportionUnlikeCurvature.proportion_forces_equal_patience_unlike_curvature
#print axioms CoreProportionUnlikeCurvature.proportion_bounded_witness
#print axioms CoreProportionUnlikeCurvature.proportion_no_floor_NEGATIVE
#print axioms CoreProportionUnlikeCurvature.proportion_no_top_NEGATIVE
