/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreUnlikePatience

/-!
# Unlike curvature as well: somebody still runs out of claims

`CoreUnlikePatience` proves that savers who differ in patience cannot all
hold claims at every date, but only when they share one curvature. This
file drops that. The curvatures may differ as well. Somebody still runs
out, for the same reason, read with each household's own curvature.

What the more patient eats, to the power of its own curvature, over what
the less patient eats, to the power of its own curvature, is multiplied
by the ratio of the patiences at every date. The return is the same for
both, so it cancels, and the two curvatures never have to meet. That is
the whole step. With one curvature this weighted ratio is the ratio in
`CoreUnlikePatience.ratio_step`, to the power of the curvature.

## PROVED

- `weighted_step`: two holders, unlike patience and unlike curvature
  allowed. The weighted ratio above is multiplied by the ratio of the
  patiences at every date. This reuses
  `CoreUnlikePatience.euler_holder` for each holder, with its own
  patience and curvature. Nothing about the split, the vote or the path
  of compute is used.
- `no_two_holders_unlike_curvature`: so the two cannot both hold claims
  at every date when the less patient eats at least a fixed amount at
  every date and the more patient eats at most a fixed amount. The
  weighted ratio would pass every bound. No equality of curvatures is
  asked, and only that both curvatures are above zero is used.
- `somebody_runs_out_unlike_curvature`: in the setting of
  `CoreOneWhenUnlike`, a certain future with financing open, two
  households of unlike patience, curvatures anything, and the less
  patient doing some of the work. In every outcome in the band, at some
  date at least one of the two holds no claims. The floor under what the
  less patient eats is paid for by its pay
  (`CompleteLoopAmendForever.income_floor` and `even_floor`, the second
  already with the less patient's own curvature). The top on what the
  more patient eats is paid for by the band (`Givens.eat_top`, with the
  claims added up by `CoreReads.ain_sum`). No other quantity is
  received, so nothing is left unpaid. This is
  `CoreUnlikePatience.somebody_runs_out` with the one-curvature
  hypothesis removed, and no other change.
- `no_all_hold_unlike_curvature`: so an outcome in which everybody
  holds claims at every date does not exist when some less patient
  household does some of the work, whatever the curvatures are. The
  class in which `one_outcome_any_division` gives one outcome is empty
  as soon as patience differs. Curvature differing does not rescue it.

## NEGATIVE

- `drift_witness_unlike_curvature`: the floor on the less patient
  cannot be dropped, even with unlike curvature. Two paths that meet
  the margin equations at one return, with patiences `24 / 25` and
  `5 / 9` and curvatures `2` and `3`, where the more patient eats `1`
  at every date and the less patient eats `(5 / 6) ^ t`. Both hold at
  every date in the equations, and the ratio passes every bound. These
  are paths meeting the margin equations, not an outcome of the core,
  and no outcome is claimed from them.
- `equal_patience_witness_unlike_curvature`: unlike patience cannot be
  dropped either. With one patience and curvatures `2` and `3`, both
  eating `1` at every date meets the margin equations at one return,
  and nothing drifts. Unlike curvature on its own forces nobody out.
  It is the difference in patience that does the work.
- Dropping the top on the more patient breaks
  `no_two_holders_unlike_curvature` the same way as in
  `CoreUnlikePatience`, by the drift paths read the other way. No
  separate example is claimed.

## Limits

- Somebody holds no claims at some date. It is not shown who, and it is
  not shown that they stay out. A household that runs out may hold
  claims again at a later date here.
- That an outcome in the band exists at all, with unlike patience or
  unlike curvature, is not shown here. Every outcome there is has
  somebody out at some date. Existence is a separate question.
- A certain future with financing open is used. Real risk, and nodes
  where financing closes, are not covered. There the price of an old
  claim need not be one, and the return does not cancel in the same
  way.
- The proportion step is not extended. If what one holder eats stays a
  fixed part of what the other eats, with unlike curvature, what
  follows for the patiences is not proved here.

## OPEN

- Whether savers who differ in patience, or in curvature, can give two
  outcomes with the split fixed, in a certain future or under real
  risk. By `somebody_runs_out_unlike_curvature`, in a certain future
  any such outcome has somebody out of claims at some date, so the
  proof for any division does not reach it. No example of two outcomes
  is known here, and none is claimed.
-/

namespace CoreUnlikeCurvature

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma
  CorePriceWhenShut CoreOneWhenUnlike CoreUnlikePatience
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- **The weighted ratio of what two holders eat (PROVED).** Unlike
patience and unlike curvature allowed. What the first eats, to the power
of its own curvature, over what the second eats, to the power of its
own, is multiplied by the ratio of the patiences at the next date. The
return is the same for both, so it cancels. -/
theorem weighted_step (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I}
    (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n) (n : IHist Unit) :
    eatN W c z a i (ich n ()) ^ W.σ i / eatN W c z a j (ich n ()) ^ W.σ j
      = (W.P.β i / W.P.β j)
        * (eatN W c z a i n ^ W.σ i / eatN W c z a j n ^ W.σ j) := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have ei := euler_holder b ho h hk hi n
  have ej := euler_holder b ho h hk hj n
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  have hR : W.r c z (ich n ()) ≠ 0 := by
    intro hR
    rw [hR, mul_zero, zero_mul] at ei
    exact (Real.rpow_pos_of_pos (hci n) _).ne' ei
  -- one margin equation, read forwards: what is eaten next, to the
  -- power of the curvature, is patience times return times what is
  -- eaten now, to the same power
  have key : ∀ {A B β : ℝ}, 0 < β →
      A⁻¹ = β * W.r c z (ich n ()) * B⁻¹ → B = β * W.r c z (ich n ()) * A := by
    intro A B β hβ h1
    have h2 : B⁻¹ = A⁻¹ / (β * W.r c z (ich n ())) := by
      rw [eq_div_iff (mul_ne_zero hβ.ne' hR), h1]
      ring
    calc B = (B⁻¹)⁻¹ := (inv_inv B).symm
      _ = (A⁻¹ / (β * W.r c z (ich n ())))⁻¹ := congrArg Inv.inv h2
      _ = (β * W.r c z (ich n ())) / A⁻¹ := inv_div _ _
      _ = β * W.r c z (ich n ()) * A := div_inv_eq_mul _ _
  have gi : eatN W c z a i (ich n ()) ^ W.σ i
      = W.P.β i * W.r c z (ich n ()) * eatN W c z a i n ^ W.σ i := by
    refine key hβi ?_
    rwa [Real.rpow_neg (hci n).le, Real.rpow_neg (hci (ich n ())).le] at ei
  have gj : eatN W c z a j (ich n ()) ^ W.σ j
      = W.P.β j * W.r c z (ich n ()) * eatN W c z a j n ^ W.σ j := by
    refine key hβj ?_
    rwa [Real.rpow_neg (hcj n).le, Real.rpow_neg (hcj (ich n ())).le] at ej
  rw [gi, gj, div_mul_div_comm,
    div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hβj.ne' hR)
        (Real.rpow_pos_of_pos (hcj n) (W.σ j)).ne')
      (mul_ne_zero hβj.ne' (Real.rpow_pos_of_pos (hcj n) (W.σ j)).ne')]
  ring

/-- **Two holders of unlike patience cannot both hold for good
(PROVED)**, with unlike curvature allowed, when the less patient eats
at least `fl` at every date and the more patient eats at most `top`.
The weighted ratio would pass every bound. -/
theorem no_two_holders_unlike_curvature (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hβ : W.P.β j < W.P.β i) (hi : ∀ n, 0 < a i n)
    (hj : ∀ n, 0 < a j n) {fl top : ℝ} (hfl : 0 < fl)
    (hflj : ∀ n, fl ≤ eatN W c z a j n) (htop : ∀ n, eatN W c z a i n ≤ top) :
    False := by
  have hσi0 : 0 < W.σ i := by linarith [b.σ_gt_one i]
  have hσj0 : 0 < W.σ j := by linarith [b.σ_gt_one j]
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  have hbase : 1 < W.P.β i / W.P.β j := (one_lt_div hβj).2 hβ
  -- the weighted ratio after `t` dates, from any start
  have iter : ∀ (t : ℕ) (n : IHist Unit), ∃ m,
      eatN W c z a i m ^ W.σ i / eatN W c z a j m ^ W.σ j
        = (W.P.β i / W.P.β j) ^ t
          * (eatN W c z a i n ^ W.σ i / eatN W c z a j n ^ W.σ j) := by
    intro t
    induction t with
    | zero => exact fun n => ⟨n, by simp⟩
    | succ t ih =>
      intro n
      obtain ⟨m, hm⟩ := ih n
      refine ⟨ich m (), ?_⟩
      rw [weighted_step b ho h hk hi hj m, hm, pow_succ]
      ring
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt
    ((top ^ W.σ i / fl ^ W.σ j)
      / (eatN W c z a i ⟨0, fun _ => ()⟩ ^ W.σ i
        / eatN W c z a j ⟨0, fun _ => ()⟩ ^ W.σ j)) hbase
  obtain ⟨m, hm⟩ := iter t ⟨0, fun _ => ()⟩
  have h1 : eatN W c z a i m ^ W.σ i / eatN W c z a j m ^ W.σ j
      ≤ top ^ W.σ i / fl ^ W.σ j :=
    div_le_div₀
      ((Real.rpow_pos_of_pos (h.pos i m) _).le.trans
        (Real.rpow_le_rpow (h.pos i m).le (htop m) hσi0.le))
      (Real.rpow_le_rpow (h.pos i m).le (htop m) hσi0.le)
      (Real.rpow_pos_of_pos hfl _)
      (Real.rpow_le_rpow hfl.le (hflj m) hσj0.le)
  have h2 : 0 < eatN W c z a i ⟨0, fun _ => ()⟩ ^ W.σ i
      / eatN W c z a j ⟨0, fun _ => ()⟩ ^ W.σ j :=
    div_pos (Real.rpow_pos_of_pos (h.pos i _) _) (Real.rpow_pos_of_pos (h.pos j _) _)
  rw [hm] at h1
  have h3 : top ^ W.σ i / fl ^ W.σ j
      < (W.P.β i / W.P.β j) ^ t
        * (eatN W c z a i ⟨0, fun _ => ()⟩ ^ W.σ i
          / eatN W c z a j ⟨0, fun _ => ()⟩ ^ W.σ j) := by
    rw [div_lt_iff₀ h2] at ht
    linarith
  linarith

/-- **Somebody runs out of claims, unlike curvature allowed (PROVED).**
The setting of `CoreOneWhenUnlike`, a certain future with financing
open. Two households have unlike patience, curvatures anything, and the
less patient does some of the work. In every outcome in the band, at
some date at least one of the two holds no claims. So an outcome in
which everybody holds claims at every date, the class in which
`one_outcome_any_division` gives one outcome, does not exist when
patience differs, whatever the curvatures are. -/
theorem somebody_runs_out_unlike_curvature [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j) :
    (∃ n, a i n = 0) ∨ ∃ n, a j n = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hno_i, hno_j⟩ := hno
  have hi : ∀ n, 0 < a i n := fun n =>
    lt_of_le_of_ne (h.votes.limits i n).1 (Ne.symm (hno_i n))
  have hj : ∀ n, 0 < a j n := fun n =>
    lt_of_le_of_ne (h.votes.limits j n).1 (Ne.symm (hno_j n))
  -- the floor under what the less patient eats, paid for by its pay,
  -- with its own curvature
  obtain ⟨ylow, hylow, hy⟩ := CompleteLoopAmendForever.income_floor G.base G.ok
    G.m0_pos G.cT_pos h.votes.split_mem (fun n => (h.band n).1)
    (fun n => (h.cap n)) j hℓj
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (G.ret_le h n).1
    linarith [G.base.δ_lt_one]
  have hflj : ∀ n, ylow * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) ≤ eatN W c z a j n :=
    fun n => even_floor G.base G.ok h.votes hr hylow hy n
  have hfl : 0 < ylow * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) :=
    mul_pos hylow (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one j]) _)
  -- the top on what the more patient eats, paid for by the band
  have hain : ∀ n, ain (W.house c) i (a i) n ≤ M := by
    intro n
    have h1 : ain (W.house c) i (a i) n ≤ ∑ t, ain (W.house c) t (a t) n :=
      single_le_sum (f := fun t => ain (W.house c) t (a t) n)
        (fun t _ => CoreReads.ain_nonneg G.base
          (fun m => (h.votes.limits t m).1) n) (mem_univ i)
    rw [CoreReads.ain_sum G.base h.votes.clear n] at h1
    exact h1.trans (G.K_in h n).2
  exact no_two_holders_unlike_curvature G.base G.ok h.votes hk hβ hi hj hfl hflj
    (fun n => G.eat_top h i n (hain n))

/-- **Nobody holds claims at every date when patience differs
(PROVED)**, whatever the curvatures are, as long as a less patient
household does some of the work. -/
theorem no_all_hold_unlike_curvature [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j) :
    ¬ ∀ t n, 0 < a t n := by
  intro ha
  rcases somebody_runs_out_unlike_curvature G h hk hβ hℓj with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact (ha i n).ne' hn
  · exact (ha j n).ne' hn

/-- **The floor cannot be dropped, unlike curvature allowed (NEGATIVE,
for the margin equations).** Two paths at one return, patiences
`24 / 25` and `5 / 9`, curvatures `2` and `3`. The more patient eats
`1` at every date, the less patient `(5 / 6) ^ t`. Both meet the margin
equation at every date, with their own curvature, and the ratio of what
they eat passes every bound. So
`no_two_holders_unlike_curvature` needs its floor, or its top. These
are paths meeting the equations, not an outcome of the core. -/
theorem drift_witness_unlike_curvature :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σi σj : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 0 < r ∧ 1 < σi ∧ 1 < σj ∧ σi ≠ σj ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t ^ (-σi) = βi * r * ci (t + 1) ^ (-σi)) ∧
      (∀ t, cj t ^ (-σj) = βj * r * cj (t + 1) ^ (-σj)) ∧
      ∀ M : ℝ, ∃ t, M < ci t / cj t := by
  refine ⟨fun _ => 1, fun t => (5 / 6 : ℝ) ^ t, 24 / 25, 5 / 9, 25 / 24, 2, 3,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun t => one_pos, fun t => pow_pos (by norm_num) t, fun t => ?_,
    fun t => ?_, fun M => ?_⟩
  · norm_num
  · have hx : (0:ℝ) < (5 / 6) ^ t := pow_pos (by norm_num) t
    show ((5 / 6 : ℝ) ^ t) ^ (-(3:ℝ))
      = 5 / 9 * (25 / 24) * ((5 / 6 : ℝ) ^ (t + 1)) ^ (-(3:ℝ))
    rw [pow_succ, show (-(3:ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0:ℝ) < 5 / 6)).le, Real.rpow_natCast]
    field_simp [hx.ne'] <;> ring
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 6 / 5)
    refine ⟨t, ?_⟩
    have e : (6 / 5 : ℝ) ^ t = 1 / (5 / 6) ^ t := by
      rw [show (6 / 5 : ℝ) = (5 / 6)⁻¹ by norm_num, inv_pow, one_div]
    rw [← e]
    exact ht

/-- **Unlike patience cannot be dropped (NEGATIVE, for the margin
equations).** One patience, curvatures `2` and `3`, both eating `1` at
every date, meets the margin equations at one return and nothing
drifts. Unlike curvature on its own forces nobody out of claims. -/
theorem equal_patience_witness_unlike_curvature :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σi σj : ℝ,
      0 < βi ∧ βi < 1 ∧ βi = βj ∧ 0 < r ∧ 1 < σi ∧ 1 < σj ∧ σi ≠ σj ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t ^ (-σi) = βi * r * ci (t + 1) ^ (-σi)) ∧
      (∀ t, cj t ^ (-σj) = βj * r * cj (t + 1) ^ (-σj)) ∧
      ∀ t, ci t / cj t = 1 := by
  refine ⟨fun _ => 1, fun _ => 1, 24 / 25, 24 / 25, 25 / 24, 2, 3,
    by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, fun t => one_pos, fun t => one_pos, fun t => ?_, fun t => ?_,
    fun t => by norm_num⟩
  · norm_num
  · norm_num

end CoreUnlikeCurvature

#print axioms CoreUnlikeCurvature.weighted_step
#print axioms CoreUnlikeCurvature.no_two_holders_unlike_curvature
#print axioms CoreUnlikeCurvature.somebody_runs_out_unlike_curvature
#print axioms CoreUnlikeCurvature.no_all_hold_unlike_curvature
#print axioms CoreUnlikeCurvature.drift_witness_unlike_curvature
#print axioms CoreUnlikeCurvature.equal_patience_witness_unlike_curvature
