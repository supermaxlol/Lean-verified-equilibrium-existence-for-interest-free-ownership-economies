/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneWhenUnlike

/-!
# Savers who differ in patience: somebody runs out of claims

`CoreOneWhenUnlike` proves one outcome in two cases. Owners in proportion among
themselves with impatient workers, under real risk. And any division of claims
in a certain future, among outcomes in which everybody holds claims at every
date, when everybody has one patience and one curvature. This file is about
the case those two leave: savers who differ in patience. It does not prove
one outcome there, and it does not give two outcomes. It proves that the
second case cannot be stretched to cover it, because its class of outcomes
is empty when patience differs.

## PROVED

- `euler_holder`: in a certain future with financing open, somebody who
  holds claims at every date saves rightly at the margin, with their own
  patience and curvature. This is the step `side_of_all` makes for everybody
  at once, read one household at a time.
- `ratio_step`: two such holders with one curvature. What the more patient
  eats, over what the less patient eats, to the power of the curvature, is
  multiplied by the ratio of the patiences at every date. The return is the
  same for both, so it cancels. Nothing about the split, the vote or the
  path of compute is used.
- `no_two_holders`: so the two cannot both hold claims at every date when
  the less patient eats at least a fixed amount at every date and the more
  patient eats at most a fixed amount. The ratio would pass every bound.
- `somebody_runs_out`: in the setting of `CoreOneWhenUnlike`, a certain
  future with financing open, one curvature, two households of unlike
  patience, and the less patient doing some of the work. In every outcome
  in the band, at some date at least one of the two holds no claims. The
  floor under what the less patient eats is paid for by its pay
  (`CompleteLoopAmendForever.income_floor` and `even_floor`). The top on
  what the more patient eats is paid for by the band (`Givens.eat_top`).
  No other quantity is received, so nothing is left unpaid.
- `proportion_forces_equal_patience`: if what one holder eats stays a fixed
  part of what the other eats, their patiences are equal. So the proportion
  that `hold_all` keeps among savers of one patience cannot be kept among
  savers of unlike patience. That is the exact step that stops.

## NEGATIVE

- `drift_witness`: the floor on the less patient cannot be dropped. Two
  paths that meet the margin equations at one return, with patiences
  `24 / 25` and `2 / 3` and curvature `2`, where the more patient eats `1`
  at every date and the less patient eats `(5 / 6) ^ t`. Both hold at every
  date in the equations, and the ratio passes every bound. These are paths
  meeting the margin equations, not an outcome of the core, and no outcome
  is claimed from them.
- Dropping the top on the more patient breaks `no_two_holders` the same
  way, by the same paths read the other way. No separate example is claimed.

## Limits

- Somebody holds no claims at some date. It is not shown who, and it is not
  shown that they stay out. A household that runs out may hold claims again
  at a later date here.
- One curvature is used. Unlike curvature is not covered.
- A certain future with financing open is used. Real risk, and nodes where
  financing closes, are not covered. There the price of an old claim need
  not be one, and the return does not cancel in the same way.

## OPEN

- Whether savers who differ in patience can give two outcomes with the
  split fixed, in a certain future or under real risk. By
  `somebody_runs_out`, in a certain future any such outcome has somebody
  out of claims at some date, so the proof for any division does not reach
  it. No example of two outcomes is known here, and none is claimed.
-/

namespace CoreUnlikePatience

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma
  CorePriceWhenShut CoreOneWhenUnlike
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- **Saving at the margin, with one's own patience (PROVED).** A certain
future, financing open at every node, and a household that holds claims at
every date. What it eats, to the power of minus its curvature, is its
patience times what a claim returns at the next date times the same thing
there. -/
theorem euler_holder (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {j : I} (ha : ∀ n, 0 < a j n)
    (n : IHist Unit) :
    eatN W c z a j n ^ (-W.σ j)
      = W.P.β j * W.r c z (ich n ()) * eatN W c z a j (ich n ()) ^ (-W.σ j) := by
  have su : ∀ f : Unit → ℝ, ∑ s, f s = f () := fun f => Fintype.sum_unique f
  have h0 : ∀ m, claimPrice W c z a k j m = 1 := fun m =>
    (claim_fix ho j m).2 fun hF => zero_ne_one (hF.1.symm.trans (hk m))
  have h1 := wt_mean ho h j (claimPrice W c z a k j) n
  rw [← (price_is_mean b ho h ha n).1, h0] at h1
  unfold wt paysAt at h1
  rw [su, h0, show (ich n ()).1 = n.1 + 1 from rfl, pow_succ] at h1
  have hp := ho.pr_sum n
  rw [su] at hp
  rw [hp] at h1
  refine mul_left_cancel₀ (mul_pos (pow_pos (b.reg.β_pos j) n.1) (ho.pr_pos n)).ne' ?_
  linarith

/-- **The ratio of what two holders eat (PROVED).** One curvature, unlike
patience allowed. At the next date the ratio, to the power of the curvature,
is the ratio of the patiences times what it was. -/
theorem ratio_step (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} (hσ : W.σ i = W.σ j)
    (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n) (n : IHist Unit) :
    (eatN W c z a i (ich n ()) / eatN W c z a j (ich n ())) ^ W.σ i
      = (W.P.β i / W.P.β j) * (eatN W c z a i n / eatN W c z a j n) ^ W.σ i := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have ei := euler_holder b ho h hk hi n
  have ej := euler_holder b ho h hk hj n
  rw [← hσ] at ej
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  have hR : W.r c z (ich n ()) ≠ 0 := by
    intro hR
    rw [hR, mul_zero, zero_mul] at ei
    exact (Real.rpow_pos_of_pos (hci n) _).ne' ei
  -- one margin equation, read forwards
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
  have gj : eatN W c z a j (ich n ()) ^ W.σ i
      = W.P.β j * W.r c z (ich n ()) * eatN W c z a j n ^ W.σ i := by
    refine key hβj ?_
    rwa [Real.rpow_neg (hcj n).le, Real.rpow_neg (hcj (ich n ())).le] at ej
  rw [Real.div_rpow (hci (ich n ())).le (hcj (ich n ())).le,
    Real.div_rpow (hci n).le (hcj n).le, gi, gj, div_mul_div_comm,
    div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hβj.ne' hR)
        (Real.rpow_pos_of_pos (hcj n) (W.σ i)).ne')
      (mul_ne_zero hβj.ne' (Real.rpow_pos_of_pos (hcj n) (W.σ i)).ne')]
  ring

/-- **Two holders of unlike patience cannot both hold for good (PROVED)**,
when the less patient eats at least `fl` at every date and the more patient
eats at most `top`. The ratio of what they eat would pass every bound. -/
theorem no_two_holders (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} (hσ : W.σ i = W.σ j)
    (hβ : W.P.β j < W.P.β i) (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n)
    {fl top : ℝ} (hfl : 0 < fl) (hflj : ∀ n, fl ≤ eatN W c z a j n)
    (htop : ∀ n, eatN W c z a i n ≤ top) : False := by
  have hσ0 : 0 < W.σ i := by linarith [b.σ_gt_one i]
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  have hbase : 1 < W.P.β i / W.P.β j := (one_lt_div hβj).2 hβ
  set ρ : IHist Unit → ℝ := fun n => eatN W c z a i n / eatN W c z a j n with hρ
  have hρpos : ∀ n, 0 < ρ n := fun n => div_pos (h.pos i n) (h.pos j n)
  have hρtop : ∀ n, ρ n ≤ top / fl := fun n =>
    div_le_div₀ ((h.pos i n).le.trans (htop n)) (htop n) hfl (hflj n)
  -- the ratio after `t` dates, from any start
  have iter : ∀ (t : ℕ) (n : IHist Unit), ∃ m,
      ρ m ^ W.σ i = (W.P.β i / W.P.β j) ^ t * ρ n ^ W.σ i := by
    intro t
    induction t with
    | zero => exact fun n => ⟨n, by simp⟩
    | succ t ih =>
      intro n
      obtain ⟨m, hm⟩ := ih n
      refine ⟨ich m (), ?_⟩
      rw [ratio_step b ho h hk hσ hi hj m, hm, pow_succ]
      ring
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt
    ((top / fl) ^ W.σ i / ρ ⟨0, fun _ => ()⟩ ^ W.σ i) hbase
  obtain ⟨m, hm⟩ := iter t ⟨0, fun _ => ()⟩
  have h1 : ρ m ^ W.σ i ≤ (top / fl) ^ W.σ i :=
    Real.rpow_le_rpow (hρpos m).le (hρtop m) hσ0.le
  have h2 : 0 < ρ ⟨0, fun _ => ()⟩ ^ W.σ i := Real.rpow_pos_of_pos (hρpos _) _
  rw [hm] at h1
  have h3 : (top / fl) ^ W.σ i
      < (W.P.β i / W.P.β j) ^ t * ρ ⟨0, fun _ => ()⟩ ^ W.σ i := by
    rw [div_lt_iff₀ h2] at ht
    linarith
  linarith

/-- **Somebody runs out of claims (PROVED).** The setting of
`CoreOneWhenUnlike`, a certain future with financing open. Two households
have one curvature and unlike patience, and the less patient does some of
the work. In every outcome in the band, at some date at least one of the
two holds no claims. So an outcome in which everybody holds claims at
every date, the class in which `one_outcome_any_division` gives one
outcome, does not exist when patience differs. -/
theorem somebody_runs_out [W.Plain] (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (hk : ∀ n, W.kap n = 1) {i j : I}
    (hσ : W.σ i = W.σ j) (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j) :
    (∃ n, a i n = 0) ∨ ∃ n, a j n = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hno_i, hno_j⟩ := hno
  have hi : ∀ n, 0 < a i n := fun n =>
    lt_of_le_of_ne (h.votes.limits i n).1 (Ne.symm (hno_i n))
  have hj : ∀ n, 0 < a j n := fun n =>
    lt_of_le_of_ne (h.votes.limits j n).1 (Ne.symm (hno_j n))
  -- the floor under what the less patient eats, paid for by its pay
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
  exact no_two_holders G.base G.ok h.votes hk hσ hβ hi hj hfl hflj
    (fun n => G.eat_top h i n (hain n))

/-- **Proportion kept forces one patience (PROVED).** If what one holder
eats is a fixed part of what the other eats at every date, the two have the
same patience. This is the step `hold_all` uses among savers, and it stops
here when patience differs. -/
theorem proportion_forces_equal_patience (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hσ : W.σ i = W.σ j) (hi : ∀ n, 0 < a i n) (hj : ∀ n, 0 < a j n)
    {θ : ℝ} (hprop : ∀ n, eatN W c z a i n = θ * eatN W c z a j n) :
    W.P.β i = W.P.β j := by
  have hσ0 : 0 < W.σ i := by linarith [b.σ_gt_one i]
  have hθ : 0 < θ := by
    have h1 := hprop ⟨0, fun _ => ()⟩
    have h2 : 0 < eatN W c z a i ⟨0, fun _ => ()⟩ := h.pos i ⟨0, fun _ => ()⟩
    have h3 : 0 < eatN W c z a j ⟨0, fun _ => ()⟩ := h.pos j ⟨0, fun _ => ()⟩
    rw [h1] at h2
    exact pos_of_mul_pos_left h2 h3.le
  have hratio : ∀ n, eatN W c z a i n / eatN W c z a j n = θ := fun n => by
    rw [hprop n]
    exact mul_div_cancel_right₀ θ (show 0 < eatN W c z a j n from h.pos j n).ne'
  have h1 := ratio_step b ho h hk hσ hi hj ⟨0, fun _ => ()⟩
  rw [hratio, hratio] at h1
  have h2 : (0:ℝ) < θ ^ W.σ i := Real.rpow_pos_of_pos hθ _
  have h3 : W.P.β i / W.P.β j = 1 := by
    have h4 : θ ^ W.σ i * (W.P.β i / W.P.β j) = θ ^ W.σ i * 1 := by
      rw [mul_one, mul_comm (θ ^ W.σ i) (W.P.β i / W.P.β j), ← h1]
    exact mul_left_cancel₀ h2.ne' h4
  exact (div_eq_one_iff_eq (b.reg.β_pos j).ne').1 h3

/-- **The floor cannot be dropped (NEGATIVE, for the margin equations).**
Two paths at one return, curvature `2`, patiences `24 / 25` and `2 / 3`.
The more patient eats `1` at every date, the less patient `(5 / 6) ^ t`.
Both meet the margin equation at every date, and the ratio of what they
eat passes every bound. So `no_two_holders` needs its floor, or its top.
These are paths meeting the equations, not an outcome of the core. -/
theorem drift_witness :
    ∃ ci cj : ℕ → ℝ, ∃ βi βj r σ : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 0 < r ∧ 0 < σ ∧
      (∀ t, 0 < ci t) ∧ (∀ t, 0 < cj t) ∧
      (∀ t, ci t ^ (-σ) = βi * r * ci (t + 1) ^ (-σ)) ∧
      (∀ t, cj t ^ (-σ) = βj * r * cj (t + 1) ^ (-σ)) ∧
      ∀ M : ℝ, ∃ t, M < ci t / cj t := by
  refine ⟨fun _ => 1, fun t => (5 / 6 : ℝ) ^ t, 24 / 25, 2 / 3, 25 / 24, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => one_pos, fun t => pow_pos (by norm_num) t, fun t => ?_, fun t => ?_,
    fun M => ?_⟩
  · norm_num
  · have hx : (0:ℝ) < (5 / 6) ^ t := pow_pos (by norm_num) t
    show ((5 / 6 : ℝ) ^ t) ^ (-(2:ℝ))
      = 2 / 3 * (25 / 24) * ((5 / 6 : ℝ) ^ (t + 1)) ^ (-(2:ℝ))
    rw [pow_succ, show (-(2:ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.rpow_neg (mul_pos hx (by norm_num : (0:ℝ) < 5 / 6)).le, Real.rpow_natCast]
    field_simp [hx.ne']
    ring
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 6 / 5)
    refine ⟨t, ?_⟩
    have e : (6 / 5 : ℝ) ^ t = 1 / (5 / 6) ^ t := by
      rw [show (6 / 5 : ℝ) = (5 / 6)⁻¹ by norm_num, inv_pow, one_div]
    rw [← e]
    exact ht

end CoreUnlikePatience

#print axioms CoreUnlikePatience.euler_holder
#print axioms CoreUnlikePatience.ratio_step
#print axioms CoreUnlikePatience.no_two_holders
#print axioms CoreUnlikePatience.somebody_runs_out
#print axioms CoreUnlikePatience.proportion_forces_equal_patience
#print axioms CoreUnlikePatience.drift_witness
