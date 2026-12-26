/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreClaimsPrice
import CompleteLoopPatientOwner

/-!
# A patient owner in the market for claims: the condition cannot be dropped

Status: NEGATIVE (PROVED).

`CoreClaimsForever.claims_market` asks, for every household, that it works
or that `β (1-δ)^(1-σ) < 1`. The header there says the condition is not
shown to be needed. Here it is shown to be needed, by the same kind of
economy as `CompleteLoopPatientOwner.patient_owner_NEGATIVE`, with wear
nine tenths at each date instead of one half.

One worker and one owner who never works. Patience is `0.9`, curvature is
two, and nine tenths of capital wears out at each date, so for the owner
`β (1-δ)^(1-σ) = 9`. At each date the levy takes nearly all of the wage
with chance `1/4`, and nothing otherwise. Financing is always open.

Why the market for claims does not rescue the owner here. Along the dates
with no levy the worker fears the levy, so by `CoreClaimsPrice.save_le`
the worth of all claims leaving such a date is at least one: if it were
less, the worker would gain by buying more claims, because what claims
pay after a bad shock is at most a small number while the worker eats
nearly the whole wage now. What claims pay at the next date is the
dividend, at most `0.09`, plus what wear leaves of capital, one tenth of
the capital carried out. So the return on claims along those dates is at
most `0.27`, the owner's claims fall by that factor at each such date,
and what the owner eats there falls with them. The chance of those dates
falls only by a quarter, and patience is `0.9`, so every plan of the
owner is infinitely bad and none is best, as in
`CompleteLoopPatientOwner.finite_value`. There is no equilibrium of the
kind `claims_market` gives, in any band.

## Leak accounting

At a node of any supposed equilibrium, with capital `K`, output `Y`,
claims worth `v` leaving the node, and the numbers of `wear_numbers`:

- PAID: the dividend `Y/100` in what claims pay, and the worker's wage
  `(98/100 - fear) Y`, are paid out of output `Y`. The rest of what
  claims pay, `min v (K/10)`, is the worth of the capital wear leaves,
  paid by the buyers of claims. Compute rent and investment in compute
  are both zero: capacity stays at least `81` and demand at most `81`,
  so no rent is received and none is paid. The levy split is zero, so
  the levy falls on the wage through `fear`; there is no unnamed levy
  receipt. Work costs nothing in this economy.
- CANCELS: what the two households eat together is what claims pay,
  plus the worker's wage, minus `v` (`WearNums.eaten`): the worth of
  claims carried out cancels against what claims brought in pay.
  Capital carried out is `max v (K/10)`, never below the `K/10` wear
  leaves, so capital is never eaten to pay claims.
- NOWHERE: none. The owner's falling consumption is bounded by the
  return times the claims the owner brought in, with no unnamed
  receipt; the worker's bad-shock consumption is bounded by what
  claims pay plus the bad-shock wage. No terminal value is used.

## Limits
- The economy is made for the proof. Capital's share is one hundredth and
  nine tenths of capital wears out at each date. The numbers are not
  fitted.
- The condition is enough (`claims_market`) and it cannot be dropped in
  general. It is not shown to be necessary in every economy.
-/

namespace CoreClaimsPatient

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeRange CompleteLoopNodeRange CompleteLoopRationed
  CompleteLoopOneOutcome CompleteLoopPatientOwner CoreClaimsTree CoreClaimsBand
  CoreClaimsForever CoreClaimsPrice CrraGeneralSigma CompleteLoopRepairRisk
  CompleteLoopRepairInfinite CompleteLoopTreeRangeInfinite CompleteLoopTreeRangeWitness
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

/-! ## The economy -/

/-- The technology of `CompleteLoopPatientOwner.patP`, with nine tenths of
capital worn out at each date instead of one half. -/
noncomputable def wearP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { patP with δ := 9 / 10 }

theorem wearP_regular : Regular wearP where
  β_pos := fun i => by norm_num [wearP, patP]
  A_pos := by norm_num [wearP, patP]
  α_pos := by norm_num [wearP, patP]
  α_lt_one := by norm_num [wearP, patP]
  δ_le_one := by norm_num [wearP]
  K0_pos := by norm_num [wearP, patP]
  x0_pos := fun i => by norm_num [wearP, patP]
  x0_sum := by norm_num [wearP, patP, Fin.sum_univ_two]
  Lbar_pos := by norm_num [wearP, patP]
  γ_pos := by norm_num [wearP, patP]
  γ_lt_one := by norm_num [wearP, patP]
  unitCost_pos := by norm_num [wearP, patP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [wearP, patP]
  cap_pos := by norm_num [wearP, patP]

/-- One worker, and one owner who never works. The levy falls on wages only. -/
noncomputable def wearD : VData (Fin 2) (Fin 1) (Fin 1) where
  P := wearP
  x0 := fun _ => 1 / 2
  σ := fun _ => 2
  ℓ := ![1, 0]
  prod := fixedL wearP
  work := fun _ _ _ => 0
  dc := 0
  bc := 100
  tlo := 0
  thi := 0
  rule := VotingRulesOnMenu.majorityRule

theorem wearD_base : VoteBase wearD (97 / 100) where
  reg := wearP_regular
  mreg := fixedL_reg wearP_regular (by norm_num [wearP, patP])
  top := fixedL_top wearP_regular (by norm_num [wearP, patP])
  β_lt_one := fun _ => by norm_num [wearD, wearP, patP]
  σ_gt_one := fun _ => by norm_num [wearD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [wearD]
  ℓ_sum := by simp [wearD, Fin.sum_univ_two]
  δ_pos := by norm_num [wearD, wearP]
  δ_lt_one := by norm_num [wearD, wearP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := le_rfl
  thi_le_one := zero_le_one
  cap_ok := by show 0 * (97 / 100 : ℝ) < wearP.α; norm_num [wearP, patP]
  wage_ok := by
    show (1 - 0) * (97 / 100 : ℝ) < 1 - wearP.α - wearP.γ
    norm_num [wearP, patP]
  x0_nonneg := fun _ => by norm_num [wearD]
  x0_sum := by simp [wearD]
  able := fun _ => Or.inr (by norm_num [wearD])
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 2, (0 : ℝ) = (1 - wearP.α - wearP.γ - (1 - wearP.α - wearP.γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := zero_lt_one
  bc_pos := by norm_num [wearD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- **The economy of the counterexample.** Financing is always open. The bad
shock has chance `1/4` after every history, as in
`CompleteLoopPatientOwner.patW`. -/
noncomputable def wearW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { wearD with
    lam := fun n => fear (ihl n)
    kap := fun _ => 1
    pr := fun n => histProb cutP (ihl n) }

instance : wearW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wearW_ok : InfOK wearW (97 / 100) 0 where
  lam_nonneg := fun _ => (fear_range _).1
  lam_le := fun _ => (fear_range _).2
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [wearW]
  pr_pos := fun n => (histProb_pos_iff (fun h s => by cases s <;> norm_num [cutP]) _).2
    (reach_all (fun h s => by cases s <;> norm_num [cutP]) _)
  pr_root := fun h => by simp [wearW, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb cutP (ihl (ich n s)) = histProb cutP (ihl n)
    simp only [ihl_ich]; exact histProb_sum (fun _ => by norm_num [cutP]) _

/-- The one condition that fails, for the owner. -/
theorem wear_eq9 : wearW.P.β 1 * (1 - wearW.P.δ) ^ (1 - wearW.σ 1) = 9 := by
  show (9 / 10 : ℝ) * (1 - 9 / 10) ^ ((1 : ℝ) - 2) = 9
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

theorem wear_fails : ¬ (0 < wearW.ℓ 1 ∨ wearW.P.β 1 * (1 - wearW.P.δ) ^ (1 - wearW.σ 1) < 1) := by
  have e1 : wearW.ℓ 1 = 0 := rfl
  have e2 : wearW.P.β 1 = 9 / 10 := rfl
  have e3 : wearW.P.δ = 9 / 10 := rfl
  have e4 : wearW.σ 1 = 2 := rfl
  rw [e1, e2, e3, e4, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-! ## Output and claims brought in -/

theorem outY_wear (K : ℝ) : outY wearP K = outY patP K := rfl

theorem outY_wear_eq {K : ℝ} (hK : 0 < K) : outY wearP K = T1 * K ^ (1 / 99 : ℝ) := by
  have h2 : outY patP K = T1 * K ^ (1 / 99 : ℝ) := by
    unfold T1
    rw [CompleteLoopJoins.outY_power patP_regular hK,
      CompleteLoopJoins.outY_power patP_regular one_pos, Real.one_rpow, mul_one]
    congr 1
    unfold CompleteLoopJoins.theta
    norm_num [patP]
  rw [outY_wear]; exact h2

theorem outY_wear_le_nine {K : ℝ} (hK : 0 < K) (hK18 : K ≤ 18) : outY wearP K ≤ 9 := by
  have h18 : outY wearP 18 ≤ 9 := by
    rw [outY_wear_eq (by norm_num), T1_eq,
      ← Real.rpow_le_rpow_iff (z := 99) (by positivity) (by norm_num) (by norm_num),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (outY_mono wearP_regular hK hK18).trans h18

theorem outY_wear_ge_eight {K : ℝ} (hK : 1 ≤ K) : 8 ≤ outY wearP K := by
  have h1 : outY wearP 1 = T1 := by
    rw [outY_wear_eq one_pos, Real.one_rpow, mul_one]
  exact T1_range.1.trans (h1.ge.trans (outY_mono wearP_regular one_pos hK))

theorem outY_wear_ge_four {K : ℝ} (hK : 1 / 10 ≤ K) : 4 ≤ outY wearP K := by
  have hK0 : 0 < K := by linarith
  rw [outY_wear_eq hK0]
  have h1 : (1 / 2 : ℝ) ≤ K ^ (1 / 99 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hK (by norm_num))
    have hpow : (1 / 2 : ℝ) ^ 99 ≤ 1 / 10 := by norm_num
    calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ 99) ^ ((99 : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (1 / 10 : ℝ) ^ ((99 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = (1 / 10 : ℝ) ^ (1 / 99 : ℝ) := by norm_num
  nlinarith [T1_range.1, Real.rpow_pos_of_pos hK0 (1 / 99 : ℝ)]

section Alloc

variable {c : ℝ} {z : Plan (IHist Bool)} {v : IHist Bool → ℝ} {a : Fin 2 → IHist Bool → ℝ}

theorem ain_houseM_root (j : Fin 2) (p : IHist Bool → ℝ) {n : IHist Bool}
    (hn : (itree Bool).par n = none) : ain (houseM wearW c) j p n = 1 / 2 := by
  unfold ain
  rw [show (houseM wearW c).tr.par n = none from hn]
  show (1 / 2 : ℝ) * 1 = 1 / 2
  norm_num

theorem ain_houseM_child (j : Fin 2) (p : IHist Bool → ℝ) (n : IHist Bool) (s : Bool) :
    ain (houseM wearW c) j p (ich n s) = p n := by
  unfold ain
  rw [show (houseM wearW c).tr.par (ich n s) = some n from ipar_ich n s]

theorem ain_houseM_pos (hA : AllocF wearW c z v a) (j : Fin 2) (n : IHist Bool) :
    0 < ain (houseM wearW c) j (a j) n ∨ j = 0 := by
  rcases hq : (itree Bool).par n with _ | m
  · left; rw [ain_houseM_root j _ hq]; norm_num
  · obtain ⟨s, rfl⟩ := ich_of_par hq
    rw [ain_houseM_child]
    by_cases hj : j = 1
    · left
      subst hj
      have hpos := hA.pos 1 (ich m true)
      unfold cN at hpos
      rw [ain_houseM_child] at hpos
      have hy : yM wearW c z v 1 (ich m true) = 0 := by
        unfold yM numsM
        show (0 : ℝ) * wgN (wearW.full c) plain z (ich m true) = 0
        ring
      rw [hy] at hpos
      have ha := (hA.limits 1 (ich m true)).1
      have hpar := (hA.limits 1 m).1
      by_contra hle
      push Not at hle
      have : a 1 m = 0 := le_antisymm hle hpar
      rw [this] at hpos
      simp at hpos
      linarith
    · right
      fin_cases j
      · rfl
      · exact absurd rfl hj

theorem owner_hold (hA : AllocF wearW c z v a) (n : IHist Bool) : 0 < a 1 n := by
  have hpos := hA.pos 1 (ich n false)
  unfold cN at hpos
  rw [ain_houseM_child] at hpos
  have hy : yM wearW c z v 1 (ich n false) = 0 := by
    unfold yM numsM
    show (0 : ℝ) * wgN (wearW.full c) plain z (ich n false) = 0
    ring
  rw [hy] at hpos
  have ha := (hA.limits 1 (ich n false)).1
  have hpar := (hA.limits 1 n).1
  by_contra hle
  push Not at hle
  have : a 1 n = 0 := le_antisymm hle hpar
  rw [this] at hpos
  simp at hpos
  linarith

theorem yM_one (n : IHist Bool) : yM wearW c z v 1 n = 0 := by
  unfold yM numsM
  show (0 : ℝ) * wgN (wearW.full c) plain z n = 0
  ring

theorem v_pos (hA : AllocF wearW c z v a) (n : IHist Bool) : 0 < v n := by
  rw [hA.clear n, Fin.sum_univ_two]
  have h0 := (hA.limits 0 n).1
  have h1 := owner_hold hA n
  linarith

theorem ain_one_pos (hA : AllocF wearW c z v a) (n : IHist Bool) :
    0 < ain (houseM wearW c) 1 (a 1) n := by
  rcases ain_houseM_pos hA 1 n with h | h
  · exact h
  · norm_num at h

theorem rM_pos (hA : AllocF wearW c z v a) (n : IHist Bool) : 0 < rM wearW c z v n := by
  have hpos := hA.pos 1 n
  unfold cN at hpos
  rw [yM_one] at hpos
  have ha := (hA.limits 1 n).1
  have hain := ain_one_pos hA n
  have hprod : 0 < rM wearW c z v n * ain (houseM wearW c) 1 (a 1) n := by linarith
  exact pos_of_mul_pos_left hprod hain.le

theorem vIn_pos_wear (hA : AllocF wearW c z v a) (n : IHist Bool) :
    0 < vIn (wearW.full c) plain v n := by
  unfold vIn
  rcases hq : (wearW.full c).tr.par n with _ | m
  · show 0 < (1 : ℝ)
    norm_num
  · show 0 < plain m (v m)
    unfold plain
    exact v_pos hA m

theorem pay_pos (hA : AllocF wearW c z v a) (n : IHist Bool) :
    0 < payN (wearW.full c) plain plain z v n := by
  have hr := rM_pos hA n
  have hv := vIn_pos_wear hA n
  unfold rM numsM at hr
  exact (div_pos_iff_of_pos_right hv).mp hr

theorem ain_sum (hA : AllocF wearW c z v a) (n : IHist Bool) :
    ain (houseM wearW c) 0 (a 0) n + ain (houseM wearW c) 1 (a 1) n
      = vIn (wearW.full c) plain v n := by
  rcases hq : (itree Bool).par n with _ | m
  · rw [ain_houseM_root 0 _ hq, ain_houseM_root 1 _ hq]
    unfold vIn
    rw [show (wearW.full c).tr.par n = none from hq]
    show (1 : ℝ) / 2 + 1 / 2 = 1
    norm_num
  · obtain ⟨s, rfl⟩ := ich_of_par hq
    rw [ain_houseM_child, ain_houseM_child]
    unfold vIn
    rw [show (wearW.full c).tr.par (ich m s) = some m from ipar_ich m s]
    show a 0 m + a 1 m = plain m (v m)
    unfold plain
    rw [hA.clear m, Fin.sum_univ_two]

end Alloc

/-! ## The numbers at a node -/

/-- Capital at a node of the counterexample. -/
noncomputable def wearK (c : ℝ) (z : Plan (IHist Bool)) (n : IHist Bool) : ℝ :=
  kN (wearW.full c) plain z n

/-- Capacity at a node of the counterexample. -/
noncomputable def wearCap (c : ℝ) (z : Plan (IHist Bool)) (n : IHist Bool) : ℝ :=
  cap (wearW.full c) z n

section Numbers

variable {c : ℝ} {z : Plan (IHist Bool)} {v : IHist Bool → ℝ} {a : Fin 2 → IHist Bool → ℝ}

/-- The laws at a node, at the numbers of the counterexample. Compute is
never short there, so there is no rent and no investment in compute. -/
structure WearNums (c : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ)
    (a : Fin 2 → IHist Bool → ℝ) (n : IHist Bool) : Prop where
  Kpos : 0 < wearK c z n
  Kle : wearK c z n ≤ 18
  capge : 81 ≤ wearCap c z n
  Yeq : yN (wearW.full c) plain z n = outY wearP (wearK c z n)
  payeq : payN (wearW.full c) plain plain z v n
    = 1 / 100 * outY wearP (wearK c z n) + min (v n) (1 / 10 * wearK c z n)
  wage0 : yM wearW c z v 0 n
    = (98 / 100 - fear (ihl n)) * outY wearP (wearK c z n)
  clear : v n = a 0 n + a 1 n
  capital : z n 0 = max (v n) (1 / 10 * wearK c z n)
  buildcap : z n 1 = wearCap c z n
  eaten : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n
      + cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) n
    = payN (wearW.full c) plain plain z v n + yM wearW c z v 0 n - v n

theorem wear_numbers (hA : AllocF wearW c z v a) (hc : c ≤ 81) {n : IHist Bool}
    (hK : 0 < wearK c z n) (hK18 : wearK c z n ≤ 18) (hcap : 81 ≤ wearCap c z n) :
    WearNums c z v a n := by
  have hC : 0 < wearCap c z n := by linarith
  have hD18 : wearW.prod.D 18 ≤ 81 := by
    have h1 := CompleteLoopComputeRent.share_demand wearP_regular (show (0 : ℝ) < 18 by norm_num)
    have huc : uc wearP = 1 / 100 := by
      simp [uc, wearP, patP, JointComputeFactorChoice.unitCost]
    have hγ : wearP.γ = 1 / 100 := rfl
    rw [huc, hγ] at h1
    have h2 : computeAt wearP 18 = outY wearP 18 := by linarith [h1]
    have h3 : wearW.prod.D 18 = computeAt wearP 18 := rfl
    rw [h3, h2]
    exact (outY_wear_le_nine (by norm_num) le_rfl).trans (by norm_num)
  have hDle : wearW.prod.D (wearK c z n) ≤ wearCap c z n :=
    (wearD_base.mreg.D_mono hK hK18).trans (hD18.trans hcap)
  have hrn : rnN (wearW.full c) plain z n = 0 := by
    unfold rnN
    refine le_antisymm ?_ (wearD_base.mreg.rn_nonneg hC hK)
    by_contra hlt
    push Not at hlt
    have h1 := (wearD_base.mreg.rn_pos_iff hC hK).mp hlt
    have h2 : wearD.prod.D (wearK c z n) = wearW.prod.D (wearK c z n) := rfl
    linarith
  have hbase : baseN (wearW.full c) z n = 0 := by
    unfold baseN
    show 100 * max 0 (c - (1 - 0) * wearCap c z n) = 0
    rw [max_eq_left (by linarith : c - (1 - 0) * wearCap c z n ≤ 0), mul_zero]
  have htop : topN (wearW.full c) plain z n = 0 := by
    unfold topN
    rw [hrn]
    refine min_eq_left ?_
    show 0 ≤ 100 * max 0 (wearW.prod.D (plain n (z n 0)) - (1 - 0) * wearCap c z n)
    positivity
  have hiN : iN (wearW.full c) plain z n = 0 := by
    unfold iN spN
    rw [ite_eq_left (inner_full n), hbase, htop]
    ring
  have hY : yN (wearW.full c) plain z n = outY wearP (wearK c z n) := by
    unfold yN wearK wearCap at *
    refine le_antisymm (wearD_base.mreg.Y_le_top hC hK) ?_
    refine (wearD_base.top.full hK).trans ?_
    exact wearD_base.mreg.Y_mono (wearD_base.mreg.D_pos hK) hDle hK le_rfl
  have hτ : z n 2 = 0 := by
    have h1 := hA.split_mem n
    norm_num [wearW, wearD] at h1
    exact h1
  have hold : oldN (wearW.full c) plain plain z v n
      = min (v n) (1 / 10 * wearK c z n) := by
    unfold oldN restN wearK
    rw [ite_eq_left (inner_full n),
      ite_eq_right (by show ¬(1 : ℝ) = 0; norm_num : (wearW.full c).kap n ≠ 0)]
    show min (v n) ((1 - 9 / 10) * wearK c z n) = min (v n) (1 / 10 * wearK c z n)
    norm_num
  have hpay : payN (wearW.full c) plain plain z v n
      = 1 / 100 * outY wearP (wearK c z n) + min (v n) (1 / 10 * wearK c z n) := by
    unfold payN
    rw [hrn, hiN, hold, hY, hτ]
    show (1 / 100 - 0 * fear (ihl n)) * outY wearP (wearK c z n) + (0 - 0)
        + min (v n) (1 / 10 * wearK c z n)
      = 1 / 100 * outY wearP (wearK c z n) + min (v n) (1 / 10 * wearK c z n)
    ring
  have hwage : yM wearW c z v 0 n
      = (98 / 100 - fear (ihl n)) * outY wearP (wearK c z n) := by
    unfold yM numsM wgN
    dsimp only
    rw [hY, hτ]
    show 1 * ((1 - 1 / 100 - 1 / 100 - (1 - 0) * fear (ihl n)) * outY wearP (wearK c z n))
      = (98 / 100 - fear (ihl n)) * outY wearP (wearK c z n)
    ring
  have hclear : v n = a 0 n + a 1 n := by
    rw [hA.clear n, Fin.sum_univ_two]
  have hcapital : z n 0 = max (v n) (1 / 10 * wearK c z n) := by
    rw [hA.capital n]
    unfold nextK restN wearK
    rw [ite_eq_right (by show ¬(1 : ℝ) = 0; norm_num : (wearW.full c).kap n ≠ 0)]
    show max (v n) ((1 - 9 / 10) * wearK c z n) = max (v n) (1 / 10 * wearK c z n)
    norm_num
  have hbuild : z n 1 = wearCap c z n := by
    rw [hA.build n]
    unfold capOut wearCap
    rw [ite_eq_left (inner_full n), hiN]
    show (1 - 0) * wearCap c z n + 0 / 100 = wearCap c z n
    ring
  have heaten : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n
        + cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) n
      = payN (wearW.full c) plain plain z v n + yM wearW c z v 0 n - v n := by
    unfold cN
    rw [yM_one]
    have hain := ain_sum hA n
    have hv := vIn_pos_wear hA n
    have hr : rM wearW c z v n
        = payN (wearW.full c) plain plain z v n / vIn (wearW.full c) plain v n := rfl
    have hprod : rM wearW c z v n * ain (houseM wearW c) 0 (a 0) n
        + rM wearW c z v n * ain (houseM wearW c) 1 (a 1) n
        = payN (wearW.full c) plain plain z v n := by
      rw [hr, ← mul_add, hain, div_mul_cancel₀ _ hv.ne']
    linarith [hprod, hclear]
  exact ⟨hK, hK18, hcap, hY, hpay, hwage, hclear, hcapital, hbuild, heaten⟩

/-- Capital and capacity stay in bounds at every node. -/
theorem wear_bounds (hA : AllocF wearW c z v a) (hc : c ≤ 81) (n : IHist Bool) :
    0 < wearK c z n ∧ wearK c z n ≤ 18 ∧ 81 ≤ wearCap c z n := by
  refine (itree Bool).induction
    (fun n => 0 < wearK c z n ∧ wearK c z n ≤ 18 ∧ 81 ≤ wearCap c z n)
    (fun n hn => ?_) (fun n m hn ih => ?_) n
  · have hK : wearK c z n = 1 := by
      unfold wearK kN
      rw [show (wearW.full c).tr.par n = none from hn]
      show (1 : ℝ) = 1
      norm_num
    have hC : wearCap c z n = 81 := by
      unfold wearCap cap
      rw [show (wearW.full c).tr.par n = none from hn]
      show capTot wearP = 81
      norm_num [capTot, wearP, patP]
    rw [hK, hC]
    norm_num
  · obtain ⟨hK, hK18, hcap⟩ := ih
    have hN := wear_numbers hA hc hK hK18 hcap
    have hY9 : outY wearP (wearK c z m) ≤ 9 := outY_wear_le_nine hK hK18
    have hY0 : 0 < outY wearP (wearK c z m) := outY_pos wearP_regular hK
    have hpay : payN (wearW.full c) plain plain z v m ≤ 189 / 100 := by
      rw [hN.payeq]
      have h1 : min (v m) (1 / 10 * wearK c z m) ≤ 18 / 10 :=
        (min_le_right _ _).trans (by linarith)
      linarith
    have hwage : yM wearW c z v 0 m ≤ 882 / 100 := by
      rw [hN.wage0]
      have hf := fear_range (ihl m)
      nlinarith [hf.1, hY9, hY0]
    have hsum : 0 < cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) m
        + cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) m :=
      add_pos (hA.pos 0 m) (hA.pos 1 m)
    rw [hN.eaten] at hsum
    have hv11 : v m ≤ 11 := by linarith
    have hz0 : z m 0 ≤ 11 := by
      rw [hN.capital]
      refine max_le hv11 (by linarith)
    have hz0pos : 0 < z m 0 := by
      rw [hN.capital]
      exact lt_of_lt_of_le (v_pos hA m) (le_max_left _ _)
    have hKn : wearK c z n = z m 0 := by
      unfold wearK kN
      rw [show (wearW.full c).tr.par n = some m from hn]
      rfl
    have hCn : wearCap c z n = wearCap c z m := by
      unfold wearCap cap
      rw [show (wearW.full c).tr.par n = some m from hn]
      exact hN.buildcap
    rw [hKn, hCn]
    exact ⟨hz0pos, by linarith, hcap⟩

end Numbers

/-! ## Along the dates with no levy -/

section Path

variable {c : ℝ} {z : Plan (IHist Bool)} {v : IHist Bool → ℝ} {a : Fin 2 → IHist Bool → ℝ}

theorem ain_zero_nonneg (hA : AllocF wearW c z v a) (n : IHist Bool) :
    0 ≤ ain (houseM wearW c) 0 (a 0) n := by
  rcases hq : (itree Bool).par n with _ | m
  · rw [ain_houseM_root 0 _ hq]; norm_num
  · obtain ⟨s, rfl⟩ := ich_of_par hq
    rw [ain_houseM_child]
    exact (hA.limits 0 m).1

/-- At a date with no levy and capital at least one, all claims together are
worth at least one. Otherwise the worker gains by buying more claims:
`CoreClaimsPrice.save_le` at the worker, read at the bad shock. -/
theorem v_ge_one (hA : AllocF wearW c z v a) (hc : c ≤ 81) {n : IHist Bool}
    (hK1 : 1 ≤ wearK c z n) (hf : fear (ihl n) = 0) : 1 ≤ v n := by
  obtain ⟨hK, hK18, hcap⟩ := wear_bounds hA hc n
  have hN := wear_numbers hA hc hK hK18 hcap
  obtain ⟨hKb, hKb18, hcapb⟩ := wear_bounds hA hc (ich n true)
  have hNb := wear_numbers hA hc hKb hKb18 hcapb
  by_contra hv1
  push Not at hv1
  have hv0 : 0 < v n := v_pos hA n
  have hY8 : 8 ≤ outY wearP (wearK c z n) := outY_wear_ge_eight hK1
  have hY9 : outY wearP (wearK c z n) ≤ 9 := outY_wear_le_nine hK hK18
  have hYb9 : outY wearP (wearK c z (ich n true)) ≤ 9 := outY_wear_le_nine hKb hKb18
  have hKbge : 1 / 10 ≤ wearK c z (ich n true) := by
    have h1 : wearK c z (ich n true) = z n 0 := by
      unfold wearK kN
      rw [show (wearW.full c).tr.par (ich n true) = some n from ipar_ich n true]
      rfl
    rw [h1, hN.capital]
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hYb4 : 4 ≤ outY wearP (wearK c z (ich n true)) := outY_wear_ge_four hKbge
  -- what the worker eats now, and after a bad shock
  have hc0 : 684 / 100 < cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n := by
    unfold cN
    have hr := (rM_pos hA n).le
    have hain := ain_zero_nonneg hA n
    have hwage : 784 / 100 ≤ yM wearW c z v 0 n := by
      rw [hN.wage0, hf]
      nlinarith [hY8]
    have ha0 : a 0 n ≤ v n := by
      rw [hN.clear]
      have h1 := owner_hold hA n
      linarith
    nlinarith [mul_nonneg hr hain, hwage, ha0, hv1]
  have hpayb_le : payN (wearW.full c) plain plain z v (ich n true) ≤ 27 / 100 := by
    rw [hNb.payeq]
    have h1 : min (v (ich n true)) (1 / 10 * wearK c z (ich n true)) ≤ 18 / 100 := by
      refine (min_le_right _ _).trans ?_
      have h2 : wearK c z (ich n true) = z n 0 := by
        unfold wearK kN
        rw [show (wearW.full c).tr.par (ich n true) = some n from ipar_ich n true]
        rfl
      rw [h2, hN.capital]
      have h3 : max (v n) (1 / 10 * wearK c z n) ≤ 18 / 10 :=
        max_le (by linarith) (by linarith)
      linarith
    linarith
  have hpayb_ge : 4 / 100 < payN (wearW.full c) plain plain z v (ich n true) := by
    rw [hNb.payeq]
    have h1 : 0 < min (v (ich n true)) (1 / 10 * wearK c z (ich n true)) :=
      lt_min (v_pos hA _) (by linarith [hKb])
    linarith
  have hcbad : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true)
      ≤ 36 / 100 := by
    unfold cN
    rw [ain_houseM_child]
    have hwage : yM wearW c z v 0 (ich n true) ≤ 9 / 100 := by
      rw [hNb.wage0]
      have hfear : fear (ihl (ich n true)) = 97 / 100 := by
        rw [ihl_ich]
        rfl
      rw [hfear]
      nlinarith [hYb9, outY_pos wearP_regular hKb]
    have ha0 : a 0 n ≤ v n := by
      rw [hN.clear]
      have h1 := owner_hold hA n
      linarith
    have hrpay : rM wearW c z v (ich n true) * a 0 n ≤ 27 / 100 := by
      have hr : rM wearW c z v (ich n true)
          = payN (wearW.full c) plain plain z v (ich n true) / v n := by
        unfold rM numsM vIn
        dsimp only
        rw [show (wearW.full c).tr.par (ich n true) = some n from ipar_ich n true]
        rfl
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ hv0]
      nlinarith [hpayb_le, ha0, pay_pos hA (ich n true), hv0, hv1,
        (hA.limits 0 n).1]
    have ha := (hA.limits 0 (ich n true)).1
    linarith
  have hcbad0 : 0 < cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true) :=
    hA.pos 0 _
  have hrbad : 4 / 100 < rM wearW c z v (ich n true) := by
    have hr : rM wearW c z v (ich n true)
        = payN (wearW.full c) plain plain z v (ich n true) / v n := by
      unfold rM numsM vIn
      dsimp only
      rw [show (wearW.full c).tr.par (ich n true) = some n from ipar_ich n true]
      rfl
    rw [hr, lt_div_iff₀ hv0]
    nlinarith [hpayb_ge, hv1, pay_pos hA (ich n true)]
  -- the worker's slope at buying more claims
  have hsave := save_le hA (W := wearW) (c := c) (z := z) (v := v) (a := a)
    (fun j => by norm_num [wearW, wearD])
    (fun j => by norm_num [wearW, wearD, wearP, patP]) 0 n
  rw [Fintype.sum_bool] at hsave
  have hpr : 0 < wearW.pr n := wearW_ok.pr_pos n
  have hprtrue : wearW.pr (ich n true) = wearW.pr n / 4 := by
    show histProb cutP (ihl (ich n true)) = histProb cutP (ihl n) / 4
    rw [ihl_ich]
    show cutP (ihl n) true * histProb cutP (ihl n) = _
    norm_num [cutP]
    ring
  have hterm0 : 0 ≤ wearW.P.β 0 * wearW.pr (ich n false)
      * (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n false)
          ^ (-wearW.σ 0) * rM wearW c z v (ich n false)) := by
    refine mul_nonneg (mul_nonneg ?_ (wearW_ok.pr_pos _).le) ?_
    · norm_num [wearW, wearD, wearP, patP]
    · exact mul_nonneg (Real.rpow_nonneg (hA.pos 0 _).le _) (rM_pos hA _).le
  have hbad := le_trans (le_add_of_nonneg_right hterm0) hsave
  have hβ : wearW.P.β 0 = 9 / 10 := rfl
  have hσ : wearW.σ 0 = 2 := rfl
  rw [hβ, hσ, hprtrue] at hbad
  have hcbad2 : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true)
        ^ (-(2 : ℝ))
      = (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hcbad0.le, Real.rpow_two]
  have hc02 : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n ^ (-(2 : ℝ))
      = (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n ^ 2)⁻¹ := by
    rw [Real.rpow_neg (hA.pos 0 n).le, Real.rpow_two]
  rw [hcbad2, hc02] at hbad
  have hL : (69 : ℝ) / 1000
      ≤ 9 / 10 * (wearW.pr n / 4)
        * ((cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true) ^ 2)⁻¹
          * rM wearW c z v (ich n true)) / wearW.pr n := by
    rw [le_div_iff₀ hpr]
    have h2 : (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true) ^ 2)⁻¹
        ≥ ((36 / 100 : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hcbad0 2) (pow_le_pow_left₀ hcbad0.le hcbad 2)
    have h3 : ((36 / 100 : ℝ) ^ 2)⁻¹ * (4 / 100)
        ≤ (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) (ich n true) ^ 2)⁻¹
          * rM wearW c z v (ich n true) :=
      mul_le_mul h2 hrbad.le (by norm_num) (inv_nonneg.mpr (by positivity))
    have h4 : (69 / 1000 : ℝ)
        ≤ 9 / 10 * (1 / 4) * (((36 / 100 : ℝ) ^ 2)⁻¹ * (4 / 100)) := by norm_num
    nlinarith [h3, h4, hpr, mul_le_mul_of_nonneg_left h3 hpr.le]
  have hR : wearW.pr n
        * (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n ^ 2)⁻¹
        / wearW.pr n ≤ 22 / 1000 := by
    rw [mul_div_cancel_left₀ _ hpr.ne']
    rw [inv_le_iff_one_le_mul₀ (pow_pos (hA.pos 0 n) 2)]
    nlinarith [hc0, hA.pos 0 n]
  have hbad' := (div_le_div_of_nonneg_right hbad hpr.le)
  linarith [hL, hR, hbad']

/-- Capital and the worth of claims stay at least one along the dates with
no levy. -/
theorem wear_path (hA : AllocF wearW c z v a) (hc : c ≤ 81) (t : ℕ) :
    1 ≤ wearK c z (again false t) ∧ 1 ≤ v (again false t) := by
  induction t with
  | zero =>
    have hK : wearK c z (again false 0) = 1 := by
      rfl
    refine ⟨by rw [hK], v_ge_one hA hc (by rw [hK]) ?_⟩
    show fear (ihl (again false 0)) = 0
    rw [ihl_again]
    rfl
  | succ t ih =>
    obtain ⟨hK1, hv1⟩ := ih
    obtain ⟨hK, hK18, hcap⟩ := wear_bounds hA hc (again false t)
    have hN := wear_numbers hA hc hK hK18 hcap
    have hKchild : 1 ≤ wearK c z (again false (t + 1)) := by
      show 1 ≤ wearK c z (ich (again false t) false)
      have h1 : wearK c z (ich (again false t) false) = z (again false t) 0 := by
        unfold wearK kN
        rw [show (wearW.full c).tr.par (ich (again false t) false) = some (again false t)
          from ipar_ich _ _]
        rfl
      rw [h1, hN.capital]
      exact hv1.trans (le_max_left _ _)
    refine ⟨hKchild, v_ge_one hA hc hKchild ?_⟩
    show fear (ihl (again false (t + 1))) = 0
    rw [ihl_again]
    cases t <;> rfl

/-- The owner's claims, and what the owner eats, fall by a factor of at most
`27/100` at each date with no levy. -/
theorem wear_decay (hA : AllocF wearW c z v a) (hc : c ≤ 81) (t : ℕ) :
    a 1 (again false t) ≤ 10 * (27 / 100) ^ t
      ∧ cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) (again false t)
        ≤ 10 * (27 / 100) ^ t := by
  induction t with
  | zero =>
    obtain ⟨hK, hK18, hcap⟩ := wear_bounds hA hc (again false 0)
    have hN := wear_numbers hA hc hK hK18 hcap
    have hK1 : wearK c z (again false 0) = 1 := by
      rfl
    have hY9 : outY wearP (wearK c z (again false 0)) ≤ 9 :=
      outY_wear_le_nine hK hK18
    have hpay : payN (wearW.full c) plain plain z v (again false 0) ≤ 19 / 100 := by
      rw [hN.payeq, hK1]
      have h1 : min (v (again false 0)) (1 / 10 * (1 : ℝ)) ≤ 1 / 10 * 1 := min_le_right _ _
      rw [hK1] at hY9
      linarith
    have hwage : yM wearW c z v 0 (again false 0) ≤ 882 / 100 := by
      rw [hN.wage0]
      have hf : fear (ihl (again false 0)) = 0 := by
        rw [ihl_again]; rfl
      rw [hf]
      nlinarith [hY9, outY_pos wearP_regular hK]
    have hsum := hN.eaten
    have hc0 := (hA.pos 0 (again false 0)).le
    have hc1 := (hA.pos 1 (again false 0)).le
    have hv0 := (v_pos hA (again false 0)).le
    have ha1 : a 1 (again false 0) ≤ v (again false 0) := by
      rw [hN.clear]
      have h1 := (hA.limits 0 (again false 0)).1
      linarith
    constructor <;> simp only [pow_zero, mul_one] <;> linarith
  | succ t ih =>
    obtain ⟨ha_t, -⟩ := ih
    set n := again false t with hn
    obtain ⟨hK1, hv1⟩ := wear_path hA hc t
    obtain ⟨hK, hK18, hcap⟩ := wear_bounds hA hc n
    have hN := wear_numbers hA hc hK hK18 hcap
    obtain ⟨hKb, hKb18, hcapb⟩ := wear_bounds hA hc (ich n false)
    have hNb := wear_numbers hA hc hKb hKb18 hcapb
    have hYb9 : outY wearP (wearK c z (ich n false)) ≤ 9 :=
      outY_wear_le_nine hKb hKb18
    have hKchild : wearK c z (ich n false) = max (v n) (1 / 10 * wearK c z n) := by
      have h1 : wearK c z (ich n false) = z n 0 := by
        unfold wearK kN
        rw [show (wearW.full c).tr.par (ich n false) = some n from ipar_ich n false]
        rfl
      rw [h1, hN.capital]
    have hr_le : rM wearW c z v (ich n false) ≤ 27 / 100 := by
      have hr : rM wearW c z v (ich n false)
          = payN (wearW.full c) plain plain z v (ich n false) / v n := by
        unfold rM numsM vIn
        dsimp only
        rw [show (wearW.full c).tr.par (ich n false) = some n from ipar_ich n false]
        rfl
      rw [hr, div_le_iff₀ (v_pos hA n)]
      rw [hNb.payeq]
      have h1 : min (v (ich n false)) (1 / 10 * wearK c z (ich n false))
          ≤ 1 / 10 * max (v n) (1 / 10 * wearK c z n) := by
        refine (min_le_right _ _).trans ?_
        rw [hKchild]
      have h2 : 9 / 100 + 1 / 10 * max (v n) (1 / 10 * wearK c z n)
          ≤ 27 / 100 * v n := by
        rcases le_total (v n) (1 / 10 * wearK c z n) with hle | hle
        · rw [max_eq_right hle]
          nlinarith [hv1, hK18]
        · rw [max_eq_left hle]
          nlinarith [hv1]
      linarith
    have hchild : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) (ich n false)
        = rM wearW c z v (ich n false) * a 1 n - a 1 (ich n false) := by
      unfold cN
      rw [ain_houseM_child, yM_one]
      ring
    have ha_pos : 0 < a 1 n := owner_hold hA n
    have hAchild : a 1 (ich n false) ≤ 27 / 100 * a 1 n := by
      have hcpos := (hA.pos 1 (ich n false)).le
      nlinarith [hchild, hr_le, ha_pos, hcpos, rM_pos hA (ich n false)]
    have hcchild : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) (ich n false)
        ≤ 27 / 100 * a 1 n := by
      have ha := (hA.limits 1 (ich n false)).1
      nlinarith [hchild, hr_le, ha_pos, ha, rM_pos hA (ich n false)]
    have hpow : (27 / 100 : ℝ) ^ (t + 1) = 27 / 100 * (27 / 100) ^ t := by
      rw [pow_succ]; ring
    constructor
    · show a 1 (ich n false) ≤ 10 * (27 / 100) ^ (t + 1)
      rw [hpow]
      nlinarith [hAchild, ha_t, ha_pos]
    · show cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) (ich n false)
          ≤ 10 * (27 / 100) ^ (t + 1)
      rw [hpow]
      nlinarith [hcchild, ha_t, ha_pos]

end Path

/-! ## The owner's best plan has finite value, and the contradiction -/

section Finite

variable {c : ℝ} {z : Plan (IHist Bool)} {v : IHist Bool → ℝ} {a : Fin 2 → IHist Bool → ℝ}

open Filter in
/-- The owner's best plan in the market for claims has finite value. The
plan that holds a fixed share more claims everywhere eats a fixed share
more at every date after the first, and half as much at the first date;
the best plan is at least as good, which bounds the value of the best
plan. The argument of `CompleteLoopPatientOwner.finite_value`, read in
the market for claims. -/
theorem wear_finite (hA : AllocF wearW c z v a) :
    ∃ B, ∀ᶠ N in atTop,
      dsum N (fun n => (houseM wearW c).π 1 n
        * cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) n ^ ((1 : ℝ) - 2)) ≤ B := by
  set E := houseM wearW c with hE
  set Rr := rM wearW c z v with hRr
  set Yy := yM wearW c z v with hYy
  set C := cN E Rr Yy 1 (a 1) with hC
  set σ := wearW.σ 1 with hσd
  have hσ : 1 < σ := by norm_num [hσd, wearW, wearD]
  have hs : 0 < σ - 1 := by linarith
  let r0 : IHist Bool := ⟨0, Fin.elim0⟩
  have hr0 : (itree Bool).par r0 = none := rfl
  have ha0 : 0 < a 1 r0 := owner_hold hA r0
  have hc0 : 0 < C r0 := hA.pos 1 r0
  have hy : ∀ n, Yy 1 n = 0 := fun n => yM_one n
  set η := C r0 / (2 * a 1 r0) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  set p : IHist Bool → ℝ := fun n => (1 + η) * a 1 n with hp
  have hroot : ∀ n : IHist Bool, (itree Bool).par n = none → n = r0 := fun n hn => by
    obtain ⟨t, g⟩ := n
    have ht : t = 0 := (itree Bool).rank_root _ hn
    subst ht
    exact congrArg _ (funext fun i => i.elim0)
  have c1 : cN E Rr Yy 1 p r0 = C r0 / 2 := by
    rw [hC]; unfold cN
    rw [ain_houseM_root 1 p hr0, ain_houseM_root 1 (a 1) hr0]
    have e : η * a 1 r0 = C r0 / 2 := by rw [hη]; field_simp
    show Rr r0 * (1 / 2) + Yy 1 r0 - (1 + η) * a 1 r0
        = (Rr r0 * (1 / 2) + Yy 1 r0 - a 1 r0) / 2
    have e2 : C r0 = Rr r0 * (1 / 2) + Yy 1 r0 - a 1 r0 := by
      rw [hC]; unfold cN; rw [ain_houseM_root 1 (a 1) hr0]
    linarith [e, e2]
  have c2 : ∀ n, n ≠ r0 → cN E Rr Yy 1 p n = (1 + η) * C n := fun n hn => by
    rcases hq : (itree Bool).par n with _ | m
    · exact absurd (hroot n hq) hn
    · obtain ⟨s, rfl⟩ := ich_of_par hq
      rw [hC]; unfold cN
      rw [ain_houseM_child, ain_houseM_child, hy]
      simp only [hp]
      show Rr (ich m s) * ((1 + η) * a 1 m) + 0 - (1 + η) * a 1 (ich m s)
          = (1 + η) * (Rr (ich m s) * a 1 m + 0 - a 1 (ich m s))
      ring
  have hpos : ∀ n, 0 < cN E Rr Yy 1 p n := fun n => by
    by_cases hn : n = r0
    · rw [hn, c1]; linarith
    · rw [c2 n hn]; exact mul_pos (by linarith) (hA.pos 1 n)
  have hlim : Limits E 1 p := fun n =>
    ⟨mul_nonneg (by linarith) (hA.limits 1 n).1,
      fun h0 => by
        have h1 : E.κ n = 1 := rfl
        rw [h1] at h0
        norm_num at h0⟩
  have hcr : ∀ x, crraUtility σ x = 1 / (σ - 1) - x ^ (1 - σ) / (σ - 1) := fun x => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  set θ := (1 + η) ^ (1 - σ) with hθ
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  set D := fun n => E.π 1 n * C n ^ (1 - σ) with hD
  set R := E.π 1 r0 * ((C r0 / 2) ^ (1 - σ) - θ * C r0 ^ (1 - σ)) with hR
  have hval : ∀ (f : IHist Bool → ℝ) (hf : ∀ n, 0 < cN E Rr Yy 1 f n) (N : ℕ),
      valN (atM wearW c z v (yM wearW c z v)) 0 1 f N
        = dsum N fun n => E.π 1 n * crraUtility σ (cN E Rr Yy 1 f n) := by
    intro f hf N
    refine dsum_congr fun n _ => ?_
    show E.π 1 n * crraE σ (cN E Rr Yy 1 f n) = _
    rw [crraE_eq (hf n)]
  refine ⟨(R + (σ - 1)) / (1 - θ), ?_⟩
  filter_upwards [hA.best 1 p hlim hpos 1 one_pos, eventually_gt_atTop 0] with N h1 hN
  rw [hval p hpos N, hval (a 1) (fun n => hA.pos 1 n) N] at h1
  rw [le_div_iff₀ (by linarith)]
  have hd := dsum_one (n := r0) hN (fun n => E.π 1 n
      * cN E Rr Yy 1 p n ^ (1 - σ) + -θ * D n) fun n hn => by
    show _ * cN E Rr Yy 1 p n ^ (1 - σ) + _ = 0
    rw [c2 n hn, Real.mul_rpow (by linarith) (hA.pos 1 n).le, hD]; ring
  rw [CompleteLoopTreeGain.dsum_add, dsum_cmul] at hd
  have e1 : ∀ q : IHist Bool → ℝ, dsum N (fun n => E.π 1 n * crraUtility σ (q n))
      = 1 / (σ - 1) * dsum N (fun n => E.π 1 n)
        + -(1 / (σ - 1)) * dsum N fun n => E.π 1 n * q n ^ (1 - σ) := fun q => by
    rw [← dsum_cmul, ← dsum_cmul, ← CompleteLoopTreeGain.dsum_add]
    exact dsum_congr fun n _ => by rw [hcr]; ring
  rw [e1, e1] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have e2 : (σ - 1) * (1 / (σ - 1)) = 1 := by field_simp
  set X := dsum N fun n => E.π 1 n * cN E Rr Yy 1 p n ^ (1 - σ)
  set Q := dsum N fun n => E.π 1 n
  have e3 : dsum N D ≤ X + (σ - 1) := by
    have e4 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * X) = Q - X := by
      linear_combination (Q - X) * e2
    have e5 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * dsum N D + 1)
        = Q - dsum N D + (σ - 1) := by
      linear_combination (Q - dsum N D) * e2
    have h3 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * X)
      ≤ (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * dsum N D + 1) := h2
    rw [e4, e5] at h3; linarith
  have e6 : X + -θ * dsum N D = R := by
    rw [hd, c1, hR, hD]; ring
  show dsum N (fun n => E.π 1 n * C n ^ (1 - 2 : ℝ)) * (1 - θ) ≤ R + (σ - 1)
  have hσ2 : σ = 2 := rfl
  rw [← hσ2]
  show dsum N D * (1 - θ) ≤ R + (σ - 1)
  linarith

end Finite

/-- **NEGATIVE (PROVED).** The condition in `CoreClaimsForever.claims_market`
that an owner who does no work meets `β (1-δ)^(1-σ) < 1` cannot be
dropped. In `wearW` the worker works and the owner does not, the owner's
number is `9`, every other hypothesis of `claims_market` holds, and no
tuple of the kind `claims_market` returns exists: no banded equilibrium
of the market for claims with the stated bands. -/
theorem claims_patient_NEGATIVE :
    VoteBase wearW.toVData (97 / 100)
      ∧ InfOK wearW (97 / 100) 0
      ∧ 0 < wearW.ℓ 0
      ∧ wearW.ℓ 1 = 0
      ∧ wearW.P.β 1 * (1 - wearW.P.δ) ^ (1 - wearW.σ 1) = 9
      ∧ ¬ ∃ m0 M v0 vt c ch, ∃ z : Plan (IHist Bool), ∃ v : IHist Bool → ℝ,
          ∃ a : Fin 2 → IHist Bool → ℝ,
          0 < m0 ∧ 0 < v0 ∧ 0 < c ∧ VoteEqF wearW c z v a
            ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
            ∧ (∀ n, v0 ≤ v n ∧ v n ≤ vt)
            ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch)
            ∧ VHypT (wearW.full c) (97 / 100) M ch (fun _ => m0)
            ∧ z ∈ ZBox (wearW.full c) (max vt M) ch := by
  refine ⟨wearD_base, wearW_ok, by norm_num [wearW, wearD], by norm_num [wearW, wearD],
    wear_eq9, ?_⟩
  rintro ⟨m0, M, v0, vt, c, ch, z, v, a, hm0, hv0, hc0, heq, hzband, hvband, hcband,
    hhyp, hbox⟩
  have hA : AllocF wearW c z v a := heq.toAllocF
  -- the capacity floor is at most the capacity there is
  have hc81 : c ≤ 81 := by
    have hroot : again false 0 = (⟨0, Fin.elim0⟩ : IHist Bool) := rfl
    have hfloor := hhyp.floor_rent (n := again false 0) (C := 81) (K := 1)
      (by
        show cFl (wearW.full c) (again false 0) ≤ 81
        unfold cFl
        rw [hroot]
        show capTot wearP ≤ 81
        norm_num [capTot, wearP, patP])
      (by
        have h1 := hhyp.le_ch
        show (81 : ℝ) ≤ ch
        norm_num [capTot, wearW, wearD, wearP, patP] at h1
        exact h1)
      (by
        show kFl (wearW.full c) (fun _ => m0) (again false 0) ≤ 1
        unfold kFl
        rw [hroot]
        show (1 : ℝ) ≤ 1
        exact le_rfl)
      (by
        have h1 := hhyp.K0_le
        show (1 : ℝ) ≤ M
        exact h1)
    have hrn : wearW.prod.rn 81 1 ≤ 0 := by
      show wearD.prod.rn 81 1 ≤ 0
      have hnn := wearD_base.mreg.rn_nonneg (show (0 : ℝ) < 81 by norm_num) one_pos
      refine (le_antisymm ?_ hnn).le
      by_contra hlt
      push Not at hlt
      have h1 := (wearD_base.mreg.rn_pos_iff (show (0 : ℝ) < 81 by norm_num) one_pos).mp hlt
      have hD1 : wearW.prod.D 1 ≤ 9 := by
        have h2 := CompleteLoopComputeRent.share_demand wearP_regular one_pos
        have huc : uc wearP = 1 / 100 := by
          simp [uc, wearP, patP, JointComputeFactorChoice.unitCost]
        have hγ : wearP.γ = 1 / 100 := rfl
        rw [huc, hγ] at h2
        have h3 : wearW.prod.D 1 = computeAt wearP 1 := rfl
        have h4 : computeAt wearP 1 = outY wearP 1 := by linarith [h2]
        rw [h3, h4]
        exact outY_wear_le_nine one_pos (by norm_num)
      have h5 : wearD.prod.D 1 = wearW.prod.D 1 := rfl
      linarith
    have hcl : (wearW.full c).cl (again false 0) = c := rfl
    have hbc : (wearW.full c).bc = 100 := rfl
    have hdc : (wearW.full c).dc = 0 := rfl
    rw [hcl, hbc, hdc] at hfloor
    have hrn' : (wearW.full c).prod.rn 81 1 ≤ 0 := hrn
    nlinarith [hfloor, hrn']
  -- finite value against the fall along the dates with no levy
  obtain ⟨B, hB⟩ := wear_finite hA
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (10 * (B + 1)) (show (1 : ℝ) < 5 / 2 by norm_num)
  obtain ⟨N, hNbound, hNt⟩ := (hB.and (eventually_gt_atTop t)).exists
  set f : IHist Bool → ℝ := fun n => (houseM wearW c).π 1 n
    * cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) n ^ ((1 : ℝ) - 2) with hfdef
  have hfnonneg : ∀ n, 0 ≤ f n := by
    intro n
    rw [hfdef]
    refine mul_nonneg ?_ (Real.rpow_nonneg (hA.pos 1 n).le _)
    show 0 ≤ (9 / 10 : ℝ) ^ n.1 * wearW.pr n
    exact mul_nonneg (by positivity) (wearW_ok.pr_pos n).le
  have hterm : B + 1 ≤ f (again false t) := by
    have hπ : (houseM wearW c).π 1 (again false t) = (27 / 40) ^ t := by
      show wearW.P.β 1 ^ (again false t).1 * wearW.pr (again false t) = (27 / 40) ^ t
      have hβ : wearW.P.β 1 = 9 / 10 := rfl
      have hrank : (again false t).1 = t := by
        have hgen : ∀ t : ℕ, (again false t).1 = t := fun t => by
          induction t with
          | zero => rfl
          | succ t ih => show (again false t).1 + 1 = t + 1; rw [ih]
        exact hgen t
      have hpr : wearW.pr (again false t) = (3 / 4) ^ t := by
        show histProb cutP (ihl (again false t)) = (3 / 4) ^ t
        rw [ihl_again]
        have hgen : ∀ t : ℕ, histProb cutP (List.replicate t false) = (3 / 4) ^ t :=
          fun t => by
            induction t with
            | zero => rfl
            | succ t ih =>
              show histProb cutP (false :: List.replicate t false) = (3 / 4) ^ (t + 1)
              show cutP (List.replicate t false) false
                  * histProb cutP (List.replicate t false) = (3 / 4) ^ (t + 1)
              rw [ih]
              norm_num [cutP, pow_succ]
              ring
        exact hgen t
      rw [hβ, hrank, hpr, ← mul_pow]
      norm_num
    have hcdecay := (wear_decay hA hc81 t).2
    have hcpos := hA.pos 1 (again false t)
    rw [hfdef]
    dsimp only
    show B + 1 ≤ (houseM wearW c).π 1 (again false t)
        * cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) (again false t)
          ^ (1 - 2 : ℝ)
    rw [hπ, show (1 - 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg hcpos.le, Real.rpow_one]
    have h1 : (27 / 40 : ℝ) ^ t * (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v)
          1 (a 1) (again false t))⁻¹
        ≥ (5 / 2) ^ t / 10 := by
      rw [ge_iff_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
      have h2 : (cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1)
            (again false t))⁻¹ ≥ (10 * (27 / 100) ^ t)⁻¹ :=
        inv_anti₀ hcpos hcdecay
      have h3 : (27 / 40 : ℝ) ^ t * (10 * (27 / 100) ^ t)⁻¹ * 10 = (5 / 2) ^ t := by
        field_simp
        rw [← mul_pow]
        norm_num
      nlinarith [h2, h3, pow_pos (show (0 : ℝ) < 27 / 40 by norm_num) t,
        inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 10)
          (pow_pos (show (0 : ℝ) < 27 / 100 by norm_num) t))]
    linarith [h1, ht]
  have hdsum : f (again false t) ≤ dsum N f := by
    have h1 : f (again false t) ≤ dsum (t + 1) f := by
      rw [dsum_eq]
      refine le_trans ?_ (single_le_sum (fun s _ => ?_) (mem_range.mpr (Nat.lt_succ_self t)))
      · show f (again false t) ≤ dat t f
        unfold dat
        have hgen : ∀ t : ℕ, (again false t).1 = t := fun t => by
          induction t with
          | zero => rfl
          | succ t ih => show (again false t).1 + 1 = t + 1; rw [ih]
        have h5 : ∀ (m : IHist Bool) (t : ℕ), m.1 = t
            → f m ≤ ∑ g : Fin t → Bool, f ⟨t, g⟩ := by
          rintro ⟨s, g⟩ t rfl
          exact single_le_sum (fun g _ => hfnonneg ⟨s, g⟩) (mem_univ g)
        exact h5 _ t (hgen t)
      · exact Finset.sum_nonneg fun g _ => hfnonneg ⟨s, g⟩
    exact h1.trans (dsum_mono hfnonneg (by omega : t + 1 ≤ N))
  linarith [hterm, hdsum, hNbound]

/-! ## How far above one a claim can be forced -/

section DearAbove
universe u
variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}

/-- **A claim costs more than any named level, when little enough is wanted
at that level (PROVED).** This is `CoreClaimsPrice.dear_when_shut` with the
level `1` replaced by any `t > 0`: at a node with financing shut, if what
everybody would want to eat while a claim costs `t` or less is less than
what there is to eat, the price is above `t`. The case `t = 1` is
`dear_when_shut`. Leak accounting is the same as there: no new quantity is
received, the bound is on the price only, and eating is paid by the goods
balance `Stands.eaten`. The condition is enough, not needed. An example
at the level `21/20` is `dear_above_witness` below. -/
theorem dear_above [Nonempty S] {lbar m0 M v0 vt ch t : ℝ} {k : ℕ}
    (E : Stands W lbar k m0 M v0 vt c ch z v a) {n : IHist S} (hshut : W.kap n = 0)
    (ht : 0 < t)
    {R Y' : ℝ} (hR0 : 0 < R) (hR : ∀ s, R ≤ (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) / z n 0)
    (hY : ∀ s, yN (W.full c) plain z (ich n s) ≤ Y')
    (hsmall : ∑ j, Y' / (W.P.β j * (R / t)) ^ (1 / W.σ j) < (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n) :
    t < price z v n := by
  have hz : 0 < z n 0 := E.m0_pos.trans_le (E.band n).1
  by_contra hle
  push Not at hle
  have hvz : v n ≤ t * z n 0 := by
    have h := (div_le_iff₀ hz).mp hle
    linarith [h]
  have hvn : 0 < v n := E.v0_pos.trans_le (E.bandV n).1
  have hσ := E.hyp.σ_gt_one
  have hβ := E.hyp.reg.β_pos
  have hY0 : 0 < Y' := (E.yN_pos _).trans_le (hY (Classical.arbitrary S))
  have hRt : 0 < R / t := div_pos hR0 ht
  have hr : ∀ s, R / t ≤ rM W c z v (ich n s) := fun s => by
    have e1 : vIn (W.full c) plain v (ich n s) = v n := by
      unfold vIn; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
    show R / t ≤ payN (W.full c) plain plain z v (ich n s) / vIn (W.full c) plain v (ich n s)
    rw [e1]
    have h3 : (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) ≤ payN (W.full c) plain plain z v (ich n s) := by
      have h1 : 0 ≤ oldN (W.full c) plain plain z v (ich n s) := by
        unfold oldN
        rw [ite_eq_left (inner_full _)]
        have h2 : 0 ≤ plain (ich n s) (v (ich n s)) := E.v0_pos.le.trans (E.bandV _).1
        split_ifs
        · exact h2
        · exact le_min h2 (mul_nonneg (sub_nonneg.2 E.hyp.reg.δ_le_one) (E.kN_pos _).le)
      have h2 := (E.invest (ich n s)).2
      unfold payN
      change _ ≤ (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * _ + _ + _
      linarith
    have h4 : 0 < (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) :=
      mul_pos (split_pos E.hyp E.box (ich n s)).2.2.1 (E.yN_pos _)
    have h5 : R / t ≤ ((W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s)) / (t * z n 0) := by
      have h6 := (le_div_iff₀ hz).mp (hR s)
      have e : R / t = (R * z n 0) / (t * z n 0) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h6 (mul_pos ht hz).le
    exact h5.trans (div_le_div₀ (h4.le.trans h3) h3 hvn hvz)
  have hwant : ∀ j, cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ≤ Y' / (W.P.β j * (R / t)) ^ (1 / W.σ j) := fun j => by
    have hσ0 : 0 < W.σ j := one_pos.trans (hσ j)
    refine le_of_rpow_neg hσ0 (E.eq.pos j n) hY0 (mul_pos (hβ j) hRt) ?_
    have h1 := save_le E.eq.toAllocF hσ hβ j n
    refine le_of_mul_le_mul_left (le_trans ?_ h1) (E.ok.pr_pos n)
    have e : W.pr n * (W.P.β j * (R / t) * Y' ^ (-W.σ j)) = ∑ s, W.P.β j * W.pr (ich n s) * (Y' ^ (-W.σ j) * (R / t)) := by
      rw [← sum_mul, ← mul_sum, E.ok.pr_sum n]; ring
    rw [e]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (mul_pos (hβ j) (E.ok.pr_pos _)).le
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (E.eq.pos j _) ((E.eats_le j _).trans (hY s)) (neg_nonpos.mpr hσ0.le)) (hr s) hRt.le
      (Real.rpow_pos_of_pos (E.eq.pos j _) _).le
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hwant j
  rw [E.eaten n, (price_ruleF E.eq.toAllocF E.m0_pos E.v0_pos (fun n => (E.band n).1) (fun n => (E.bandV n).1) n).2.2.2 hshut] at h1
  linarith [(E.invest n).2]

end DearAbove

/-! ## A worked example above one, at a named level -/

section DearAboveWitness

open CorePriceWhenShut CompleteLoopOutOfOrder CompleteLoopVoteTreeWitness
  CompleteLoopCapitalRange CorePartPrices
open CompleteLoopVoteEconomy (outC)

/-- How much a claim that brings `124/35` is wanted at the yearly numbers
of `CoreClaimsPrice.dear_witness`. This is `CoreClaimsPrice.want_low`
with the return `93/25` divided by the level `21/20`: the same bound
`11/5` still holds, since `(47/50) * (124/35) = 2914/875` and
`(2914/875)^2 > (11/5)^3`. -/
theorem want_above_low {β : ℝ} (hβ : 47 / 50 ≤ β) :
    (11 / 5 : ℝ) ≤ (β * (124 / 35)) ^ (1 / (3 / 2) : ℝ) := by
  have h0 : (0 : ℝ) < β * (124 / 35) := by linarith
  have hprod : (2914 / 875 : ℝ) ≤ β * (124 / 35) := by linarith
  have h1 : ((11 / 5 : ℝ) ^ (3 / 2 : ℝ)) ≤ β * (124 / 35) := by
    refine le_of_sq_le_sq ?_ h0.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    nlinarith [hprod, sq_nonneg (β * (124 / 35) - 2914 / 875)]
  calc (11 / 5 : ℝ) = ((11 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

/-- **Worked example of a price above `21/20` (PROVED, non-vacuity).**
The economy of `CoreClaimsPrice.dear_witness`: yearly numbers, wear 8%
a year, an owner without work with patience `0.94` and a worker with
patience `0.96`, both with curvature `3/2`, financing shut at the first
date and first capital one. There is an equilibrium with a market for
claims, votes and no last date in which a claim costs more than `21/20`
at the first date, by `dear_above` at the level `21/20` with the same
return bound `93/25` and output bound as `dear_witness`. So
`dear_above` speaks of something that is there at a level above one,
not only at one.

Leak accounting: no new quantity is received. The bound is on the price
only, eating is paid by the goods balance `Stands.eaten`, and what
claims pay next is paid as in `dear_when_shut`. PAID: output at the
first and next nodes. CANCELS: the worth of claims carried out against
what claims brought in pay, inside `Stands.eaten`. NOWHERE: none.

Limits: first capital is less than a tenth of a year's output, as in
`dear_witness`. The level `21/20` is what these numbers give with the
bound `11/5`; no largest level is claimed. The boundary patient case
`β (1-δ)^(1-σ) = 1` and the all-patient price-of-one question are
taken up below: the selling rate and the safe-plan sum are settled
exactly there, existence at the boundary and a price of one for all
patient owners remain OPEN, and the cheap threshold is named. The
NEGATIVE side stands as proved:
`claims_patient_NEGATIVE` above and
`CoreClaimsPrice.price_one_NEGATIVE`. -/
theorem dear_above_witness :
    ∃ (m0 M v0 vt c ch : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ)
      (a : Fin 2 → IHist Bool → ℝ),
      Stands mixW (1 / 50) 2 m0 M v0 vt c ch z v a ∧ mixW.kap first = 0
        ∧ 21 / 20 < price z v first := by
  obtain ⟨m0, M, v0, vt, c, ch, z, v, a, E, hshut, -⟩ := dear_witness
  have hb : VoteBase mixW.toVData (1 / 50) := mixD_base one_pos
  have ho := mix_ok
  have hα : scarceP.α = 33 / 100 := by norm_num [scarceP, ordP]
  have hγ : scarceP.γ = 1 / 20 := by norm_num [scarceP, ordP]
  have hδ : scarceP.δ = 2 / 25 := by norm_num [scarceP, ordP]
  refine ⟨m0, M, v0, vt, c, ch, z, v, a, E, hshut, ?_⟩
  obtain ⟨hD, -⟩ := poor_out
  have hY := out_twelve
  have hK1 : kN (mixW.full c) plain z first = 1 := rfl
  have hC1 : cap (mixW.full c) z first = 1 / 4 := year_start.1
  have hz1 : z first 0 = 23 / 25 := by
    have h3 := E.eq.capital first
    unfold nextK at h3
    rw [ite_eq_left (show (mixW.full c).kap first = 0 from hshut)] at h3
    rw [h3]
    show (1 - scarceP.δ) * 1 = _
    rw [hδ]; norm_num
  have hz0 : 0 < z first 0 := by rw [hz1]; norm_num
  have hYn : yN (mixW.full c) plain z first = outY scarceP 1 := by
    show outC scarceP (cap (mixW.full c) z first) (kN (mixW.full c) plain z first) = _
    rw [hK1, hC1]; exact out_free one_pos (hD.trans (by norm_num))
  have hC2 : ∀ s, 1 / 5 ≤ cap (mixW.full c) z (ich first s) := fun s => by
    have h1 : cap (mixW.full c) z (ich first s) = z first 1 := by
      unfold cap; rw [show (mixW.full c).tr.par (ich first s) = some first from ipar_ich first s]
    rw [h1, E.eq.build first]
    unfold capOut
    rw [ite_eq_left (inner_full first), hC1]
    have h3 : 0 ≤ iN (mixW.full c) plain z first / (mixW.full c).bc :=
      div_nonneg (E.invest first).1 hb.bc_pos.le
    have h4 : (mixW.full c).dc = 1 / 5 := rfl
    rw [h4]; linarith
  have hYs : ∀ s, yN (mixW.full c) plain z (ich first s) = outY scarceP (z first 0) := fun s => by
    show outC scarceP (cap (mixW.full c) z (ich first s)) (kN (mixW.full c) plain z (ich first s)) = _
    have h3 : kN (mixW.full c) plain z (ich first s) = z first 0 := by
      unfold kN; rw [show (mixW.full c).tr.par (ich first s) = some first from ipar_ich first s]; rfl
    rw [h3]
    exact out_free hz0 (((computeAt_mono scarceP_regular hz0 (by rw [hz1]; norm_num)).trans hD).trans (hC2 s))
  have hag : scarceP.α + scarceP.γ < 1 := by rw [hα, hγ]; norm_num
  have hY1 : outY scarceP (z first 0) ≤ outY scarceP 1 :=
    outY_mono scarceP_regular hz0 (by rw [hz1]; norm_num)
  have hY2 : outY scarceP 1 ≤ outY scarceP (z first 0) / z first 0 := by
    have h2 := outY_div_anti scarceP_regular hag hz0 (show z first 0 ≤ 1 by rw [hz1]; norm_num)
    rwa [div_one] at h2
  refine dear_above E hshut (t := 21 / 20) (by norm_num) (R := 93 / 25)
    (Y' := outY scarceP 1) (by norm_num) (fun s => ?_)
    (fun s => by rw [hYs]; exact hY1) ?_
  · have hl2 := ho.lam_le (ich first s)
    have hl0 := ho.lam_nonneg (ich first s)
    have hτ1 : z (ich first s) 2 ≤ 1 :=
      ((mixW.full c).wide (n := ich first s) (E.eq.split_mem (ich first s))).2.trans hb.thi_le_one
    have h3 : z (ich first s) 2 * mixW.lam (ich first s) ≤ 1 / 50 :=
      (mul_le_mul_of_nonneg_right hτ1 hl0).trans (by rw [one_mul]; exact hl2)
    rw [hYs, show mixW.prod.α = 33 / 100 from hα, mul_div_assoc]
    calc (93 / 25 : ℝ) = 31 / 100 * 12 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (hY.trans hY2) (by norm_num) (by linarith)
  · rw [hYn, show mixW.prod.α = 33 / 100 from hα, show mixW.prod.ω = 31 / 50 by
      show 1 - scarceP.α - scarceP.γ = _; rw [hα, hγ]; norm_num]
    have hl := ho.lam_le first
    have heq : (93 / 25 : ℝ) / (21 / 20) = 124 / 35 := by norm_num
    rw [heq]
    have hw : ∀ j, outY scarceP 1 / (mixW.P.β j * (124 / 35)) ^ (1 / mixW.σ j)
        ≤ outY scarceP 1 / (11 / 5) := fun j =>
      div_le_div_of_nonneg_left (by linarith) (by norm_num)
        (want_above_low (β := mixW.P.β j) (by
          fin_cases j
          · show (47 / 50 : ℝ) ≤ 47 / 50; exact le_rfl
          · show (47 / 50 : ℝ) ≤ 24 / 25; norm_num))
    rw [Fin.sum_univ_two]
    have h1 := hw 0
    have h2 := hw 1
    nlinarith

end DearAboveWitness

/-! ## The three remainders, exactly as far as they go

The worked example above leaves three things. This section settles what
can be settled and names the rest OPEN, without claiming it.

1. **Boundary `β (1-δ)^(1-σ) = 1`.** `sell_rate_exists_iff`: a selling
   rate `q` below what wear leaves, with `β q^(1-σ) < 1`, exists if and
   only if `β (1-δ)^(1-σ) < 1`. At the boundary there is no such rate
   (`boundary_no_sell_rate`), and the safe-plan floor of
   `CoreClaimsForever.not_trade`, which eats a fixed part of
   `(1-δ)^t` at date `t`, has discounted need exactly `C^(1-σ)` at
   every date, so its sum to date `N` is exactly `N * C^(1-σ)` and
   grows without bound (`boundary_low_dsum`,
   `boundary_low_unbounded`). That is why the band floor and the limit
   argument, which both read that sum, stop at the boundary. Whether
   an equilibrium exists at the boundary, by a plan that reinvests the
   dividend instead of only keeping what wear leaves, is **OPEN** and
   is not claimed here. The NEGATIVE above is at the number `9`, not
   at `1`, and does not settle it.
2. **All owners patient.** If every owner meets
   `1 ≤ β (1-δ)^(1-σ)`, no owner has a selling rate of the kind
   `CoreClaimsPrice.price_one_NEGATIVE` uses
   (`all_patient_no_sell_rate`). So that proof cannot start. Whether a
   price of one at every node can then last from a large first
   capital, spreading it thinly over time, is **OPEN** and is not
   claimed here.
3. **Cheap threshold, explicit.** `price_one_explicit` is
   `price_one_NEGATIVE` with the selling rate `q` and the capital
   level named instead of chosen. At the yearly numbers, with
   `q = 361/400`, it gives `cheap_above_threshold`: for every first
   capital at least `223^5`, the economy of
   `CoreClaimsPrice.cheap_witness` has an equilibrium in which some
   claim costs less than one and nothing is built there. The level is
   explicit and far from sharp. It is no calibration.

Leak accounting for the section: no new quantity is received anywhere.
PAID: in `price_one_explicit` the selling plan eats
`(1-δ-q) q^t` times what the household brought in, paid by a return of
at least what wear leaves, `1-δ`, on the claims it brought in, with
wage income dropped as nonnegative; eating at the first date is at
most output, by `Stands.eats_le`, and output is at most `μ.top` of
first capital. CANCELS: the worth of claims carried out against what
claims brought in pay, inside `Stands.eaten`, as before. NOWHERE:
none. The boundary sum is arithmetic about a floor, not a receipt. -/

section Remainder

/-- **A selling rate below what wear leaves exists exactly below the
boundary (PROVED).** There is a rate `q` with `0 < q < 1-δ` and
`β q^(1-σ) < 1` if and only if `β (1-δ)^(1-σ) < 1`. This is the rate
`CoreClaimsPrice.price_one_NEGATIVE` sells at, and the same number
`β (1-δ)^(1-σ)` that `CoreClaimsForever.claims_market` asks to be
below one for an owner without work. At one or above, no such rate
exists: a smaller `q` only raises `q^(1-σ)`, since `σ > 1`. -/
theorem sell_rate_exists_iff {β σ δ : ℝ} (hβ : 0 < β) (hσ : 1 < σ) (hδ : δ < 1) :
    (∃ q, 0 < q ∧ q < 1 - δ ∧ β * q ^ (1 - σ) < 1) ↔ β * (1 - δ) ^ (1 - σ) < 1 := by
  constructor
  · rintro ⟨q, hq0, hqs, hq⟩
    have h1 : (1 - δ) ^ (1 - σ) ≤ q ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos hq0 hqs.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  · intro hbs
    set s := 1 - δ with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have h1 : Tendsto (fun q : ℝ => β * q ^ (1 - σ)) (𝓝[<] s) (𝓝 (β * s ^ (1 - σ))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hs0.ne')).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul _
    have h2 : ∀ᶠ q : ℝ in 𝓝[<] s, q < s := self_mem_nhdsWithin
    obtain ⟨q, ⟨hq0, hq1⟩, hqb⟩ :=
      ((((eventually_gt_nhds hs0).filter_mono nhdsWithin_le_nhds).and h2).and
        (h1.eventually_lt_const hbs)).exists
    exact ⟨q, hq0, hq1, hqb⟩

/-- **At the boundary there is no selling rate (NEGATIVE, for the
method).** If `β (1-δ)^(1-σ) = 1` then every rate below what wear
leaves meets `1 ≤ β q^(1-σ)`. Existence of an equilibrium at the
boundary is OPEN: this says only that the selling plan and the safe
plan below do not reach it. -/
theorem boundary_no_sell_rate {β σ δ : ℝ} (hβ : 0 < β) (hσ : 1 < σ) (hδ : δ < 1)
    (hbd : β * (1 - δ) ^ (1 - σ) = 1) :
    ¬ ∃ q, 0 < q ∧ q < 1 - δ ∧ β * q ^ (1 - σ) < 1 := by
  rw [sell_rate_exists_iff hβ hσ hδ, hbd]
  exact lt_irrefl 1

/-- **When every owner is patient, no owner has a selling rate
(NEGATIVE, for the method).** If `1 ≤ β j (1-δ)^(1-σ j)` for every
household `j`, then for each `j` there is no rate below what wear
leaves with `β j q^(1-σ j) < 1`, so the proof of
`CoreClaimsPrice.price_one_NEGATIVE` cannot start for any of them.
Whether a price of one at every node can then last from a large
first capital is OPEN and is not claimed here. -/
theorem all_patient_no_sell_rate {I : Type*} {β σ : I → ℝ} {δ : ℝ}
    (hβ : ∀ j, 0 < β j) (hσ : ∀ j, 1 < σ j) (hδ : δ < 1)
    (hall : ∀ j, 1 ≤ β j * (1 - δ) ^ (1 - σ j)) (j : I) :
    ¬ ∃ q, 0 < q ∧ q < 1 - δ ∧ β j * q ^ (1 - σ j) < 1 := by
  rw [sell_rate_exists_iff (hβ j) (hσ j) hδ]
  exact not_lt.mpr (hall j)

/-- **The safe-plan floor at the boundary, exactly (PROVED).** A floor
that eats `C (1-δ)^t` at date `t`, as `CoreClaimsForever.not_trade`
gives with `C` a fixed part of what the owner brought in, has
discounted need `β^t` times chance times floor to the `1-σ` adding
to exactly `C^(1-σ)` at every date when `β (1-δ)^(1-σ) = 1`. The sum
to date `N` is exactly `N * C^(1-σ)`. Below the boundary the same sum
is the geometric sum `disc_sum` bounds; at the boundary it is not
bounded, which is where the band floor and the limit argument stop.
No equilibrium quantity is claimed: this is the floor's arithmetic. -/
theorem boundary_low_dsum {S : Type*} [Fintype S] {kap pp : IHist S → ℝ}
    (H : IChance kap pp 1) {β σ δ C : ℝ} (hC : 0 < C) (hs : 0 < 1 - δ)
    (hbd : β * (1 - δ) ^ (1 - σ) = 1) (N : ℕ) :
    dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * (1 - δ) ^ (itree S).rank n) ^ (1 - σ))
      = N * C ^ (1 - σ) := by
  have hdat : ∀ t : ℕ, dat t (fun n => β ^ (itree S).rank n * pp n
        * (C * (1 - δ) ^ (itree S).rank n) ^ (1 - σ)) = C ^ (1 - σ) := fun t => by
    have e : dat t (fun n => β ^ (itree S).rank n * pp n
          * (C * (1 - δ) ^ (itree S).rank n) ^ (1 - σ))
        = dat t (fun n => C ^ (1 - σ) * pp n) := by
      unfold dat
      refine sum_congr rfl fun h _ => ?_
      show β ^ t * pp ⟨t, h⟩ * (C * (1 - δ) ^ t) ^ (1 - σ) = C ^ (1 - σ) * pp ⟨t, h⟩
      have g1 : ((1 - δ) ^ t : ℝ) ^ (1 - σ) = ((1 - δ) ^ (1 - σ)) ^ t := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ((1 - δ) ^ (1 - σ)),
          ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, mul_comm]
      have hmul : β ^ t * ((1 - δ) ^ (1 - σ)) ^ t = 1 := by
        rw [← mul_pow, hbd, one_pow]
      rw [Real.mul_rpow hC.le (pow_nonneg hs.le t), g1]
      linear_combination (pp ⟨t, h⟩ * C ^ (1 - σ)) * hmul
    rw [e, dat_mul, dat_p H t, mul_one]
  rw [dsum_eq]
  simp only [hdat]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **The safe-plan sum at the boundary grows without bound
(NEGATIVE, for the method).** The sum of `boundary_low_dsum` tends to
infinity, so no finite bound `Q` of the kind the limit argument
needs exists for this floor at `β (1-δ)^(1-σ) = 1`. A different plan,
reinvesting the dividend, is not ruled out; existence at the
boundary remains OPEN. -/
theorem boundary_low_unbounded {S : Type*} [Fintype S] {kap pp : IHist S → ℝ}
    (H : IChance kap pp 1) {β σ δ C : ℝ} (hC : 0 < C) (hs : 0 < 1 - δ)
    (hbd : β * (1 - δ) ^ (1 - σ) = 1) :
    Tendsto (fun N => dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * (1 - δ) ^ (itree S).rank n) ^ (1 - σ))) atTop atTop := by
  refine Tendsto.congr (fun N => (boundary_low_dsum H hC hs hbd N).symm) ?_
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (Real.rpow_pos_of_pos hC _)

end Remainder

/-! ## A price of one fails, with the rate and the level named -/

section Explicit

universe u
variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J]

/-- **A price of one everywhere fails from a named level (NEGATIVE).**
This is `CoreClaimsPrice.price_one_NEGATIVE` with the selling rate
`q` and the capital level `Kbar` named instead of chosen: if
`0 < q < 1-δ`, if `β q^(1-σ) < 1`, and if at every capital from
`Kbar` on, output per unit of capital `μ.top K / K` is below
`(1-δ-q) (1-β q^(1-σ))^(1/(σ-1)) x`, then no equilibrium of the kind
`Stands` records, with that household starting from the part `x` of
all claims or more and first capital from `Kbar` on, has a price of
one at every node. The proof is the selling plan of
`price_one_NEGATIVE`, unchanged: at a price of one the household
could sell at the rate `q`, eat at least a fixed part of what it
holds at the first date, and that is more than all output.

Leak accounting: PAID: what the selling plan eats,
`(1-δ-q) q^t` times what it brought in, is paid by a return of at
least what wear leaves on the claims brought in; wage income is
dropped as nonnegative. Eating at the first date is at most output
(`Stands.eats_le`), at most `μ.top` of first capital. CANCELS: claims
carried out against what claims brought in pay, inside
`Stands.eaten`. NOWHERE: none. -/
theorem price_one_explicit [Nonempty S] {μ : Mkt} {β σ δ x q Kbar : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ) (_hδ1 : δ < 1) (hx : 0 < x)
    (hq0 : 0 < q) (hqs : q < 1 - δ) (hqb : β * q ^ (1 - σ) < 1)
    (hKbar : ∀ K : ℝ, Kbar ≤ K →
      μ.top K / K < (1 - δ - q) * (1 - β * q ^ (1 - σ)) ^ (1 / (σ - 1)) * x)
    (W : VInf S I κ J) (lbar m0 M v0 vt c ch : ℝ) (k : ℕ)
    (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ) (j : I)
    (e1 : W.prod = μ) (e2 : W.P.δ = δ) (e3 : W.P.β j = β) (e4 : W.σ j = σ)
    (hxj : x ≤ W.x0 j) (hK : Kbar ≤ W.P.K0)
    (E : Stands W lbar k m0 M v0 vt c ch z v a) : ¬ ∀ n, price z v n = 1 := by
  intro hone
  set s := 1 - δ with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hq1 : q < s := hqs
  set ρ := β * q ^ (1 - σ) with hρ
  have hρ0 : 0 < ρ := mul_pos hβ (Real.rpow_pos_of_pos hq0 _)
  have hρ1 : 0 < 1 - ρ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  set κ0 := (s - q) * (1 - ρ) ^ (1 / (σ - 1)) with hκ0
  have hK0 := E.hyp.reg.K0_pos
  have hvz : ∀ n, v n = z n 0 := fun n => by
    have := hone n
    unfold price at this
    rwa [div_eq_one_iff_eq (E.m0_pos.trans_le (E.band n).1).ne'] at this
  have hsW : 1 - W.P.δ = s := by rw [e2]
  -- returns are at least what wear leaves
  have hr : ∀ n, s ≤ rM W c z v n := fun n => by
    have hKn := E.kN_pos n
    have f1 : vIn (W.full c) plain v n = kN (W.full c) plain z n := by
      unfold vIn kN
      rcases (W.full c).tr.par n with _ | i
      · rfl
      · exact hvz i
    show s ≤ payN (W.full c) plain plain z v n / vIn (W.full c) plain v n
    rw [f1, le_div_iff₀ hKn]
    have f2 : s * kN (W.full c) plain z n ≤ oldN (W.full c) plain plain z v n := by
      have hc := E.eq.capital n
      have f3 : restN (W.full c) plain z n = s * kN (W.full c) plain z n := by
        show (1 - W.P.δ) * _ = _; rw [hsW]
      unfold nextK at hc
      unfold oldN
      rw [ite_eq_left (inner_full n)]
      rw [f3] at hc ⊢
      split_ifs at hc ⊢
      · show _ ≤ v n; rw [hvz n, hc]
      · refine le_min ?_ le_rfl
        show _ ≤ v n; rw [hvz n, hc]; exact le_max_right _ _
    have f4 := (E.invest n).2
    have f5 := (mul_pos (split_pos E.hyp E.box n).2.2.1 (E.yN_pos n)).le
    unfold payN
    linarith
  -- selling at a steady rate
  set F := W.x0 j * W.P.K0 with hF
  have hF0 : 0 < F := mul_pos (hx.trans_le hxj) hK0
  set b : IHist S → ℝ := fun n => q * (q ^ (itree S).rank n * F) with hb
  set low : IHist S → ℝ := fun n => (s - q) * (q ^ (itree S).rank n * F) with hlow
  have hX : ∀ n, 0 < q ^ (itree S).rank n * F := fun n => mul_pos (pow_pos hq0 _) hF0
  have hl0 : ∀ n, 0 < low n := fun n => mul_pos (by linarith) (hX n)
  have hain : ∀ n, ain (houseM W c) j b n = q ^ (itree S).rank n * F := fun n => by
    unfold ain
    rw [show (houseM W c).tr = itree S from rfl]
    rcases hp : (itree S).par n with _ | m
    · rw [(itree S).rank_root n hp, pow_zero, one_mul]; rfl
    · simp only [hb]; rw [(itree S).rank_par n m hp, pow_succ]; ring
  have hle : ∀ n, low n ≤ cN (houseM W c) (rM W c z v) (yM W c z v) j b n := fun n => by
    unfold cN
    rw [hain]
    have h1 := mul_le_mul_of_nonneg_right (hr n) (hX n).le
    have h2 : 0 ≤ yM W c z v j n := mul_nonneg (lab_nonneg E.hyp j n) (mul_pos (split_pos E.hyp E.box n).2.2.2 (E.yN_pos n)).le
    simp only [hlow, hb]
    linarith
  have hbl : Limits (houseM W c) j b := fun n =>
    ⟨(mul_pos hq0 (hX n)).le, fun hk => absurd (show (1 : ℝ) = 0 from hk) one_ne_zero⟩
  have hbp : ∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j b n := fun n => (hl0 n).trans_le (hle n)
  have hap := E.eq.pos j
  set ca := cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) with hca
  have hval : ∀ {p : IHist S → ℝ}, (∀ k, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j p k) → ∀ N,
      valN (atM W c z v (yM W c z v)) 0 j p N
        = dsum N (fun n => 1 / (σ - 1) * (houseM W c).π j n)
          - 1 / (σ - 1) * dsum N fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j p n ^ (1 - σ) := fun {p} hq N => by
    rw [← dsum_cmul (S := S), ← CompleteLoopTreeInf.dsum_sub]
    refine dsum_congr fun n _ => ?_
    show (houseM W c).π j n * crraE (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j p n) = _
    rw [crraE_eq (hq n), e4]
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]; ring
  have hπ : ∀ n, 0 < (houseM W c).π j n := fun n => mul_pos (pow_pos (E.hyp.reg.β_pos j) _) (E.ok.pr_pos n)
  let r0 : IHist S := ⟨0, Fin.elim0⟩
  have hroot : ca r0 ^ (1 - σ) ≤ ((s - q) * F) ^ (1 - σ) / (1 - ρ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hN1⟩ := ((E.eq.best j b hbl hbp (ε / (σ - 1)) (div_pos hε hσ1)).and (eventually_gt_atTop 0)).exists
    rw [hval hbp, hval hap] at hN
    have h1 : dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ))
        ≤ dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ)) + ε := by
      have h2 : 1 / (σ - 1) * dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ))
          ≤ 1 / (σ - 1) * (dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ)) + ε) := by
        rw [mul_add, show 1 / (σ - 1) * ε = ε / (σ - 1) by ring]; linarith
      exact le_of_mul_le_mul_left h2 (one_div_pos.mpr hσ1)
    have h2 : dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ))
        ≤ ((s - q) * F) ^ (1 - σ) * (1 / (1 - ρ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (disc_le (chance_of E.ok) hρ0 (by linarith) N) (Real.rpow_pos_of_pos (mul_pos (by linarith) hF0) _).le)
      rw [← dsum_cmul (S := S)]
      refine dsum_mono' (fun n => ?_) N
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hl0 n) (hle n) (by linarith)) (hπ n).le).trans (le_of_eq ?_)
      show W.P.β j ^ (itree S).rank n * W.pr n * ((s - q) * (q ^ (itree S).rank n * F)) ^ (1 - σ) = _
      have g1 : (q ^ (itree S).rank n) ^ (1 - σ) = (q ^ (1 - σ)) ^ (itree S).rank n := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - σ)), ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, mul_comm]
      rw [show (s - q) * (q ^ (itree S).rank n * F) = ((s - q) * F) * q ^ (itree S).rank n by ring,
        Real.mul_rpow (mul_pos (by linarith) hF0).le (pow_pos hq0 _).le, g1, hρ, mul_pow, e3]
      ring
    have h3 : ca r0 ^ (1 - σ) ≤ dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ)) := by
      classical
      have g1 := dsum_one (S := S) (n := r0) hN1 (fun n => if n = r0 then (houseM W c).π j n * ca n ^ (1 - σ) else 0) fun k hk => ite_eq_right hk
      have g2 : (houseM W c).π j r0 = 1 := by
        show W.P.β j ^ 0 * W.pr r0 = 1; rw [pow_zero, one_mul]; exact E.ok.pr_root _
      simp only [ite_true, g2, one_mul] at g1
      rw [← g1]
      refine dsum_mono' (fun n => ?_) N
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hπ n).le (Real.rpow_pos_of_pos (hap n) _).le
    rw [div_eq_mul_one_div]
    linarith
  have hsq : 0 < s - q := by linarith
  have h1 : κ0 * F ≤ ca r0 := by
    have g1 : (κ0 * F) ^ (1 - σ) = ((s - q) * F) ^ (1 - σ) / (1 - ρ) := by
      rw [hκ0, show (s - q) * (1 - ρ) ^ (1 / (σ - 1)) * F = (s - q) * F * (1 - ρ) ^ (1 / (σ - 1)) by ring,
        Real.mul_rpow (mul_pos hsq hF0).le (Real.rpow_pos_of_pos hρ1 _).le, ← Real.rpow_mul hρ1.le,
        show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring, Real.rpow_neg_one, div_eq_mul_inv]
    rw [← g1] at hroot
    exact (Real.rpow_le_rpow_iff_of_neg (hap r0) (mul_pos (mul_pos hsq (Real.rpow_pos_of_pos hρ1 _)) hF0) (by linarith)).mp hroot
  have h2 := E.eats_le j r0
  have h3 : yN (W.full c) plain z r0 ≤ μ.top W.P.K0 := by
    rw [← e1]; exact E.hyp.mreg.Y_le_top (cap_pos E.hyp E.box r0) (E.kN_pos r0)
  have h4 := hKbar _ hK
  have hκx : (1 - δ - q) * (1 - β * q ^ (1 - σ)) ^ (1 / (σ - 1)) * x = κ0 * x := by
    rw [hκ0, hρ, hs]
  rw [hκx] at h4
  have h4 := (div_lt_iff₀ (show (0 : ℝ) < W.P.K0 from hK0)).mp h4
  have h5 : κ0 * x * W.P.K0 ≤ κ0 * F := by
    rw [hF, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxj (mul_pos hsq (Real.rpow_pos_of_pos hρ1 _)).le) hK0.le
  linarith

end Explicit

/-! ## The cheap example at a named first capital -/

section CheapExplicit

open CorePriceWhenShut CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- Output at the yearly numbers is at most `16 K^(33/95)`. The scale
is `16 (1/5)^(1/19)`, at most `16`; the exponent is the capital share
`33/100` over one less the compute share `1/20`. -/
theorem scarce_top_le {K : ℝ} (hK : 0 < K) :
    outY scarceP K ≤ 16 * K ^ (33 / 95 : ℝ) := by
  have hθ : CompleteLoopJoins.theta scarceP = 33 / 95 := by
    norm_num [CompleteLoopJoins.theta, scarceP, ordP]
  have hu : uc scarceP = 4 := by
    norm_num [uc, JointComputeFactorChoice.unitCost, scarceP, ordP, witY]
  have hA : CompleteLoopJoins.Atil scarceP ≤ 16 := by
    have e : CompleteLoopJoins.Atil scarceP
        = (16 : ℝ) ^ (20 / 19 : ℝ) * (1 / 80) ^ (1 / 19 : ℝ) := by
      unfold CompleteLoopJoins.Atil
      rw [hu]
      norm_num [scarceP, ordP, witY]
    rw [e]
    have e2 : (16 : ℝ) ^ (20 / 19 : ℝ) * (1 / 80) ^ (1 / 19 : ℝ)
        = 16 * (1 / 5) ^ (1 / 19 : ℝ) := by
      have hmul : (16 : ℝ) ^ (1 / 19 : ℝ) * (1 / 80) ^ (1 / 19 : ℝ)
          = (1 / 5) ^ (1 / 19 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      calc (16 : ℝ) ^ (20 / 19 : ℝ) * (1 / 80) ^ (1 / 19 : ℝ)
          = 16 * ((16 : ℝ) ^ (1 / 19 : ℝ) * (1 / 80) ^ (1 / 19 : ℝ)) := by
            rw [show (20 / 19 : ℝ) = 1 + 1 / 19 by norm_num,
              Real.rpow_add (by norm_num), Real.rpow_one]
            ring
        _ = 16 * (1 / 5) ^ (1 / 19 : ℝ) := by rw [hmul]
    rw [e2]
    have h : (1 / 5 : ℝ) ^ (1 / 19 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    nlinarith
  rw [CompleteLoopJoins.outY_power scarceP_regular hK, hθ]
  exact mul_le_mul_of_nonneg_right hA (Real.rpow_pos_of_pos hK _).le

/-- The selling rate `361/400` at the yearly numbers: patience
`47/50`, curvature `3/2`, wear `2/25`, starting part `3/4`. The rate
is below what wear leaves, `23/25`, its discounted need is `94/95`,
and the level in `price_one_explicit` is `21/14440000`. -/
theorem cheap_rate :
    (47 / 50 : ℝ) * (361 / 400) ^ (1 - 3 / 2 : ℝ) = 94 / 95
      ∧ (23 / 25 - 361 / 400 : ℝ)
          * (1 - (47 / 50) * (361 / 400) ^ (1 - 3 / 2 : ℝ)) ^ (1 / (3 / 2 - 1) : ℝ)
          * (3 / 4) = 21 / 14440000 := by
  have hρ : (47 / 50 : ℝ) * (361 / 400) ^ (1 - 3 / 2 : ℝ) = 94 / 95 := by
    rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      show (361 / 400 : ℝ) = (19 / 20) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨hρ, ?_⟩
  rw [hρ, show (1 / (3 / 2 - 1) : ℝ) = 2 by norm_num, Real.rpow_two]
  norm_num

/-- Output per unit of capital at the yearly numbers is below the
level `21/14440000` from first capital `223^5` on. Output is at most
`16 K^(33/95)`, so output per unit is at most `16 / K^(62/95)`, at
most `16 / K^(3/5)`, and `K^(3/5)` is at least `223^3` there. -/
theorem scarce_top_ratio {K : ℝ} (hK : (223 : ℝ) ^ 5 ≤ K) :
    outY scarceP K / K < 21 / 14440000 := by
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hK1 : (1 : ℝ) ≤ K := le_trans (by norm_num) hK
  have h1 : K ^ (3 / 5 : ℝ) ≤ K ^ (62 / 95 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have h2 : (223 : ℝ) ^ 3 ≤ K ^ (3 / 5 : ℝ) := by
    have e : ((223 : ℝ) ^ 5) ^ (3 / 5 : ℝ) = 223 ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hK (by norm_num)
  have h3 : (223 : ℝ) ^ 3 ≤ K ^ (62 / 95 : ℝ) := h2.trans h1
  have e : 16 * K ^ (33 / 95 : ℝ) / K = 16 / K ^ (62 / 95 : ℝ) := by
    have hprod : K ^ (33 / 95 : ℝ) * K ^ (62 / 95 : ℝ) = K := by
      rw [← Real.rpow_add hK0]
      norm_num
    rw [div_eq_div_iff hK0.ne' (Real.rpow_pos_of_pos hK0 _).ne']
    linear_combination 16 * hprod
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (scarce_top_le hK0) hK0.le) ?_
  rw [e, div_lt_iff₀ (Real.rpow_pos_of_pos hK0 _)]
  nlinarith [h3]

/-- **Worked example of a price below one, at a named first capital
(PROVED, non-vacuity).** The economy of
`CoreClaimsPrice.cheap_witness`: the yearly people, financing always
open, a levy of `1%`. For every first capital `K0` at least `223^5`
there is an equilibrium with a market for claims, votes and no last
date in which some claim costs less than one, and nothing is built
at that node. This names the level `cheap_witness` leaves as "large
enough", by `price_one_explicit` at the selling rate `361/400`.

Leak accounting: no new quantity is received. PAID: eating at the
first date is at most output (`Stands.eats_le`), and the selling
plan's eating is paid by a return of at least what wear leaves, as
in `price_one_explicit`. CANCELS: claims carried out against what
claims brought in pay, inside `Stands.eaten`. NOWHERE: none.

Limits: `223^5` is explicit and far from sharp; the bounds
`16 K^(33/95)` for output and `K^(3/5)` for `K^(62/95)` are both
loose, and no smallest level is claimed. This is no yearly
calibration. -/
theorem cheap_above_threshold {K0 : ℝ} (hK0 : (223 : ℝ) ^ 5 ≤ K0) :
    ∃ (m0 M v0 vt c ch : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ)
      (a : Fin 2 → IHist Bool → ℝ),
      Stands (mixO K0) (1 / 50) 0 m0 M v0 vt c ch z v a
        ∧ ∃ n, price z v n < 1 ∧ builtN ((mixO K0).full c) z n = 0 := by
  have hδ : scarceP.δ = 2 / 25 := by norm_num [scarceP, ordP]
  have hK0pos : (0 : ℝ) < K0 := lt_of_lt_of_le (by positivity) hK0
  have hb : VoteBase (mixO K0).toVData (1 / 50) := mixD_base hK0pos
  have ho : InfOK (mixO K0) (1 / 50) 0 :=
    { lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
      lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
      open_or := fun _ => Or.inr rfl
      rows := fun n => by rw [row_eq]; simp [mixO]
      pr_pos := poor_ok.pr_pos, pr_root := poor_ok.pr_root, pr_sum := poor_ok.pr_sum }
  obtain ⟨m0, M, v0, vt, c, ch, z, v, a, E⟩ := stands_exist hb ho (fun j => by
    fin_cases j
    · right
      show (47 / 50 : ℝ) * (1 - scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1
      rw [hδ]; exact owner_ok
    · left; show (0 : ℝ) < 1; exact one_pos)
  refine ⟨m0, M, v0, vt, c, ch, z, v, a, E, price_below_one E (fun _ => rfl) ?_⟩
  refine price_one_explicit (μ := yearD.prod) (β := 47 / 50) (σ := 3 / 2)
    (δ := 2 / 25) (x := 3 / 4) (q := 361 / 400) (Kbar := (223 : ℝ) ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (mixO K0) _ _ _ _ _ _ _ 0 z v a 0 rfl hδ rfl rfl le_rfl hK0 E
  · rw [cheap_rate.1]; norm_num
  · intro K hK
    show yearD.prod.top K / K < _
    have htop : yearD.prod.top K = outY scarceP K := rfl
    rw [htop]
    have h := scarce_top_ratio hK
    rw [← cheap_rate.2] at h
    refine h.trans_le (le_of_eq ?_)
    norm_num

end CheapExplicit

/-! ## The return floor at and beyond the boundary

The section above settles the safe-plan floor that keeps exactly what
wear leaves, `C (1-δ)^t`, at the boundary `β (1-δ)^(1-σ) = 1`. This
section settles every return floor `C q^t` with `0 < q ≤ 1-δ`, at the
boundary and for every patient owner. Selling more slowly does not
help the floor: a smaller `q` raises `q^(1-σ)`, since `σ > 1`, so the
discounted need at each date is at least as large. Exactly: a selling
rate `q < 1-δ` whose floor has bounded discounted need exists if and
only if `β (1-δ)^(1-σ) < 1` (`selling_floor_bounded_iff`, composing
`sell_rate_exists_iff` with `return_floor_bounded_iff`). At the
boundary, and for every owner with `1 ≤ β (1-δ)^(1-σ)`, no such rate
exists (`boundary_return_floor_NEGATIVE`,
`all_patient_return_floor_NEGATIVE`).

Leak accounting: no quantity is received anywhere in this section.
PAID: nothing; `C` is a named positive level and `C q^t` is a
hypothetical floor, not eating paid by output, claims or a wage.
CANCELS: nothing; the chances `pp` add to one at each date by
`IChance`, which is the only cancellation used. NOWHERE: none, because
no equilibrium receipt is claimed. The discounted need of the floor
is arithmetic about that floor.

Limits: this is a NEGATIVE for the selling-rate and safe-plan method
only. It does not prove that no equilibrium exists at the boundary,
and it does not prove that a price of one can or cannot last when
every owner is patient. Both remain OPEN, as named above. A plan that
reinvests the dividend, rather than only keeping a fixed part of what
wear leaves, is not ruled out. -/

section ReturnFloor

/-- **The discounted need of a return floor, exactly (PROVED).** A
floor that eats `C q^t` at date `t` has discounted need
`C^(1-σ) * ∑ t < N, (β q^(1-σ))^t` to date `N`, for every return
floor rate `q > 0`. The boundary case `q = 1-δ` and
`β (1-δ)^(1-σ) = 1` is `boundary_low_dsum`. -/
theorem return_floor_dsum {S : Type*} [Fintype S] {kap pp : IHist S → ℝ}
    (H : IChance kap pp 1) {β σ C q : ℝ} (hC : 0 < C) (hq : 0 < q) (N : ℕ) :
    dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ))
      = C ^ (1 - σ) * ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t := by
  have hdat : ∀ t : ℕ, dat t (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ))
      = C ^ (1 - σ) * (β * q ^ (1 - σ)) ^ t := fun t => by
    have e : dat t (fun n => β ^ (itree S).rank n * pp n
          * (C * q ^ (itree S).rank n) ^ (1 - σ))
        = dat t (fun n => (C ^ (1 - σ) * (β * q ^ (1 - σ)) ^ t) * pp n) := by
      unfold dat
      refine sum_congr rfl fun h _ => ?_
      show β ^ t * pp ⟨t, h⟩ * (C * q ^ t) ^ (1 - σ) = _
      have g1 : ((q ^ t : ℝ)) ^ (1 - σ) = (q ^ (1 - σ)) ^ t := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - σ)),
          ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_comm]
      rw [Real.mul_rpow hC.le (pow_nonneg hq.le t), g1, mul_pow]
      ring
    rw [e, dat_mul, dat_p H t, mul_one]
  rw [dsum_eq]
  simp only [hdat]
  rw [← mul_sum]

/-- **A return floor has bounded discounted need exactly below the
boundary rate (PROVED).** For `β > 0`, `C > 0` and `q > 0`, some
finite bound `Q` bounds the discounted need of the floor `C q^t` to
every date if and only if `β q^(1-σ) < 1`. At `β q^(1-σ) ≥ 1` the
need to date `N` is at least `N * C^(1-σ)`. -/
theorem return_floor_bounded_iff {S : Type*} [Fintype S] {kap pp : IHist S → ℝ}
    (H : IChance kap pp 1) {β σ C q : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hq : 0 < q) :
    (∃ Q, ∀ N, dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q)
      ↔ β * q ^ (1 - σ) < 1 := by
  have hCpow : 0 < C ^ (1 - σ) := Real.rpow_pos_of_pos hC _
  have hρ0 : 0 < β * q ^ (1 - σ) := mul_pos hβ (Real.rpow_pos_of_pos hq _)
  constructor
  · rintro ⟨Q, hQ⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := exists_nat_gt (Q / C ^ (1 - σ))
    have hsum : (N : ℝ) ≤ ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t := by
      calc (N : ℝ) = ∑ _t ∈ range N, (1 : ℝ) := by simp
        _ ≤ ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t :=
          sum_le_sum fun t _ => one_le_pow₀ hnot
    have h1 := hQ N
    rw [return_floor_dsum H hC hq N] at h1
    have h2 : Q < (N : ℝ) * C ^ (1 - σ) := (div_lt_iff₀ hCpow).mp hN
    have h3 : (N : ℝ) * C ^ (1 - σ)
        ≤ C ^ (1 - σ) * ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t := by
      rw [mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hsum hCpow.le
    linarith
  · intro hρ
    refine ⟨C ^ (1 - σ) / (1 - β * q ^ (1 - σ)), fun N => ?_⟩
    rw [return_floor_dsum H hC hq N]
    have hsum : ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t
        ≤ 1 / (1 - β * q ^ (1 - σ)) := by
      rw [one_div, ← tsum_geometric_of_lt_one hρ0.le hρ]
      exact (summable_geometric_of_lt_one hρ0.le hρ).sum_le_tsum (range N)
        fun t _ => pow_nonneg hρ0.le t
    calc C ^ (1 - σ) * ∑ t ∈ range N, (β * q ^ (1 - σ)) ^ t
        ≤ C ^ (1 - σ) * (1 / (1 - β * q ^ (1 - σ))) :=
          mul_le_mul_of_nonneg_left hsum hCpow.le
      _ = C ^ (1 - σ) / (1 - β * q ^ (1 - σ)) := by
          rw [mul_one_div]

/-- **No return floor at or below what wear leaves is bounded for a
patient owner (NEGATIVE, for the method).** If
`1 ≤ β (1-δ)^(1-σ)` and `0 < q ≤ 1-δ`, the floor `C q^t` has no
finite bound on its discounted need. Keeping less than what wear
leaves only raises the need at each date. Existence of an equilibrium
by a different plan is OPEN and is not claimed here. -/
theorem patient_return_floor_NEGATIVE {S : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ δ C q : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ)
    (hpat : 1 ≤ β * (1 - δ) ^ (1 - σ)) (hC : 0 < C) (hq0 : 0 < q)
    (hq : q ≤ 1 - δ) :
    ¬ ∃ Q, ∀ N, dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q := by
  rw [return_floor_bounded_iff H hβ hC hq0]
  have hle : (1 - δ) ^ (1 - σ) ≤ q ^ (1 - σ) :=
    Real.rpow_le_rpow_of_nonpos hq0 hq (by linarith)
  exact not_lt.mpr (hpat.trans (mul_le_mul_of_nonneg_left hle hβ.le))

/-- **At the boundary no return floor at or below what wear leaves is
bounded (NEGATIVE, for the method).** The case `q = 1-δ` is
`boundary_low_unbounded`; every `q < 1-δ` is worse. Existence at the
boundary remains OPEN. -/
theorem boundary_return_floor_NEGATIVE {S : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ δ C q : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ)
    (hbd : β * (1 - δ) ^ (1 - σ) = 1) (hC : 0 < C) (hq0 : 0 < q)
    (hq : q ≤ 1 - δ) :
    ¬ ∃ Q, ∀ N, dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q :=
  patient_return_floor_NEGATIVE H hβ hσ hbd.ge hC hq0 hq

/-- **When every owner is patient, no owner has a bounded return floor
at or below what wear leaves (NEGATIVE, for the method).** For each
household `j` and each `0 < q ≤ 1-δ`, the floor `C q^t` has unbounded
discounted need at that household's patience and curvature. Whether a
price of one at every node can then last is OPEN and is not claimed
here. -/
theorem all_patient_return_floor_NEGATIVE {S I : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ : I → ℝ}
    {δ C q : ℝ} (hβ : ∀ j, 0 < β j) (hσ : ∀ j, 1 < σ j)
    (hall : ∀ j, 1 ≤ β j * (1 - δ) ^ (1 - σ j)) (hC : 0 < C)
    (hq0 : 0 < q) (hq : q ≤ 1 - δ) (j : I) :
    ¬ ∃ Q, ∀ N, dsum N (fun n => β j ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ j)) ≤ Q :=
  patient_return_floor_NEGATIVE H (hβ j) (hσ j) (hall j) hC hq0 hq

/-- **A bounded selling floor exists exactly below the boundary
(PROVED).** There is a selling rate `q` with `0 < q < 1-δ` whose floor
`C q^t` has bounded discounted need if and only if
`β (1-δ)^(1-σ) < 1`. This is the exact condition
`CoreClaimsForever.claims_market` asks of an owner without work, read
on the floor that the selling-rate proof uses. Dropping the condition
to the boundary, or beyond it, loses every such rate; that is the
NEGATIVE above. It does not settle existence at the boundary. -/
theorem selling_floor_bounded_iff {S : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ δ C : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ) (hδ : δ < 1) (hC : 0 < C) :
    (∃ q, 0 < q ∧ q < 1 - δ ∧ ∃ Q, ∀ N,
        dsum N (fun n => β ^ (itree S).rank n * pp n
          * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q)
      ↔ β * (1 - δ) ^ (1 - σ) < 1 := by
  constructor
  · rintro ⟨q, hq0, hq, hbdd⟩
    have hlt : β * q ^ (1 - σ) < 1 :=
      (return_floor_bounded_iff H hβ hC hq0).mp hbdd
    have hle : (1 - δ) ^ (1 - σ) ≤ q ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos hq0 hq.le (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hβ.le) hlt
  · intro hbs
    obtain ⟨q, hq0, hq, hqb⟩ := (sell_rate_exists_iff hβ hσ hδ).mpr hbs
    exact ⟨q, hq0, hq, (return_floor_bounded_iff H hβ hC hq0).mpr hqb⟩

/-- **Worked example at the boundary (PROVED, non-vacuity).** Patience
`1/2`, curvature two and wear one half meet the boundary exactly:
`(1/2) * (1 - 1/2)^(1-2) = 1`. On the chances of `wearW`, the return
floor that keeps one quarter at each date, below the one half wear
leaves, has no finite bound on its discounted need, by
`boundary_return_floor_NEGATIVE`. -/
theorem return_floor_boundary_witness :
    ∃ (kap pp : IHist Bool → ℝ), IChance kap pp 1
      ∧ (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 - 2 : ℝ) = 1
      ∧ ¬ ∃ Q, ∀ N, dsum N (fun n => (1 / 2 : ℝ) ^ (itree Bool).rank n
          * pp n * (1 * (1 / 4 : ℝ) ^ (itree Bool).rank n) ^ (1 - 2 : ℝ))
          ≤ Q := by
  have hbd : (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 - 2 : ℝ) = 1 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  exact ⟨wearW.kap, wearW.pr, chance_of wearW_ok, hbd,
    boundary_return_floor_NEGATIVE (chance_of wearW_ok) (by norm_num)
      (by norm_num) hbd (by norm_num) (by norm_num) (by norm_num)⟩

end ReturnFloor

/-! ## The reinvestment floor above what wear leaves, exactly

Status: PARTIAL. The method is settled exactly, on both sides of what
wear leaves. Existence is not settled.

The section above settles every return floor `C q^t` with
`0 < q ≤ 1-δ`. A plan that reinvests the dividend would keep a floor
with `q > 1-δ`. This section settles those floors too, by composing
`return_floor_bounded_iff` with the exact rate threshold
`β^(1/(σ-1))` (`floor_rate_threshold_iff`,
`reinvest_floor_bounded_iff`):

1. **Boundary.** At `β (1-δ)^(1-σ) = 1` the threshold is exactly what
   wear leaves (`boundary_threshold_eq`), so a return floor has
   bounded discounted need if and only if `1-δ < q`
   (`boundary_floor_bounded_iff`). Any excess over what wear leaves,
   however small, bounds the floor. No excess, or less, does not.
   The worked example is patience `1/2`, curvature two, wear one
   half: the floor at `3/4` is bounded and the floor at `1/2` is not
   (`boundary_reinvest_witness`).
2. **All owners patient.** If `1 ≤ β (1-δ)^(1-σ)` the threshold is at
   least what wear leaves (`all_patient_threshold_ge`), and for every
   household the floor is bounded if and only if `q` is above that
   household's own threshold `β j ^ (1/(σ j - 1))`
   (`all_patient_floor_bounded_iff`). The excess over what wear
   leaves that the method needs is therefore named exactly:
   more than `β j ^ (1/(σ j - 1)) - (1-δ)`, for each household.

Leak accounting: no quantity is received anywhere in this section.
PAID: nothing. `C q^t` is a hypothetical floor, not eating paid by
output, claims or a wage. If such a floor were used inside an
equilibrium, the excess `q - (1-δ)` over what wear leaves would have
to be paid by the dividend on the claims brought in, and that
payment is not proved to be there. CANCELS: nothing; the chances
`pp` add to one at each date by `IChance`, which is the only
cancellation used. NOWHERE: none, because no equilibrium receipt is
claimed. The discounted need of the floor is arithmetic about that
floor.

Limits, OPEN: whether an equilibrium exists at the boundary, with a
return above what wear leaves paid by the dividend at every node,
remains OPEN and is not claimed here. Whether a price of one at
every node can last when every owner is patient, which would need
that excess paid from a large first capital spread thinly over time,
also remains OPEN and is not claimed here. What is proved is only
the exact rate such a plan would have to beat, household by
household. The cheap threshold explicit above stands as proved:
`cheap_above_threshold`, first capital at least `223^5`, selling
rate `361/400`. -/

section ReinvestFloor

/-- **The exact rate a return floor must beat (PROVED).** For
`β > 0`, `σ > 1` and `q > 0`, `β q^(1-σ) < 1` if and only if
`β^(1/(σ-1)) < q`. Below the boundary this threshold is below what
wear leaves, which is `sell_rate_exists_iff`. At and beyond the
boundary it is at or above what wear leaves, below. -/
theorem floor_rate_threshold_iff {β σ q : ℝ} (hβ : 0 < β) (hσ : 1 < σ)
    (hq : 0 < q) :
    β * q ^ (1 - σ) < 1 ↔ β ^ (1 / (σ - 1)) < q := by
  have hs : (0 : ℝ) < σ - 1 := by linarith
  have ht : 0 < β ^ (1 / (σ - 1)) := Real.rpow_pos_of_pos hβ _
  have hpow : (β ^ (1 / (σ - 1))) ^ (1 - σ) = β⁻¹ := by
    rw [← Real.rpow_mul hβ.le,
      show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring,
      Real.rpow_neg_one]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : (β ^ (1 / (σ - 1))) ^ (1 - σ) ≤ q ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos hq hle (by linarith)
    rw [hpow] at h1
    have h2 : β * β⁻¹ ≤ β * q ^ (1 - σ) :=
      mul_le_mul_of_nonneg_left h1 hβ.le
    rw [mul_inv_cancel₀ hβ.ne'] at h2
    linarith
  · intro h
    have h1 : q ^ (1 - σ) < (β ^ (1 / (σ - 1))) ^ (1 - σ) :=
      Real.rpow_lt_rpow_of_neg ht h (by linarith)
    rw [hpow] at h1
    have h2 : β * q ^ (1 - σ) < β * β⁻¹ :=
      mul_lt_mul_of_pos_left h1 hβ
    rw [mul_inv_cancel₀ hβ.ne'] at h2
    exact h2

/-- **A return floor is bounded exactly above the threshold
(PROVED).** Composing `return_floor_bounded_iff` with
`floor_rate_threshold_iff`: the floor `C q^t` has bounded discounted
need if and only if `β^(1/(σ-1)) < q`, for every `q > 0`, below, at
or above what wear leaves. -/
theorem reinvest_floor_bounded_iff {S : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ C q : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ) (hC : 0 < C) (hq : 0 < q) :
    (∃ Q, ∀ N, dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q)
      ↔ β ^ (1 / (σ - 1)) < q :=
  (return_floor_bounded_iff H hβ hC hq).trans
    (floor_rate_threshold_iff hβ hσ hq)

/-- **At the boundary the threshold is what wear leaves (PROVED).**
If `β (1-δ)^(1-σ) = 1` then `β^(1/(σ-1)) = 1-δ`. -/
theorem boundary_threshold_eq {β σ δ : ℝ} (hβ : 0 < β) (hσ : 1 < σ)
    (hδ : δ < 1) (hbd : β * (1 - δ) ^ (1 - σ) = 1) :
    β ^ (1 / (σ - 1)) = 1 - δ := by
  have hs : (0 : ℝ) < 1 - δ := by linarith
  have hβeq : β = (1 - δ) ^ (σ - 1) := by
    have h1 : β = ((1 - δ) ^ (1 - σ))⁻¹ := by
      rw [← hbd]
      field_simp
    rw [h1, ← Real.rpow_neg hs.le]
    congr 1
    ring
  rw [hβeq, ← Real.rpow_mul hs.le,
    show (σ - 1) * (1 / (σ - 1)) = 1 by field_simp,
    Real.rpow_one]

/-- **At the boundary a floor is bounded exactly above what wear
leaves (PROVED).** The `q ≤ 1-δ` side is
`boundary_return_floor_NEGATIVE`; the `q > 1-δ` side is new here.
Any excess over what wear leaves, however small, bounds the floor.
Whether the dividend pays that excess in an equilibrium at the
boundary is OPEN and is not claimed here. -/
theorem boundary_floor_bounded_iff {S : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ δ C q : ℝ}
    (hβ : 0 < β) (hσ : 1 < σ) (hδ : δ < 1)
    (hbd : β * (1 - δ) ^ (1 - σ) = 1) (hC : 0 < C) (hq : 0 < q) :
    (∃ Q, ∀ N, dsum N (fun n => β ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ)) ≤ Q)
      ↔ 1 - δ < q := by
  rw [reinvest_floor_bounded_iff H hβ hσ hC hq,
    boundary_threshold_eq hβ hσ hδ hbd]

/-- **For a patient owner the threshold is at least what wear leaves
(PROVED).** If `1 ≤ β (1-δ)^(1-σ)` then `1-δ ≤ β^(1/(σ-1))`, so
the excess over what wear leaves that a bounded floor needs is at
least `β^(1/(σ-1)) - (1-δ)`, named exactly. -/
theorem all_patient_threshold_ge {β σ δ : ℝ} (hβ : 0 < β) (hσ : 1 < σ)
    (hδ : δ < 1) (hpat : 1 ≤ β * (1 - δ) ^ (1 - σ)) :
    1 - δ ≤ β ^ (1 / (σ - 1)) := by
  by_contra hlt
  push Not at hlt
  have h1 : β * (1 - δ) ^ (1 - σ) < 1 :=
    (floor_rate_threshold_iff hβ hσ (by linarith)).mpr hlt
  linarith

/-- **When every owner is patient, each floor is bounded exactly
above that household's threshold (PROVED).** For each household `j`
the floor `C q^t` at that household's patience and curvature has
bounded discounted need if and only if `β j ^ (1/(σ j - 1)) < q`,
and that threshold is at least what wear leaves. Whether a price of
one at every node can then last, paying the excess from the
dividend, is OPEN and is not claimed here. -/
theorem all_patient_floor_bounded_iff {S I : Type*} [Fintype S]
    {kap pp : IHist S → ℝ} (H : IChance kap pp 1) {β σ : I → ℝ}
    {δ C q : ℝ} (hβ : ∀ j, 0 < β j) (hσ : ∀ j, 1 < σ j) (hδ : δ < 1)
    (hall : ∀ j, 1 ≤ β j * (1 - δ) ^ (1 - σ j)) (hC : 0 < C)
    (hq : 0 < q) (j : I) :
    ((∃ Q, ∀ N, dsum N (fun n => β j ^ (itree S).rank n * pp n
        * (C * q ^ (itree S).rank n) ^ (1 - σ j)) ≤ Q)
      ↔ β j ^ (1 / (σ j - 1)) < q)
      ∧ 1 - δ ≤ β j ^ (1 / (σ j - 1)) :=
  ⟨reinvest_floor_bounded_iff H (hβ j) (hσ j) hC hq,
    all_patient_threshold_ge (hβ j) (hσ j) hδ (hall j)⟩

/-- **Worked example at the boundary, both sides (PROVED,
non-vacuity).** Patience `1/2`, curvature two and wear one half meet
the boundary exactly. On the chances of `wearW`, the return floor
that keeps three quarters at each date, above the one half wear
leaves, has bounded discounted need, and the floor that keeps
exactly one half does not, by `boundary_floor_bounded_iff`. -/
theorem boundary_reinvest_witness :
    ∃ (kap pp : IHist Bool → ℝ), IChance kap pp 1
      ∧ (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 - 2 : ℝ) = 1
      ∧ (∃ Q, ∀ N, dsum N (fun n => (1 / 2 : ℝ) ^ (itree Bool).rank n
          * pp n * (1 * (3 / 4 : ℝ) ^ (itree Bool).rank n) ^ (1 - 2 : ℝ))
          ≤ Q)
      ∧ ¬ ∃ Q, ∀ N, dsum N (fun n => (1 / 2 : ℝ) ^ (itree Bool).rank n
          * pp n * (1 * (1 / 2 : ℝ) ^ (itree Bool).rank n) ^ (1 - 2 : ℝ))
          ≤ Q := by
  have hbd : (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 - 2 : ℝ) = 1 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  refine ⟨wearW.kap, wearW.pr, chance_of wearW_ok, hbd, ?_, ?_⟩
  · exact (boundary_floor_bounded_iff (chance_of wearW_ok) (by norm_num)
      (by norm_num) (by norm_num) hbd (by norm_num) (by norm_num)).mpr
      (by norm_num)
  · rw [boundary_floor_bounded_iff (chance_of wearW_ok) (by norm_num)
      (by norm_num) (by norm_num) hbd (by norm_num) (by norm_num)]
    norm_num

end ReinvestFloor

end CoreClaimsPatient

#print axioms CoreClaimsPatient.wearP_regular
#print axioms CoreClaimsPatient.wearD_base
#print axioms CoreClaimsPatient.wearW_ok
#print axioms CoreClaimsPatient.wear_fails
#print axioms CoreClaimsPatient.wear_numbers
#print axioms CoreClaimsPatient.v_ge_one
#print axioms CoreClaimsPatient.wear_decay
#print axioms CoreClaimsPatient.wear_finite
#print axioms CoreClaimsPatient.claims_patient_NEGATIVE

#print axioms CoreClaimsPatient.dear_above
#print axioms CoreClaimsPatient.want_above_low
#print axioms CoreClaimsPatient.dear_above_witness

#print axioms CoreClaimsPatient.sell_rate_exists_iff
#print axioms CoreClaimsPatient.boundary_no_sell_rate
#print axioms CoreClaimsPatient.all_patient_no_sell_rate
#print axioms CoreClaimsPatient.boundary_low_dsum
#print axioms CoreClaimsPatient.boundary_low_unbounded
#print axioms CoreClaimsPatient.price_one_explicit
#print axioms CoreClaimsPatient.scarce_top_le
#print axioms CoreClaimsPatient.cheap_rate
#print axioms CoreClaimsPatient.scarce_top_ratio
#print axioms CoreClaimsPatient.cheap_above_threshold

#print axioms CoreClaimsPatient.return_floor_dsum
#print axioms CoreClaimsPatient.return_floor_bounded_iff
#print axioms CoreClaimsPatient.patient_return_floor_NEGATIVE
#print axioms CoreClaimsPatient.boundary_return_floor_NEGATIVE
#print axioms CoreClaimsPatient.all_patient_return_floor_NEGATIVE
#print axioms CoreClaimsPatient.selling_floor_bounded_iff
#print axioms CoreClaimsPatient.return_floor_boundary_witness

#print axioms CoreClaimsPatient.floor_rate_threshold_iff
#print axioms CoreClaimsPatient.reinvest_floor_bounded_iff
#print axioms CoreClaimsPatient.boundary_threshold_eq
#print axioms CoreClaimsPatient.boundary_floor_bounded_iff
#print axioms CoreClaimsPatient.all_patient_threshold_ge
#print axioms CoreClaimsPatient.all_patient_floor_bounded_iff
#print axioms CoreClaimsPatient.boundary_reinvest_witness
