/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreClaimsPrice
import CompleteLoopPatientOwner

/-!
# A patient owner in the market for claims: the condition cannot be dropped

Status: NEGATIVE (in progress on this branch).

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
  CoreClaimsForever CoreClaimsPrice CrraGeneralSigma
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
    rw [outY_wear_eq (by norm_num)]
    have hT := T1_range
    have h1 : (18 : ℝ) ^ (1 / 99 : ℝ) ≤ 9 / 8 := by
      rw [← Real.rpow_le_rpow_iff (z := 99) (by norm_num) (by norm_num) (by norm_num),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 18)]
      norm_num
    nlinarith [hT.1, hT.2, Real.rpow_pos_of_pos (show (0 : ℝ) < 18 by norm_num) (1 / 99 : ℝ)]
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
    rw [← Real.rpow_le_rpow_iff (z := 99) (by norm_num) (by norm_num) (by norm_num),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  nlinarith [T1_range.1, Real.rpow_pos_of_pos hK0 (1 / 99 : ℝ)]

section Alloc

variable {c : ℝ} {z : Plan (IHist Bool)} {v : IHist Bool → ℝ} {a : Fin 2 → IHist Bool → ℝ}

theorem ain_houseM_root (j : Fin 2) (p : IHist Bool → ℝ) {n : IHist Bool}
    (hn : (itree Bool).par n = none) : ain (houseM wearW c) j p n = 1 / 2 := by
  unfold ain houseM frameM frame
  rw [hn]
  norm_num [wearW, wearD, wearP, patP]

theorem ain_houseM_child (j : Fin 2) (p : IHist Bool → ℝ) (n : IHist Bool) (s : Bool) :
    ain (houseM wearW c) j p (ich n s) = p n := by
  unfold ain houseM frameM frame
  rw [show (wearW.full c).tr.par (ich n s) = some n from ipar_ich n s]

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
        norm_num [wearW, wearD]
      rw [hy] at hpos
      have ha := (hA.limits 1 (ich m true)).1
      nlinarith [hpos, ha]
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
    norm_num [wearW, wearD]
  rw [hy] at hpos
  have ha := (hA.limits 1 (ich n false)).1
  nlinarith [hpos, ha]

theorem yM_one (n : IHist Bool) : yM wearW c z v 1 n = 0 := by
  unfold yM numsM
  norm_num [wearW, wearD]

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
  nlinarith [hpos, ha, hain, mul_pos (show (0 : ℝ) < 1 by norm_num) hain]

theorem vIn_pos_wear (hA : AllocF wearW c z v a) (n : IHist Bool) :
    0 < vIn (wearW.full c) plain v n := by
  unfold vIn
  rcases hq : (wearW.full c).tr.par n with _ | m
  · norm_num [wearW, wearD, wearP, patP]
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
    norm_num [wearW, wearD, wearP, patP]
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
    have h2 : computeAt wearP 18 = outY wearP 18 := by linarith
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
    linarith
  have hbase : baseN (wearW.full c) z n = 0 := by
    unfold baseN
    have h1 : (wearW.full c).cl n = c := rfl
    have h2 : (wearW.full c).bc = 100 := rfl
    rw [h1, h2, max_eq_left (by linarith : c - wearCap c z n ≤ 0), mul_zero]
  have htop : topN (wearW.full c) plain z n = 0 := by
    unfold topN
    rw [hrn]
    refine min_eq_left ?_
    positivity
  have hiN : iN (wearW.full c) plain z n = 0 := by
    unfold iN spN
    rw [ite_eq_left (inner_full n), hbase, htop]
    ring
  have hY : yN (wearW.full c) plain z n = outY wearP (wearK c z n) := by
    unfold yN wearK wearCap at *
    refine le_antisymm (wearD_base.mreg.Y_le_top hC hK) ?_
    refine (wearD_base.top.full hK).trans ?_
    exact wearD_base.mreg.Y_mono (wearD_base.mreg.D_pos hK) hDle hC le_rfl
  have hτ : z n 2 = 0 := by
    have h1 := hA.split_mem n
    norm_num [wearW, wearD] at h1
    linarith [h1.1, h1.2]
  have hold : oldN (wearW.full c) plain plain z v n
      = min (v n) (1 / 10 * wearK c z n) := by
    unfold oldN restN wearK
    rw [ite_eq_left (inner_full n), ite_eq_right (by norm_num [wearW] : (wearW.full c).kap n ≠ 0)]
    norm_num [plain, wearW, wearD, wearP]
  have hpay : payN (wearW.full c) plain plain z v n
      = 1 / 100 * outY wearP (wearK c z n) + min (v n) (1 / 10 * wearK c z n) := by
    unfold payN
    rw [hrn, hiN, hold, hY, hτ]
    norm_num [wearW, wearD, wearP, patP]
    ring
  have hwage : yM wearW c z v 0 n
      = (98 / 100 - fear (ihl n)) * outY wearP (wearK c z n) := by
    unfold yM numsM wgN
    rw [hY, hτ]
    norm_num [wearW, wearD, wearP, patP, fixedL]
    ring
  have hclear : v n = a 0 n + a 1 n := by
    rw [hA.clear n, Fin.sum_univ_two]
  have hcapital : z n 0 = max (v n) (1 / 10 * wearK c z n) := by
    rw [hA.capital n]
    unfold nextK restN wearK
    rw [ite_eq_right (by norm_num [wearW] : (wearW.full c).kap n ≠ 0)]
    norm_num [plain, wearW, wearD, wearP]
  have hbuild : z n 1 = wearCap c z n := by
    rw [hA.build n]
    unfold capOut wearCap
    rw [ite_eq_left (inner_full n), hiN]
    norm_num [wearW, wearD]
  have heaten : cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 0 (a 0) n
        + cN (houseM wearW c) (rM wearW c z v) (yM wearW c z v) 1 (a 1) n
      = payN (wearW.full c) plain plain z v n + yM wearW c z v 0 n - v n := by
    unfold cN
    rw [yM_one]
    have hain := ain_sum hA n
    have hv := vIn_pos_wear hA n
    have hr : rM wearW c z v n
        = payN (wearW.full c) plain plain z v n / vIn (wearW.full c) plain v n := rfl
    rw [hr]
    field_simp
    linarith [hain, hclear]
  exact ⟨hK, hK18, hcap, hY, hpay, hwage, hclear, hcapital, hbuild, heaten⟩

/-- Capital and capacity stay in bounds at every node. -/
theorem wear_bounds (hA : AllocF wearW c z v a) (hc : c ≤ 81) (n : IHist Bool) :
    0 < wearK c z n ∧ wearK c z n ≤ 18 ∧ 81 ≤ wearCap c z n := by
  refine (itree Bool).induction
    (fun n => 0 < wearK c z n ∧ wearK c z n ≤ 18 ∧ 81 ≤ wearCap c z n)
    (fun n hn => ?_) (fun n m hn ih => ?_) n
  · have hK : wearK c z n = 1 := by
      unfold wearK kN
      rw [hn]
      norm_num [wearW, wearD, wearP, patP]
    have hC : wearCap c z n = 81 := by
      unfold wearCap cap
      rw [hn]
      norm_num [wearW, wearD, wearP, patP, capTot]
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
      rw [hn]
      rfl
    have hCn : wearCap c z n = wearCap c z m := by
      unfold wearCap cap
      rw [hn, hN.buildcap]
    rw [hKn, hCn]
    exact ⟨hz0pos, by linarith, hcap⟩

end Numbers

end CoreClaimsPatient

#print axioms CoreClaimsPatient.wearP_regular
#print axioms CoreClaimsPatient.wearD_base
#print axioms CoreClaimsPatient.wearW_ok
#print axioms CoreClaimsPatient.wear_fails
