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

end CoreClaimsPatient

#print axioms CoreClaimsPatient.wearP_regular
#print axioms CoreClaimsPatient.wearD_base
#print axioms CoreClaimsPatient.wearW_ok
#print axioms CoreClaimsPatient.wear_fails
