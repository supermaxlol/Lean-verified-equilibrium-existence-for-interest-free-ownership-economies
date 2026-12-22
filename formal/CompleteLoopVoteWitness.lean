/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteEffects

/-!
# One economy, two ballots

One economy with three households of the same patience `1/8`. One owns
two thirds of the claims and does not work. Two own one sixth each and
do half of the work each. A cost surge at date 0 doubles the upkeep from
`1/16` to `1/8` of output from date 1 on. The only difference between
the two cases is the ballot: one claim one vote, or one household one
vote.

`votes_change_economy` (**PROVED**): an equilibrium exists under each
ballot, and for every equilibrium of the first and every equilibrium of
the second:

| | votes by claims | one household one vote |
|---|---|---|
| who pays upkeep, dates 0 and 1 | wages, all of it | capital income, all of it |
| net wages at date 0 | 45/16 | 15/4 |
| capital at date 1 | above 1.06 | below 0.86 |
| compute at date 1 | below demand, rent positive | equal to demand, rent zero |
| output at date 1 | above 15 | below 14.5 |
| the owner's claim share at date 1 | below 2/3 | above 2/3 |

The owner's share falls when wages pay: workers who expect to pay a
higher levy later save more. It rises when capital income pays.
-/

namespace CompleteLoopVoteWitness

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers
  CompleteLoopVoteEconomy CompleteLoopVoteBallot CompleteLoopVoteEffects CompleteLoopVoteExistence

/-! ## Common patience -/

section Common

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ} (h : VHyp E alo ahi blo bhi) {z : Path}
  (hz : Consistent E alo ahi z) {b : ℝ} (hb : ∀ j, E.P.β j = b)
include h hz hb

omit [DecidableEq J] in
theorem BA_common (t : ℕ) : BA E.P E.ℓ (aP z) t = b := by
  unfold BA; simp_rw [hb]; rw [← sum_mul, sh_sum (ahyp h hz.box), one_mul]

omit [DecidableEq J] in
theorem ratio_common (t : ℕ) :
    ratio E.P E.ℓ (aP z) t = (1 - b) + b * yT E.P E.ℓ (aP z) (t + 1) := by
  rw [ratio_rec (ahyp h hz.box), BA_common h hz hb]; unfold yT; ring

omit [DecidableEq J] in
theorem capital_common (t : ℕ) : KV E z (t + 1) * ((1 - b) + b * yT E.P E.ℓ (aP z) (t + 1))
    = b * yT E.P E.ℓ (aP z) (t + 1) * fV E z t := by
  rw [← ratio_common h hz hb, KV_succ h hz, BA_common h hz hb, fV_eq h hz]; ring

omit [DecidableEq J] in
/-- Under common patience the gap between claims and labour moves only with
capital income over wealth. -/
theorem claims_common (j : I) (t : ℕ) :
    (xV E z (t + 1) j - E.ℓ j) * yT E.P E.ℓ (aP z) (t + 1)
      = (xV E z t j - E.ℓ j) * yT E.P E.ℓ (aP z) t := by
  have ha := ahyp h hz.box
  have hbp : b ≠ 0 := by
    rw [← hb (Classical.arbitrary I)]; exact (h.reg.β_pos _).ne'
  have hs : sh E.P E.ℓ (aP z) j (t + 1) = sh E.P E.ℓ (aP z) j t := by
    have := sh_succ ha j t
    rw [BA_common h hz hb, hb] at this
    exact mul_right_cancel₀ hbp this
  unfold xV
  rw [claimShare_sub ha, claimShare_sub ha, hs, div_mul_cancel₀ _ (yT_pos ha _).ne',
    div_mul_cancel₀ _ (yT_pos ha _).ne']

end Common

/-! ## The economy -/

/-- Primitives: `Y = 16 K^{1/2} C^{1/4} L^{1/4}`, common patience `1/8`. -/
noncomputable def wP : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 8
  A := 16
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := ![2 / 3, 1 / 6, 1 / 6]
  q := fun _ => 4
  a := fun _ => 1
  cap := fun _ => (15 / 16) ^ 4
  retainedRate := 0
  floorRate := 0

/-- A cost surge at date 0 and nothing after. -/
def surge0 : ℕ → Disturbance := fun t => if t = 0 then Disturbance.costSurge else Disturbance.none

/-- The levy path drawn by the institution. -/
noncomputable def wLam : ℕ → ℝ := lamI (1 / 6400) canonicalInstitutionalState surge0

/-- One household one vote. -/
noncomputable def headRule (I : Type*) [Fintype I] [DecidableEq I] :
    VotingRulesOnMenu.VotingRule I where
  weights := fun _ _ => 1
  quota := 1 / 2
  weights_nonneg := fun _ _ _ => zero_le_one

/-- The economy under a voting rule. -/
noncomputable def wE (r : VotingRulesOnMenu.VotingRule (Fin 3)) : VoteEcon (Fin 3) (Fin 1) (Fin 1) where
  P := wP
  ℓ := ![0, 1 / 2, 1 / 2]
  lam := wLam
  dc := 1 / 20
  bc := 1 / 100
  tlo := 0
  thi := 1
  rule := r

theorem wAdmin (t : ℕ) : adminCost (instPath canonicalInstitutionalState surge0 (t + 1)) = 200 := by
  induction t with
  | zero =>
    show adminCost (successorState canonicalInstitutionalState
      (maintenanceAction canonicalInstitutionalState) Disturbance.costSurge) = 200
    simp [successorState, applyGovernanceAction, disturbedState, adminCost,
      canonicalInstitutionalState]
  | succ t ih =>
    rw [← ih]
    show adminCost (successorState (instPath canonicalInstitutionalState surge0 (t + 1))
      (maintenanceAction (instPath canonicalInstitutionalState surge0 (t + 1))) Disturbance.none) = _
    rfl

theorem wLam_zero : wLam 0 = 1 / 16 := by
  unfold wLam lamI
  have : ((maintenanceAction (instPath canonicalInstitutionalState surge0 0)).funding : ℝ) = 400 := by
    show ((4 * adminCost canonicalInstitutionalState : ℕ) : ℝ) = 400
    norm_num [adminCost, canonicalInstitutionalState]
  rw [this]; norm_num

theorem wLam_succ (t : ℕ) : wLam (t + 1) = 1 / 8 := by
  unfold wLam lamI
  have : ((maintenanceAction (instPath canonicalInstitutionalState surge0 (t + 1))).funding : ℝ)
      = 800 := by
    show ((4 * adminCost (instPath canonicalInstitutionalState surge0 (t + 1)) : ℕ) : ℝ) = 800
    rw [wAdmin]; norm_num
  rw [this]; norm_num

theorem wLam_cases (t : ℕ) : wLam t = 1 / 16 ∨ wLam t = 1 / 8 := by
  cases t with
  | zero => exact Or.inl wLam_zero
  | succ t => exact Or.inr (wLam_succ t)

theorem wP_regular : Regular wP where
  β_pos := fun _ => by norm_num [wP]
  A_pos := by norm_num [wP]
  α_pos := by norm_num [wP]
  α_lt_one := by norm_num [wP]
  δ_le_one := by norm_num [wP]
  K0_pos := by norm_num [wP]
  x0_pos := fun i => by fin_cases i <;> norm_num [wP]
  x0_sum := by simp [wP, Fin.sum_univ_three]; norm_num
  Lbar_pos := by norm_num [wP]
  γ_pos := by norm_num [wP]
  γ_lt_one := by norm_num [wP]
  unitCost_pos := by norm_num [wP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [wP]
  cap_pos := by norm_num [wP]

/-- The conditions hold, whatever the rule, at a quota of at least one half. -/
theorem wE_hyp {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) :
    VHyp (wE r) (3 / 5) (6 / 7) (1 / 8) (1 / 8) where
  reg := wP_regular
  δ_one := rfl
  αγ := by norm_num [wE, wP]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [wE]
  ℓ_sum := by simp [wE, Fin.sum_univ_three]; norm_num
  lam_nonneg := fun t => by
    show 0 ≤ wLam t
    rcases wLam_cases t with e | e <;> rw [e] <;> norm_num
  dc_nonneg := by norm_num [wE]
  dc_lt_one := by norm_num [wE]
  bc_pos := by norm_num [wE]
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [wE]
  thi_le_one := le_rfl
  alo_pos := by norm_num
  alo_le := by norm_num
  ahi_lt_one := by norm_num
  share_lo := fun t => by
    show 3 / 5 * (1 - 1 / 4 - wLam t) ≤ 1 / 2 - 1 * wLam t
    rcases wLam_cases t with e | e <;> rw [e] <;> norm_num
  share_hi := fun t => by
    show 1 / 2 - 0 * wLam t + 1 / 4 ≤ 6 / 7 * (1 - wLam t)
    rcases wLam_cases t with e | e <;> rw [e] <;> norm_num
  wage_ok := fun t => by
    show (1 - 0) * wLam t < 1 - 1 / 2 - 1 / 4
    rcases wLam_cases t with e | e <;> rw [e] <;> norm_num
  blo_nonneg := by norm_num
  β_lo := fun _ => le_rfl
  β_hi := fun _ => le_rfl
  bhi_lt_one := by norm_num
  patient_labour := fun _ _ _ => le_rfl
  start_claims := fun j => by
    unfold yLo
    fin_cases j <;> norm_num [wE, wP]
  quota := hq

/-! ## Numbers -/

theorem wP_compute {K : ℝ} (hK : 0 < K) : computeAt wP K = K ^ (2 / 3 : ℝ) := witY_compute hK
theorem wP_out {K : ℝ} (hK : 0 < K) : outY wP K = 16 * K ^ (2 / 3 : ℝ) := witY_out hK
theorem wP_bse {K : ℝ} (hK : 0 < K) : bse wP K = 16 * K ^ (1 / 2 : ℝ) := witY_bse hK
theorem wP_uc : uc wP = 4 := witY_uc

theorem two_thirds_le {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (h : K ^ 2 ≤ r ^ 3) :
    K ^ (2 / 3 : ℝ) ≤ r := by
  have h1 : (K ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = K ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le, ← Real.rpow_natCast]; norm_num
  exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hr.le (by rw [h1]; exact h)

theorem le_two_thirds {K r : ℝ} (hK : 0 < K) (h : r ^ 3 ≤ K ^ 2) : r ≤ K ^ (2 / 3 : ℝ) := by
  have h1 : (K ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = K ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le, ← Real.rpow_natCast]; norm_num
  exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg hK.le _) (by rw [h1]; exact h)

theorem le_half_pow {K r : ℝ} (h : r ^ 2 ≤ K) : r ≤ K ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le h

theorem le_quarter {C r : ℝ} (hC : 0 < C) (h : r ^ 4 ≤ C) : r ≤ C ^ (1 / 4 : ℝ) := by
  have h1 : (C ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; norm_num
  exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hC.le _) (by rw [h1]; exact h)

section Dates

variable {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) {z : Path}
  (hz : Consistent (wE r) (3 / 5) (6 / 7) z)

theorem K_zero : KV (wE r) z 0 = 1 := rfl

theorem C_zero : CV (wE r) z 0 = (15 / 16) ^ 4 := by
  show capTot wP = _
  unfold capTot; simp [wP]

theorem Y_zero : YV (wE r) z 0 = 15 := by
  unfold YV
  rw [K_zero, C_zero]
  show min (outY wP 1) (bse wP 1 * ((15 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 15
  rw [wP_out one_pos, wP_bse one_pos, Real.one_rpow, Real.one_rpow,
    CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num

theorem rn_zero : rnV (wE r) z 0 = 15 / 4 - 4 * (15 / 16) ^ 4 := by
  have hY := Y_zero (r := r) (z := z)
  unfold YV at hY
  unfold rnV rentC
  rw [hY, K_zero, C_zero]
  show (1 / 4 : ℝ) * 15 - uc wP * min (computeAt wP 1) ((15 / 16) ^ 4) = _
  rw [wP_uc, wP_compute one_pos, Real.one_rpow, min_eq_right (by norm_num)]
  norm_num

include hq hz

theorem y_bounds (t : ℕ) : 21 / 37 ≤ yT (wE r).P (wE r).ℓ (aP z) t ∧
    yT (wE r).P (wE r).ℓ (aP z) t ≤ 21 / 25 := by
  have h := wE_hyp hq
  have := yT_bounds (ahyp h hz.box) h.blo_nonneg h.β_lo h.β_hi h.bhi_lt_one t
  unfold yLo at this
  constructor
  · exact le_trans (by norm_num) this.1
  · exact le_trans this.2 (by norm_num)

theorem y_eq (t : ℕ) : yT (wE r).P (wE r).ℓ (aP z) t
    = z t 0 * (7 / 8 + 1 / 8 * yT (wE r).P (wE r).ℓ (aP z) (t + 1)) := by
  have := ratio_common (wE_hyp hq) hz (b := 1 / 8) (fun _ => rfl) t
  rw [← show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, ← this]; rfl

omit hq hz in
theorem f_zero : fV (wE r) z 0 = 165 / 16 + (15 / 4 - 4 * (15 / 16) ^ 4) - IV (wE r) z 0 := by
  show (1 - 1 / 4 - wLam 0) * YV (wE r) z 0 + (rnV (wE r) z 0 - IV (wE r) z 0) = _
  rw [Y_zero, rn_zero, wLam_zero]; ring

theorem K_one : KV (wE r) z 1 * (7 / 8 + 1 / 8 * yT (wE r).P (wE r).ℓ (aP z) 1)
    = 1 / 8 * yT (wE r).P (wE r).ℓ (aP z) 1 * fV (wE r) z 0 := by
  have := capital_common (wE_hyp hq) hz (b := 1 / 8) (fun _ => rfl) 0
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at this
  exact this

/-- Date 0 investment is small, and capital at date 1 lies in a narrow range. -/
theorem date_one_rough : IV (wE r) z 0 ≤ 3 / 250 ∧ 41 / 50 ≤ KV (wE r) z 1 ∧
    KV (wE r) z 1 ≤ 59 / 50 := by
  have h := wE_hyp hq
  obtain ⟨y1, y2⟩ := y_bounds hq hz 1
  have hK := K_one hq hz
  have hf := f_zero (r := r) (z := z)
  have hI := IV_bounds h hz 0
  have hKp := KV_pos h hz 1
  set y := yT (wE r).P (wE r).ℓ (aP z) 1
  have hK2 : KV (wE r) z 1 ≤ 59 / 50 := by
    by_contra hc
    push Not at hc
    have h1 : fV (wE r) z 0 ≤ 1098 / 100 := by rw [hf]; norm_num; linarith
    nlinarith
  have hI2 : IV (wE r) z 0 ≤ 3 / 250 := by
    rw [hz.invest]
    have h1 : useful (wE r) z 0 ≤ 1 / 100 * max 0 (computeAt wP (KV (wE r) z 1)
        - (1 - 1 / 20) * CV (wE r) z 0) := min_le_right _ _
    have h2 : computeAt wP (KV (wE r) z 1) ≤ 6 / 5 := by
      rw [wP_compute hKp]; exact two_thirds_le hKp (by norm_num) (by nlinarith)
    have h3 : max 0 (computeAt wP (KV (wE r) z 1) - (1 - 1 / 20) * CV (wE r) z 0) ≤ 6 / 5 := by
      refine max_le (by norm_num) ?_
      have := CV_pos h hz 0
      linarith
    have h4 := useful_nonneg h hz 0
    have h5 := (hz.box 0).2.2.1
    nlinarith [h5.1, h5.2]
  refine ⟨hI2, ?_, hK2⟩
  by_contra hc
  push Not at hc
  have h1 : 1096 / 100 ≤ fV (wE r) z 0 := by rw [hf]; norm_num; linarith
  nlinarith

/-- Useful investment at date 0 is positive, and the rent can pay for it. -/
theorem useful_zero : 0 < useful (wE r) z 0 ∧
    (1 - (wE r).dc) * CV (wE r) z 0 ≤ computeAt (wE r).P (KV (wE r) z 1) ∧
    (wE r).bc * (computeAt (wE r).P (KV (wE r) z 1) - (1 - (wE r).dc) * CV (wE r) z 0)
      ≤ rnV (wE r) z 0 := by
  have h := wE_hyp hq
  obtain ⟨-, k1, k2⟩ := date_one_rough hq hz
  have hKp := KV_pos h hz 1
  have h1 : 87 / 100 ≤ computeAt wP (KV (wE r) z 1) := by
    rw [wP_compute hKp]; exact le_two_thirds hKp (by nlinarith)
  have h2 : computeAt wP (KV (wE r) z 1) ≤ 6 / 5 := by
    rw [wP_compute hKp]; exact two_thirds_le hKp (by norm_num) (by nlinarith)
  have hC : (1 - (wE r).dc) * CV (wE r) z 0 = (1 - 1 / 20) * (15 / 16) ^ 4 := by rw [C_zero]; rfl
  have hr := rn_zero (r := r) (z := z)
  have hgap : (1 - (wE r).dc) * CV (wE r) z 0 < computeAt (wE r).P (KV (wE r) z 1) := by
    rw [hC]; exact lt_of_lt_of_le (by norm_num) h1
  refine ⟨lt_min (by rw [hr]; norm_num) (mul_pos h.bc_pos (lt_max_of_lt_right (sub_pos.mpr hgap))),
    hgap.le, ?_⟩
  rw [hr, hC]
  show 1 / 100 * (computeAt wP (KV (wE r) z 1) - _) ≤ _
  norm_num
  linarith

/-- The owner's claims against capital income over wealth. -/
theorem owner_moves : xV (wE r) z 1 0 * yT (wE r).P (wE r).ℓ (aP z) 1
    = 2 / 3 * yT (wE r).P (wE r).ℓ (aP z) 0 := by
  have := claims_common (wE_hyp hq) hz (b := 1 / 8) (fun _ => rfl) 0 0
  have h0 : xV (wE r) z 0 0 = 2 / 3 := claimShare_zero (ahyp (wE_hyp hq) hz.box) 0
  have hl : (wE r).ℓ 0 = 0 := rfl
  rw [h0, hl, sub_zero, sub_zero] at this
  exact this

theorem worker_moves (j : Fin 3) (hj : j ≠ 0) :
    (xV (wE r) z 1 j - 1 / 2) * yT (wE r).P (wE r).ℓ (aP z) 1
      = -(1 / 3) * yT (wE r).P (wE r).ℓ (aP z) 0 ∧ (wE r).ℓ j = 1 / 2 ∧ xV (wE r) z 0 j = 1 / 6 := by
  have := claims_common (wE_hyp hq) hz (b := 1 / 8) (fun _ => rfl) j 0
  have h0 : xV (wE r) z 0 j = 1 / 6 := by
    refine (claimShare_zero (ahyp (wE_hyp hq) hz.box) j).trans ?_
    show wP.x0 j = 1 / 6
    fin_cases j
    · exact absurd rfl hj
    · simp [wP]
    · simp [wP]
  have hl : (wE r).ℓ j = 1 / 2 := by
    fin_cases j
    · exact absurd rfl hj
    · simp [wE]
    · simp [wE]
  rw [h0, hl] at this
  refine ⟨by rw [this]; norm_num, hl, h0⟩

end Dates

/-! ## Votes by claims -/

/-- One claim one vote. -/
noncomputable abbrev shareE : VoteEcon (Fin 3) (Fin 1) (Fin 1) := wE VotingRulesOnMenu.majorityRule
/-- One household one vote. -/
noncomputable abbrev headE : VoteEcon (Fin 3) (Fin 1) (Fin 1) := wE (headRule (Fin 3))

theorem share_hyp : VHyp shareE (3 / 5) (6 / 7) (1 / 8) (1 / 8) :=
  wE_hyp (by norm_num [VotingRulesOnMenu.majorityRule])
theorem head_hyp : VHyp headE (3 / 5) (6 / 7) (1 / 8) (1 / 8) := wE_hyp (by norm_num [headRule])

/-- The owner alone is decisive when it holds more than half of the claims. -/
theorem owner_decisive {z : Path} (hz : Consistent shareE (3 / 5) (6 / 7) z) (t : ℕ)
    (hx : 1 / 2 < xV shareE z t 0) :
    VotingPower.Decisive (shareE.rule.weights (xV shareE z t)) shareE.rule.quota {0} := by
  have h1 : ∑ k, xV shareE z t k = 1 := claimShare_sum (ahyp share_hyp hz.box) t
  unfold VotingPower.Decisive VotingPower.weight
  show 1 / 2 * ∑ k, xV shareE z t k < ∑ k ∈ {0}, xV shareE z t k
  rw [h1, sum_singleton]; linarith

set_option maxHeartbeats 800000 in
theorem share_date {z : Path} (hz : IsVoteEq shareE (3 / 5) (6 / 7) z) :
    z 0 1 = 0 ∧ z 1 1 = 0 ∧ wV shareE z 0 = 45 / 16 ∧ 53 / 50 < KV shareE z 1 ∧
    CV shareE z 1 < computeAt shareE.P (KV shareE z 1) ∧ 0 < rnV shareE z 1 ∧
    15 < YV shareE z 1 ∧ xV shareE z 1 0 < 2 / 3 := by
  have hq : (1 : ℝ) / 2 ≤ (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota := le_rfl
  have h := share_hyp
  have hc := hz.toConsistent
  have hx0 : xV shareE z 0 0 = 2 / 3 := claimShare_zero (ahyp h hc.box) 0
  have hd0 := owner_decisive hc 0 (by rw [hx0]; norm_num)
  have hl0 : shareE.ℓ 0 = 0 := rfl
  have hlam0 : shareE.lam 0 = 1 / 16 := wLam_zero
  have hlam1 : shareE.lam 1 = 1 / 8 := wLam_succ 0
  have t0 : z 0 1 = 0 := split_bottom h hz 0 (by rw [hlam0]; norm_num) hd0 fun j hj => by
    rw [mem_singleton.mp hj, hl0, hx0]; norm_num
  obtain ⟨y1, y1'⟩ := y_bounds hq hc 1
  obtain ⟨y2, y2'⟩ := y_bounds hq hc 2
  have e0 := y_eq hq hc 0
  have e1 := y_eq hq hc 1
  obtain ⟨hI, k1, k2⟩ := date_one_rough hq hc
  have hIn := (IV_bounds h hc 0).1
  have hf0 := f_zero (r := VotingRulesOnMenu.majorityRule) (z := z)
  have hf0p := fV_pos h hc 0
  -- the capital income share at date 0
  have s0 := hc.share 0
  have c0 : capV shareE z 0 = 15 / 2 + (15 / 4 - 4 * (15 / 16) ^ 4) - IV shareE z 0 := by
    show (1 / 2 - z 0 1 * shareE.lam 0) * YV shareE z 0 + (rnV shareE z 0 - IV shareE z 0) = _
    rw [t0, Y_zero, rn_zero]; ring
  rw [hf0, c0] at s0
  have a0lo : 8 / 11 ≤ z 0 0 := by norm_num at s0; nlinarith
  have a0hi : z 0 0 ≤ 3 / 4 := by norm_num at s0; nlinarith
  have own := owner_moves hq hc
  set Y0 := yT shareE.P shareE.ℓ (aP z) 0
  set Y1 := yT shareE.P shareE.ℓ (aP z) 1
  set Y2 := yT shareE.P shareE.ℓ (aP z) (1 + 1)
  have hx1 : 1 / 2 < xV shareE z 1 0 := by
    by_contra hcon
    push Not at hcon
    have : xV shareE z 1 0 * Y1 ≤ 1 / 2 * Y1 := mul_le_mul_of_nonneg_right hcon (by linarith)
    have h2 : 8 / 11 * (7 / 8 + 1 / 8 * Y1) ≤ Y0 := by
      rw [e0]; exact mul_le_mul_of_nonneg_right a0lo (by linarith)
    linarith
  have t1 : z 1 1 = 0 := split_bottom h hz 1 (by rw [hlam1]; norm_num) (owner_decisive hc 1 hx1)
    fun j hj => by rw [mem_singleton.mp hj, hl0]; linarith
  -- the capital income share at date 1
  have s1 := hc.share 1
  have hY1p := YV_pos h hc 1
  have hr1 := IV_bounds h hc 1
  have f1 : fV shareE z 1 = 5 / 8 * YV shareE z 1 + (rnV shareE z 1 - IV shareE z 1) := by
    show (1 - 1 / 4 - shareE.lam 1) * YV shareE z 1 + (rnV shareE z 1 - IV shareE z 1) = _
    rw [hlam1]; norm_num
  have c1 : capV shareE z 1 = 1 / 2 * YV shareE z 1 + (rnV shareE z 1 - IV shareE z 1) := by
    show (1 / 2 - z 1 1 * shareE.lam 1) * YV shareE z 1 + (rnV shareE z 1 - IV shareE z 1) = _
    rw [t1]; ring
  rw [f1, c1] at s1
  have a1 : 4 / 5 ≤ z 1 0 := by nlinarith [hr1.2]
  have hy1 : 756 / 1000 ≤ Y1 := by
    rw [e1]
    calc (756 : ℝ) / 1000 ≤ 4 / 5 * (7 / 8 + 1 / 8 * (21 / 37)) := by norm_num
      _ ≤ _ := mul_le_mul a1 (by linarith) (by norm_num) (by linarith)
  have hK1 : 53 / 50 < KV shareE z 1 := by
    have hK := K_one hq hc
    have hf1 : 1096 / 100 ≤ fV shareE z 0 := by rw [hf0]; norm_num; linarith
    by_contra hcon
    push Not at hcon
    change KV shareE z 1 * (7 / 8 + 1 / 8 * Y1) = 1 / 8 * Y1 * fV shareE z 0 at hK
    nlinarith
  obtain ⟨hJ, -, -⟩ := useful_zero hq hc
  obtain ⟨hsc, hrn⟩ := owners_keep_scarce h hz 0 hJ hd0 fun j hj => by rw [mem_singleton.mp hj]; exact hl0
  have hKp := KV_pos h hc 1
  have hCp := CV_pos h hc 1
  refine ⟨t0, t1, ?_, hK1, hsc, hrn, ?_, ?_⟩
  · show (1 - 1 / 2 - 1 / 4 - (1 - z 0 1) * shareE.lam 0) * YV shareE z 0 = 45 / 16
    rw [t0, hlam0, Y_zero]; norm_num
  · have hC1 : (12 / 13 : ℝ) ^ 4 ≤ CV shareE z 1 := by
      have : CV shareE z 1 = (1 - 1 / 20) * CV shareE z 0 + IV shareE z 0 / (1 / 100) := rfl
      rw [this, C_zero]
      have : 0 ≤ IV shareE z 0 / (1 / 100) := div_nonneg hIn (by norm_num)
      norm_num at this ⊢
      linarith
    have e : YV shareE z 1 = bse wP (KV shareE z 1) * CV shareE z 1 ^ (1 / 4 : ℝ) :=
      outC_binding wP_regular hCp hKp hsc.le
    rw [e, wP_bse hKp]
    have q1 : 1029 / 1000 ≤ KV shareE z 1 ^ (1 / 2 : ℝ) := le_half_pow (by norm_num; linarith)
    have q2 := le_quarter hCp hC1
    calc (15 : ℝ) < 16 * (1029 / 1000) * (12 / 13) := by norm_num
      _ ≤ _ := by gcongr
  · by_contra hcon
    push Not at hcon
    have h1 : 2 / 3 * Y1 ≤ xV shareE z 1 0 * Y1 := mul_le_mul_of_nonneg_right hcon (by linarith)
    have h2 : Y0 ≤ 3 / 4 * (7 / 8 + 1 / 8 * Y1) := by
      rw [e0]; exact mul_le_mul_of_nonneg_right a0hi (by linarith)
    linarith

/-! ## One household one vote -/

theorem workers_decisive (z : Path) (t : ℕ) :
    VotingPower.Decisive (headE.rule.weights (xV headE z t)) headE.rule.quota {1, 2} := by
  unfold VotingPower.Decisive VotingPower.weight
  show 1 / 2 * ∑ _k : Fin 3, (1 : ℝ) < ∑ _k ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ)
  rw [sum_const, sum_const, show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
  norm_num

set_option maxHeartbeats 800000 in
theorem head_date {z : Path} (hz : IsVoteEq headE (3 / 5) (6 / 7) z) :
    z 0 1 = 1 ∧ z 1 1 = 1 ∧ wV headE z 0 = 15 / 4 ∧ KV headE z 1 < 43 / 50 ∧
    CV headE z 1 = computeAt headE.P (KV headE z 1) ∧ rnV headE z 1 = 0 ∧
    YV headE z 1 < 29 / 2 ∧ 2 / 3 < xV headE z 1 0 := by
  have hq : (1 : ℝ) / 2 ≤ (headRule (Fin 3)).quota := le_rfl
  have h := head_hyp
  have hc := hz.toConsistent
  have hlam0 : headE.lam 0 = 1 / 16 := wLam_zero
  have hlam1 : headE.lam 1 = 1 / 8 := wLam_succ 0
  have hmem : ∀ j ∈ ({1, 2} : Finset (Fin 3)), j ≠ 0 := by decide
  have t0 : z 0 1 = 1 := split_top h hz 0 (by rw [hlam0]; norm_num) (workers_decisive z 0)
    fun j hj => by
      obtain ⟨-, hl, hx⟩ := worker_moves hq hc j (hmem j hj)
      rw [hl, hx]; norm_num
  obtain ⟨y0, y0'⟩ := y_bounds hq hc 0
  obtain ⟨y1, y1'⟩ := y_bounds hq hc 1
  obtain ⟨y2, y2'⟩ := y_bounds hq hc 2
  have e0 := y_eq hq hc 0
  have e1 := y_eq hq hc 1
  have t1 : z 1 1 = 1 := split_top h hz 1 (by rw [hlam1]; norm_num) (workers_decisive z 1)
    fun j hj => by
      obtain ⟨hm, hl, -⟩ := worker_moves hq hc j (hmem j hj)
      rw [hl]
      by_contra hcon
      push Not at hcon
      nlinarith
  obtain ⟨hI, k1, k2⟩ := date_one_rough hq hc
  have hIn := (IV_bounds h hc 0).1
  have hf0 := f_zero (r := headRule (Fin 3)) (z := z)
  have s0 := hc.share 0
  have c0 : capV headE z 0 = 105 / 16 + (15 / 4 - 4 * (15 / 16) ^ 4) - IV headE z 0 := by
    show (1 / 2 - z 0 1 * headE.lam 0) * YV headE z 0 + (rnV headE z 0 - IV headE z 0) = _
    rw [t0, hlam0, Y_zero, rn_zero]; ring
  rw [hf0, c0] at s0
  have a0lo : 7 / 11 ≤ z 0 0 := by norm_num at s0; nlinarith
  have hKp := KV_pos h hc 1
  obtain ⟨hJ, hgap, hpay⟩ := useful_zero hq hc
  -- the return at date 1 is bounded, so workers gain from building
  have hY1 := YV_pos h hc 1
  have hr1 := IV_bounds h hc 1
  have hrle : rnV headE z 1 ≤ 1 / 4 * YV headE z 1 :=
    rentC_le wP_regular (CV_pos h hc 1) hKp
  have hYle : YV headE z 1 ≤ 16 * (6 / 5) := by
    refine le_trans (min_le_left _ _) ?_
    show outY wP (KV headE z 1) ≤ _
    rw [wP_out hKp]
    have := two_thirds_le hKp (show (0 : ℝ) < 6 / 5 by norm_num) (by nlinarith)
    linarith
  have hcapV : capV headE z 1 ≤ 5 / 8 * YV headE z 1 := by
    show (1 / 2 - z 1 1 * headE.lam 1) * YV headE z 1 + (rnV headE z 1 - IV headE z 1) ≤ _
    rw [t1, hlam1]; linarith [hr1.1]
  have hR : RV headE z 1 ≤ 20 := by
    unfold RV; rw [div_le_iff₀ hKp]; nlinarith
  have hfull : z 0 2 = 1 := workers_build_full h hz 0 hJ (workers_decisive z 0) fun j hj => by
    obtain ⟨hm, hl, hx⟩ := worker_moves hq hc j (hmem j hj)
    rw [hl, hx]
    show 1 / 6 * (1 / 100 * RV headE z 1) < uc wP * (1 / 2 * (1 - 1 / 2 - 1 / 4 - (1 - z 1 1) * headE.lam 1)
      - xV headE z 1 j * (1 - 1 / 2 - 1 / 4 + z 1 1 * headE.lam 1))
    rw [t1, hlam1, wP_uc]
    have hy : 7 / 11 * (7 / 8 + 1 / 8 * yT headE.P headE.ℓ (aP z) 1) ≤ yT headE.P headE.ℓ (aP z) 0 := by
      rw [e0]; exact mul_le_mul_of_nonneg_right a0lo (by linarith)
    have hx1 : xV headE z 1 j ≤ 13 / 50 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith
  obtain ⟨hCD, hrz⟩ := full_meets_demand (h := h) (hz := hz) 0 hfull hgap hpay
  have hI1 : IV headE z 1 = 0 := le_antisymm (hrz ▸ hr1.2) hr1.1
  have s1 := hc.share 1
  have f1 : fV headE z 1 = 5 / 8 * YV headE z 1 := by
    show (1 - 1 / 4 - headE.lam 1) * YV headE z 1 + (rnV headE z 1 - IV headE z 1) = _
    rw [hlam1, hI1]
    change rnV headE z 1 = 0 at hrz
    rw [hrz]; ring
  have c1 : capV headE z 1 = 3 / 8 * YV headE z 1 := by
    show (1 / 2 - z 1 1 * headE.lam 1) * YV headE z 1 + (rnV headE z 1 - IV headE z 1) = _
    change rnV headE z 1 = 0 at hrz
    rw [t1, hlam1, hI1, hrz]; ring
  rw [f1, c1] at s1
  have a1 : z 1 0 = 3 / 5 := by
    have : (z 1 0 - 3 / 5) * YV headE z 1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hY1.ne'
  have own := owner_moves hq hc
  have hy1 : yT headE.P headE.ℓ (aP z) 1 ≤ 147 / 250 := by rw [e1, a1]; linarith
  have hK1 : KV headE z 1 < 43 / 50 := by
    have hK := K_one hq hc
    have hf1 : fV headE z 0 ≤ 1098 / 100 := by rw [hf0]; norm_num; linarith
    by_contra hcon
    push Not at hcon
    change KV headE z 1 * (7 / 8 + 1 / 8 * yT headE.P headE.ℓ (aP z) 1)
      = 1 / 8 * yT headE.P headE.ℓ (aP z) 1 * fV headE z 0 at hK
    nlinarith
  refine ⟨t0, t1, ?_, hK1, hCD, hrz, ?_, ?_⟩
  · show (1 - 1 / 2 - 1 / 4 - (1 - z 0 1) * headE.lam 0) * YV headE z 0 = 15 / 4
    rw [t0, Y_zero]; norm_num
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    show outY wP (KV headE z 1) < _
    rw [wP_out hKp]
    have := two_thirds_le hKp (show (0 : ℝ) < 905 / 1000 by norm_num) (by nlinarith)
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 : xV headE z 1 0 * yT headE.P headE.ℓ (aP z) 1
        ≤ 2 / 3 * yT headE.P headE.ℓ (aP z) 1 := mul_le_mul_of_nonneg_right hcon (by linarith)
    have hy : 7 / 11 * (7 / 8 + 1 / 8 * yT headE.P headE.ℓ (aP z) 1) ≤ yT headE.P headE.ℓ (aP z) 0 := by
      rw [e0]; exact mul_le_mul_of_nonneg_right a0lo (by linarith)
    linarith

/-- **The ballot changes the economy (PROVED).** Same primitives, same
upkeep, same shocks. An equilibrium exists under each ballot, and every
equilibrium of one differs from every equilibrium of the other in who
pays, in capital, in compute, in output and in ownership. Voters take
coming returns, wages and votes as given, and look one date ahead on
investment. -/
theorem votes_change_economy :
    (∃ z, IsVoteEq shareE (3 / 5) (6 / 7) z) ∧ (∃ z, IsVoteEq headE (3 / 5) (6 / 7) z) ∧
    ∀ zs, IsVoteEq shareE (3 / 5) (6 / 7) zs → ∀ zh, IsVoteEq headE (3 / 5) (6 / 7) zh →
      -- the levy: wages under votes by claims, capital income under equal votes
      (zs 0 1 = 0 ∧ zs 1 1 = 0) ∧ (zh 0 1 = 1 ∧ zh 1 1 = 1) ∧
      (wV shareE zs 0 = 45 / 16 ∧ wV headE zh 0 = 15 / 4) ∧
      -- capital
      (53 / 50 < KV shareE zs 1 ∧ KV headE zh 1 < 43 / 50) ∧
      -- compute: scarce with a rent, or built up to demand with none
      (CV shareE zs 1 < computeAt shareE.P (KV shareE zs 1) ∧ 0 < rnV shareE zs 1) ∧
      (CV headE zh 1 = computeAt headE.P (KV headE zh 1) ∧ rnV headE zh 1 = 0) ∧
      -- output
      (15 < YV shareE zs 1 ∧ YV headE zh 1 < 29 / 2) ∧
      -- ownership: the owner started with two thirds
      (xV shareE zs 0 0 = 2 / 3 ∧ xV headE zh 0 0 = 2 / 3) ∧
      (xV shareE zs 1 0 < 2 / 3 ∧ 2 / 3 < xV headE zh 1 0) := by
  refine ⟨vote_equilibrium_exists share_hyp fun j => continuous_apply j,
    vote_equilibrium_exists head_hyp fun _ => continuous_const, fun zs hs zh hh => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := share_date hs
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := head_date hh
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, a6⟩, ⟨b5, b6⟩, ⟨a7, b7⟩,
    ⟨claimShare_zero (ahyp share_hyp hs.box) 0, claimShare_zero (ahyp head_hyp hh.box) 0⟩, ⟨a8, b8⟩⟩

end CompleteLoopVoteWitness

#print axioms CompleteLoopVoteWitness.BA_common
#print axioms CompleteLoopVoteWitness.ratio_common
#print axioms CompleteLoopVoteWitness.capital_common
#print axioms CompleteLoopVoteWitness.claims_common
#print axioms CompleteLoopVoteWitness.wAdmin
#print axioms CompleteLoopVoteWitness.wLam_zero
#print axioms CompleteLoopVoteWitness.wLam_succ
#print axioms CompleteLoopVoteWitness.wLam_cases
#print axioms CompleteLoopVoteWitness.wP_regular
#print axioms CompleteLoopVoteWitness.wE_hyp
#print axioms CompleteLoopVoteWitness.wP_compute
#print axioms CompleteLoopVoteWitness.wP_out
#print axioms CompleteLoopVoteWitness.wP_bse
#print axioms CompleteLoopVoteWitness.wP_uc
#print axioms CompleteLoopVoteWitness.two_thirds_le
#print axioms CompleteLoopVoteWitness.le_two_thirds
#print axioms CompleteLoopVoteWitness.le_half_pow
#print axioms CompleteLoopVoteWitness.le_quarter
#print axioms CompleteLoopVoteWitness.K_zero
#print axioms CompleteLoopVoteWitness.C_zero
#print axioms CompleteLoopVoteWitness.Y_zero
#print axioms CompleteLoopVoteWitness.rn_zero
#print axioms CompleteLoopVoteWitness.y_bounds
#print axioms CompleteLoopVoteWitness.y_eq
#print axioms CompleteLoopVoteWitness.f_zero
#print axioms CompleteLoopVoteWitness.K_one
#print axioms CompleteLoopVoteWitness.date_one_rough
#print axioms CompleteLoopVoteWitness.useful_zero
#print axioms CompleteLoopVoteWitness.owner_moves
#print axioms CompleteLoopVoteWitness.worker_moves
#print axioms CompleteLoopVoteWitness.share_hyp
#print axioms CompleteLoopVoteWitness.head_hyp
#print axioms CompleteLoopVoteWitness.owner_decisive
#print axioms CompleteLoopVoteWitness.share_date
#print axioms CompleteLoopVoteWitness.workers_decisive
#print axioms CompleteLoopVoteWitness.head_date
#print axioms CompleteLoopVoteWitness.votes_change_economy
