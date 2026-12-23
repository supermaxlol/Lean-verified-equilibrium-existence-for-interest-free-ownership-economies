/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteCRRAChain

/-!
# One CRRA economy, two ballots, and a quota that is too low

Three households with curvature `2` and patience `1/128`. Half of capital
wears out each date. One owner holds `5/9` of the claims and does not work.
Two workers hold `2/9` each and do half of the work each. Upkeep takes
`1/16` of output. Only the ballot differs.

`votes_change_crra_economy` (**PROVED**): an equilibrium exists under each
ballot, the milestone chain closes on it, and on every equilibrium:

| | votes by claims | one household one vote |
|---|---|---|
| who pays the upkeep at date 0 | wages, all of it | capital income, all of it |
| net wages at date 0 | 45 | 60 |
| what the owner owes at date 0 | 0 | 25/3 |
| compute at date 1 | below demand, rent positive | equal to demand, no rent |

`low_quota_NEGATIVE`: drop only the quota of one half. With a quota of one
quarter every other condition holds and there is no vote equilibrium,
because the owner and the workers can each overturn the other.
-/

namespace CompleteLoopVoteCRRAWitness

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopRationed CompleteLoopJoins CompleteLoopCRRADated
  CompleteLoopVoteEconomy CompleteLoopVoteHouseholds CompleteLoopVoteBallot
  CompleteLoopVoteMarket CompleteLoopVoteCRRA CompleteLoopVoteCRRAExistence CompleteLoopVoteCRRAChain

open CompleteLoopSavingWorkers hiding Om Fj Hw
open CompleteLoopProduction hiding res

/-! ## The economy -/

/-- Primitives: `Y = 256 K^{1/2} C^{1/4} L^{1/4}`, half of capital wears out
each date, patience `1/128` for everyone. -/
noncomputable def vP : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 128
  A := 256
  α := 1 / 2
  γ := 1 / 4
  δ := 1 / 2
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := ![5 / 9, 2 / 9, 2 / 9]
  q := fun _ => 64
  a := fun _ => 1
  cap := fun _ => (15 / 16) ^ 4
  retainedRate := 0
  floorRate := 0

/-- No surge at any date. -/
def quiet : ℕ → Disturbance := fun _ => Disturbance.none

/-- The levy path drawn by the institution. -/
noncomputable def vLam : ℕ → ℝ := lamI (1 / 6400) canonicalInstitutionalState quiet

/-- The economy under a voting rule: curvature `2`, one owner who does not
work, two workers, a menu from all on wages to all on capital income. -/
noncomputable def cE (r : VotingRulesOnMenu.VotingRule (Fin 3)) : CEcon (Fin 3) (Fin 1) (Fin 1) where
  P := vP
  ℓ := ![0, 1 / 2, 1 / 2]
  lam := vLam
  dc := 1 / 4
  bc := 1 / 500
  tlo := 0
  thi := 1
  rule := r
  σ := fun _ => 2
  cl := (7 / 16) ^ 4
  prod := fixedL vP

/-- The bounds: capital between `1/64` and `46656`. -/
noncomputable def vb : Bds where
  m := 1 / 64
  M := 46656
  ch := 1296
  Rlo := 18 / 25
  Rhi := 769
  k := 1 / 81
  ρlo := 1 / 314
  r := 1 / 9
  alo := 7 / 11

theorem vAdmin (t : ℕ) : adminCost (instPath canonicalInstitutionalState quiet t) = 100 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih]; rfl

theorem vLam_eq (t : ℕ) : vLam t = 1 / 16 := by
  unfold vLam lamI
  have : ((maintenanceAction (instPath canonicalInstitutionalState quiet t)).funding : ℝ)
      = 400 := by
    show ((4 * adminCost (instPath canonicalInstitutionalState quiet t) : ℕ) : ℝ) = 400
    rw [vAdmin]; norm_num
  rw [this]; norm_num

theorem vP_regular : Regular vP where
  β_pos := fun _ => by norm_num [vP]
  A_pos := by norm_num [vP]
  α_pos := by norm_num [vP]
  α_lt_one := by norm_num [vP]
  δ_le_one := by norm_num [vP]
  K0_pos := by norm_num [vP]
  x0_pos := fun i => by fin_cases i <;> norm_num [vP]
  x0_sum := by simp [vP, Fin.sum_univ_three]; norm_num
  Lbar_pos := by norm_num [vP]
  γ_pos := by norm_num [vP]
  γ_lt_one := by norm_num [vP]
  unitCost_pos := by norm_num [vP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [vP]
  cap_pos := by norm_num [vP]

theorem vP_uc : uc vP = 64 := by simp [uc, vP, JointComputeFactorChoice.unitCost]

theorem vP_compute {K : ℝ} (hK : 0 < K) : computeAt vP K = K ^ (2 / 3 : ℝ) := by
  unfold computeAt FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
  rw [vP_uc]
  simp only [vP, Real.one_rpow, mul_one]
  rw [show (1 / 4 : ℝ) * (256 * K ^ (1 / 2 : ℝ)) / 64 = K ^ (1 / 2 : ℝ) by ring,
    ← Real.rpow_mul hK.le]
  norm_num

theorem vP_out {K : ℝ} (hK : 0 < K) : outY vP K = 256 * K ^ (2 / 3 : ℝ) := by
  unfold outY
  rw [vP_compute hK]
  unfold FirmOptimalComputeDemand.base
  simp only [vP, Real.one_rpow, mul_one]
  rw [← Real.rpow_mul hK.le, mul_assoc, ← Real.rpow_add hK]
  norm_num

theorem vP_bse (K : ℝ) : bse vP K = 256 * K ^ (1 / 2 : ℝ) := by
  unfold bse FirmOptimalComputeDemand.base
  simp [vP]

theorem quarter (p : ℝ) (hp : 0 < p) : (p ^ 4) ^ (1 / 4 : ℝ) = p := by
  rw [CompleteLoopProduction.cube_rpow hp]; norm_num

theorem vP_cap : capTot vP = (15 / 16) ^ 4 := by unfold capTot; simp [vP]

theorem m_half : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
  rw [show (1 / 64 : ℝ) = (1 / 8) ^ (2 : ℕ) by norm_num,
    CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num
theorem m_two_thirds : (1 / 64 : ℝ) ^ (2 / 3 : ℝ) = 1 / 16 := by
  rw [show (1 / 64 : ℝ) = (1 / 4) ^ (3 : ℕ) by norm_num,
    CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num
theorem M_half : (46656 : ℝ) ^ (1 / 2 : ℝ) = 216 := by
  rw [show (46656 : ℝ) = 216 ^ (2 : ℕ) by norm_num,
    CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num
theorem M_two_thirds : (46656 : ℝ) ^ (2 / 3 : ℝ) = 1296 := by
  rw [show (46656 : ℝ) = 36 ^ (3 : ℕ) by norm_num,
    CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num

/-- Output at the corners. -/
theorem out_m : outC vP ((7 / 16) ^ 4) (1 / 64) = 14 := by
  show min (outY vP (1 / 64)) (bse vP (1 / 64) * ((7 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 14
  rw [vP_out (by norm_num), vP_bse, m_half, m_two_thirds, quarter _ (by norm_num)]
  norm_num
theorem out_M : outC vP ((7 / 16) ^ 4) 46656 = 24192 := by
  show min (outY vP 46656) (bse vP 46656 * ((7 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 24192
  rw [vP_out (by norm_num), vP_bse, M_half, M_two_thirds, quarter _ (by norm_num)]
  norm_num

theorem vb_ulo : vb.ulo = 56 / 99 := by norm_num [Bds.ulo, vb]

theorem neg_one_pow (R : ℝ) : R ^ (1 - 2 : ℝ) = R⁻¹ := by
  rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- **The conditions hold whatever the voting rule.** -/
theorem cE_base (r : VotingRulesOnMenu.VotingRule (Fin 3)) : CBase (cE r) vb where
  reg := vP_regular
  mreg := fixedL_reg vP_regular (by norm_num [vP])
  σ_pos := fun _ => by norm_num [cE]
  σ_ne_one := fun _ => by norm_num [cE]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [cE]
  ℓ_sum := by simp [cE, Fin.sum_univ_three]; norm_num
  lam_nonneg := fun t => by show 0 ≤ vLam t; rw [vLam_eq]; norm_num
  dc_nonneg := by norm_num [cE]
  dc_lt_one := by norm_num [cE]
  bc_pos := by norm_num [cE]
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [cE]
  thi_le_one := le_rfl
  cap_ok := fun t => by show 1 * vLam t < 1 / 2; rw [vLam_eq]; norm_num
  wage_ok := fun t => by show (1 - 0) * vLam t < 1 - 1 / 2 - 1 / 4; rw [vLam_eq]; norm_num
  alo_pos := by norm_num [vb]
  alo_le_one := by norm_num [vb]
  share_lo := fun t => by
    show 7 / 11 * (1 / 2 + (1 - 1 / 2 - 1 / 4) - vLam t) ≤ 1 / 2 - 1 * vLam t; rw [vLam_eq]; norm_num
  m_pos := by norm_num [vb]
  m_le := by norm_num [vb, cE, vP]
  le_M := by norm_num [vb, cE, vP]
  top := by
    show 1 / 9 * (outY vP 46656 + (1 - 1 / 2) * 46656) ≤ 46656
    rw [vP_out (by norm_num), M_two_thirds]; norm_num
  bot := fun t => by
    show 1 / 64 ≤ vb.slo * ((1 / 2 + (1 - 1 / 2 - 1 / 4) - vLam t) * outC vP ((7 / 16) ^ 4) (1 / 64)
      + (1 - 1 / 2) * (1 / 64))
    rw [vLam_eq, out_m, Bds.slo, vb_ulo]
    norm_num [vb]
  cl_pos := by norm_num [cE]
  cl_le := by show _ ≤ capTot vP; rw [vP_cap]; norm_num [cE]
  le_ch := by show capTot vP ≤ _; rw [vP_cap]; norm_num [vb]
  demand_ch := by
    show computeAt vP 46656 ≤ 1296
    rw [vP_compute (by norm_num), M_two_thirds]
  cl_demand := by
    show (7 / 16 : ℝ) ^ 4 ≤ (1 - 1 / 4) * computeAt vP (1 / 64)
    rw [vP_compute (by norm_num), m_two_thirds]; norm_num
  floor_rent := by
    show (uc vP / (1 - 1 / 4) + 1 / 500 * (1 / 4)) * (7 / 16) ^ 4
      ≤ 1 / 4 * (bse vP (1 / 64) * ((7 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ))
    rw [vP_uc, vP_bse, m_half, quarter _ (by norm_num)]; norm_num
  Rlo_pos := by norm_num [vb]
  ret_lo := fun t => by
    show 18 / 25 ≤ (1 / 2 - 1 * vLam t) * (outC vP ((7 / 16) ^ 4) 46656 / 46656) + (1 - 1 / 2)
    rw [vLam_eq, out_M]; norm_num
  ret_hi := by
    show (1 / 2 + 1 / 4) * (outY vP (1 / 64) / (1 / 64)) + (1 - 1 / 2) ≤ 769
    rw [vP_out (by norm_num), m_two_thirds]; norm_num
  k_lt_one := by norm_num [vb]
  hk := fun j R h1 _ => by
    show 1 / 128 * R ^ (1 - 2 : ℝ) ≤ 1 / 81
    have h1 : 18 / 25 ≤ R := h1
    rw [neg_one_pow, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  ρlo_pos := by norm_num [vb]
  hρ := fun j R h1 h2 => by
    show 1 / 314 ≤ (1 / 128 * R ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ)
    have h1 : 18 / 25 ≤ R := h1
    have h2 : R ≤ 769 := h2
    have hR : 0 < R := by linarith
    rw [neg_one_pow, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hR]
    linarith
  r_lt_one := by norm_num [vb]
  hr := fun j => by
    show (1 / 81 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 9
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  one_curvature := fun _ _ => rfl
  patient_labour := fun _ _ _ => le_rfl
  start_claims := fun j => by
    rw [vb_ulo]; fin_cases j <;> norm_num [cE, vP]

theorem cE_hyp {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) :
    CHyp (cE r) vb := { cE_base r with quota := hq }

/-! ## Common patience -/

section Common

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {x : Path5} (hx : x ∈ Box5 E b)
  (hb : ∀ i j, E.P.β i = E.P.β j)
include h hx hb

omit [DecidableEq J] hx in
theorem phi_common (i j : I) (t : ℕ) : phi (blk E x) i t = phi (blk E x) j t := by
  show sOpt (E.σ i) (E.P.β i) _ t = sOpt (E.σ j) (E.P.β j) _ t
  rw [h.one_curvature i j, hb i j]

omit [DecidableEq J] in
theorem BC_common (j : I) (t : ℕ) : BC E x t = phi (blk E x) j t := by
  have H := blk_hyp h hx
  have hv := u0_in h hx
  show Bt (blk E x) (x 0 4) t = _
  rw [Bt_eq H hv]
  simp_rw [fun i => phi_common (x := x) h hb i j t]
  rw [← sum_mul, th_sum H hv, one_mul]

omit [DecidableEq J] in
theorem th_common (j : I) (t : ℕ) :
    th (blk E x) (x 0 4) j t = E.P.x0 j * x 0 4 + E.ℓ j * (1 - x 0 4) := by
  have H := blk_hyp h hx
  have hv := u0_in h hx
  induction t with
  | zero => exact th_zero H j
  | succ t ih =>
    rw [← ih]
    have h1 := th_succ H hv j t
    have h2 : Bt (blk E x) (x 0 4) t = phi (blk E x) j t := BC_common h hx hb j t
    rw [h2] at h1
    exact mul_right_cancel₀ (phi_pos H j t).ne' h1

omit [DecidableEq J] in
/-- Under common patience the gap between claims and labour moves only with
capital income over total wealth. -/
theorem claims_common5 (j : I) (t : ℕ) :
    (xC E x t j - E.ℓ j) * x t 4 = (E.P.x0 j - E.ℓ j) * x 0 4 := by
  have hu := (u_pos h hx t).ne'
  unfold xC
  rw [th_common h hx hb]
  field_simp
  ring

end Common

/-! ## Numbers -/

theorem K_sq {K : ℝ} (hK : 0 < K) : (K ^ (2 / 3 : ℝ)) ^ 3 = K ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le, ← Real.rpow_natCast]; norm_num

section Dates

variable {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) {x : Path5}
  (hc : Consistent5 (cE r) vb x)
include hq hc

omit hq in
theorem K_zero : x 0 0 = 1 := hc.capital 0
omit hq in
theorem C_zero : x 0 1 = (15 / 16) ^ 4 := (hc.capacity 0).trans vP_cap

omit hq in
theorem Y_zero : YC (cE r) x 0 = 240 := by
  unfold YC
  rw [K_zero hc, C_zero hc]
  show min (outY vP 1) (bse vP 1 * ((15 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 240
  rw [vP_out one_pos, vP_bse, Real.one_rpow, Real.one_rpow, quarter _ (by norm_num)]
  norm_num

omit hq in
theorem rn_zero : rnC (cE r) x 0 = 60 - 64 * (15 / 16) ^ 4 := by
  have hY := Y_zero hc
  change outC vP (x 0 1) (x 0 0) = 240 at hY
  show rentC vP (x 0 1) (x 0 0) = _
  unfold rentC
  rw [hY, K_zero hc, C_zero hc]
  show (1 / 4 : ℝ) * 240 - uc vP * min (computeAt vP 1) ((15 / 16) ^ 4) = _
  rw [vP_uc, vP_compute one_pos, Real.one_rpow, min_eq_right (by norm_num)]
  norm_num

/-- **Capital at date 1 is large enough to want new compute.** -/
theorem gap_one : 3 / 4 * (15 / 16) ^ 4 < x 1 0 ^ (2 / 3 : ℝ) := by
  have h := cE_hyp hq
  have hx := hc.box
  have hK := K_pos h hx 1
  set K := x 1 0 with hKdef
  by_contra hn
  push Not at hn
  set p := K ^ (2 / 3 : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hK _
  have hp1 : p ≤ 29 / 50 := hn.trans (by norm_num)
  have hK1 : K ≤ 443 / 1000 := by
    have h1 := K_sq hK
    have h2 : p ^ 3 ≤ (29 / 50) ^ 3 := pow_le_pow_left₀ hp0.le hp1 3
    rw [← hp] at h1
    by_contra h3
    push Not at h3
    nlinarith
  -- capital income at date 1 is small
  have hcap : capC (cE r) x 1 ≤ 192 * p + K / 2 := by
    have hY : YC (cE r) x 1 ≤ 256 * p := (min_le_left _ _).trans (vP_out hK).le
    have hY0 := Y_pos h hx 1
    have h1 := (rn_bounds h hx 1).2
    have h2 := (I_bounds h hx 1).2.2.1
    have h3 : 0 ≤ x 1 2 := (hx 1).2.2.1.1
    have h1 : rnC (cE r) x 1 ≤ 1 / 4 * YC (cE r) x 1 := h1
    have h4 : capC (cE r) x 1 = (1 / 2 - x 1 2 * vLam 1) * YC (cE r) x 1
        + (rnC (cE r) x 1 - IC (cE r) x 1) + (1 - 1 / 2) * K := rfl
    rw [h4, vLam_eq]
    nlinarith [mul_nonneg h3 hY0.le]
  have hcap0 := cap_pos h hx 1
  -- the saved fraction at date 0
  have hpath : PathHyp 2 (1 / 128) (blk (cE r) x).R (1 / 81) := (blk_hyp h hx).path 0
  set ρ := rho 2 (1 / 128) (blk (cE r) x).R 0 with hρ
  have hρ0 : 0 < ρ := rho_pos hpath 0
  have hρ2 : ρ ^ 2 * capC (cE r) x 1 = 1 / 128 * K := by
    have e : ρ = (1 / 128 * (capC (cE r) x 1 / K)⁻¹) ^ (1 / 2 : ℝ) := by
      rw [hρ]; unfold rho; rw [kapT_eq, neg_one_pow]; rfl
    rw [e, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    field_simp
  have hρ1 : ρ ≤ 1 / 9 := by
    refine (rho_le hpath 0).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : 9 / 10 * ρ ≤ BC (cE r) x 0 := by
    rw [BC_common h hx (fun _ _ => rfl) 0]
    show _ ≤ ρ * z 2 (1 / 128) (blk (cE r) x).R 1 / z 2 (1 / 128) (blk (cE r) x).R 0
    have hz1 := (z_bounds hpath 1).1
    have hz := z_rec hpath 0
    rw [le_div_iff₀ (z_pos hpath 0), hz]
    show 9 / 10 * ρ * (1 + ρ * z 2 (1 / 128) (blk (cE r) x).R 1) ≤ _
    set y := z 2 (1 / 128) (blk (cE r) x).R 1
    nlinarith [mul_nonneg hρ0.le (sub_nonneg.mpr hz1),
      mul_nonneg (mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)) (by linarith : 0 ≤ y)]
  -- so capital at date 1 could not be this small
  obtain ⟨-, hB0, -, -⟩ := B_bounds h hx 0
  obtain ⟨d0, d1⟩ := den_bounds h hx 0
  have hu : 56 / 99 ≤ x 1 4 := by have := (hx 1).2.2.2.2.1; rwa [vb_ulo] at this
  have hf : 165 ≤ fC (cE r) x 0 := by
    have h1 := (I_bounds h hx 0).2.2.2
    have h2 := hc.box
    rw [f_eq, K_zero hc]
    show 165 ≤ (1 / 2 + (1 - 1 / 2 - 1 / 4) - vLam 0) * YC (cE r) x 0 + (rnC (cE r) x 0 - IC (cE r) x 0)
      + (1 - 1 / 2) * 1
    rw [Y_zero hc, vLam_eq]; linarith
  have hKs : K = BC (cE r) x 0 * x 1 4 / (1 - BC (cE r) x 0 + BC (cE r) x 0 * x 1 4)
      * fC (cE r) x 0 := hc.capital 1
  have hs : 9 / 10 * ρ * (56 / 99) ≤ BC (cE r) x 0 * x 1 4
      / (1 - BC (cE r) x 0 + BC (cE r) x 0 * x 1 4) := by
    rw [le_div_iff₀ d0]
    have h1 : 9 / 10 * ρ * (56 / 99) ≤ BC (cE r) x 0 * x 1 4 :=
      mul_le_mul hB hu (by norm_num) hB0.le
    refine le_trans ?_ h1
    exact mul_le_of_le_one_right (by positivity) d1
  have hK2 : 84 * ρ ≤ K := by
    rw [hKs]
    calc 84 * ρ = 9 / 10 * ρ * (56 / 99) * 165 := by ring
      _ ≤ _ := mul_le_mul hs hf (by norm_num) (le_trans (by positivity) hs)
  have h1 : (84 * ρ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hK2 2
  have h2 : 84 ^ 2 * (1 / 128) * K ≤ K * (K * capC (cE r) x 1) := by
    calc 84 ^ 2 * (1 / 128) * K = (84 * ρ) ^ 2 * capC (cE r) x 1 := by
          rw [mul_pow, mul_assoc _ (ρ ^ 2), hρ2]; ring
      _ ≤ K ^ 2 * capC (cE r) x 1 := mul_le_mul_of_nonneg_right h1 hcap0.le
      _ = _ := by ring
  have h3 : (55 : ℝ) ≤ K * capC (cE r) x 1 := by
    have := le_of_mul_le_mul_left (by linarith : K * (84 ^ 2 * (1 / 128)) ≤ K * (K * capC (cE r) x 1)) hK
    linarith
  have h4 : K * capC (cE r) x 1 ≤ 443 / 1000 * (192 * (29 / 50) + 443 / 2000) :=
    mul_le_mul hK1 (by linarith) hcap0.le (by norm_num)
  linarith

/-- There is something useful to build at date 0, and the rent can pay for it. -/
theorem useful_zero5 : 0 < topC (cE r) x 0 - baseC (cE r) x 0 ∧
    (1 - (cE r).dc) * x 0 1 ≤ (cE r).prod.D (x 1 0) ∧
    (cE r).bc * ((cE r).prod.D (x 1 0) - (1 - (cE r).dc) * x 0 1) ≤ rnC (cE r) x 0 := by
  have h := cE_hyp hq
  have hx := hc.box
  have hg := gap_one hq hc
  have hK := K_pos h hx 1
  have hr := rn_zero hc
  have hD : (cE r).prod.D (x 1 0) = x 1 0 ^ (2 / 3 : ℝ) := vP_compute hK
  have hC : (1 - (cE r).dc) * x 0 1 = 3 / 4 * (15 / 16) ^ 4 := by
    rw [C_zero hc]; show (1 - 1 / 4 : ℝ) * _ = _; norm_num
  have hD1 : (cE r).prod.D (x 1 0) ≤ 1296 :=
    (h.mreg.D_mono hK (hx 1).1.2).trans h.demand_ch
  have hb0 : baseC (cE r) x 0 = 0 := by
    unfold baseC
    rw [hC, max_eq_left (by norm_num [cE]), mul_zero]
  have hgap : (1 - (cE r).dc) * x 0 1 < (cE r).prod.D (x 1 0) := by rw [hC, hD]; exact hg
  refine ⟨?_, hgap.le, ?_⟩
  · rw [hb0, sub_zero]
    exact lt_min (by rw [hr]; norm_num)
      (mul_pos h.bc_pos (lt_max_of_lt_right (sub_pos.mpr hgap)))
  · rw [hr, hC]
    show 1 / 500 * ((cE r).prod.D (x 1 0) - _) ≤ _
    norm_num
    linarith

/-- Claim shares at date 0. -/
theorem x_zero (j : Fin 3) : xC (cE r) x 0 j = (![5 / 9, 2 / 9, 2 / 9] : Fin 3 → ℝ) j :=
  xC_zero (cE_hyp hq) hc j

/-- A worker's claim share at date 1 stays well below its labour share. -/
theorem worker_one (j : Fin 3) (hj : j ≠ 0) :
    xC (cE r) x 1 j ≤ 343 / 1000 ∧ (cE r).ℓ j = 1 / 2 ∧ xC (cE r) x 0 j = 2 / 9 := by
  have h := cE_hyp hq
  have hx := hc.box
  have h1 := claims_common5 h hx (fun _ _ => rfl) j 1
  have hx0 : (cE r).P.x0 j = 2 / 9 := by
    fin_cases j
    · exact absurd rfl hj
    · simp [cE, vP]
    · simp [cE, vP]
  have hl : (cE r).ℓ j = 1 / 2 := by
    fin_cases j
    · exact absurd rfl hj
    · simp [cE]
    · simp [cE]
  refine ⟨?_, hl, (xC_zero h hc j).trans hx0⟩
  rw [hx0, hl] at h1
  have hu0 : 56 / 99 ≤ x 0 4 := by have := (hx 0).2.2.2.2.1; rwa [vb_ulo] at this
  have hu1 := (hx 1).2.2.2.2.2
  have hu := u_pos h hx 1
  by_contra hn
  push Not at hn
  nlinarith

end Dates

/-! ## Two ballots -/

/-- One claim one vote. -/
noncomputable abbrev claimE : CEcon (Fin 3) (Fin 1) (Fin 1) := cE VotingRulesOnMenu.majorityRule
/-- One household one vote. -/
noncomputable abbrev headcE : CEcon (Fin 3) (Fin 1) (Fin 1) :=
  cE (CompleteLoopVoteWitness.headRule (Fin 3))

theorem claimE_hyp : CHyp claimE vb := cE_hyp (by norm_num [VotingRulesOnMenu.majorityRule])
theorem headcE_hyp : CHyp headcE vb :=
  cE_hyp (by norm_num [CompleteLoopVoteWitness.headRule])

/-- What votes by claims give. -/
theorem claim_date {x : Path5} (hz : IsVoteEq5 claimE vb x) :
    x 0 2 = 0 ∧ wgC claimE x 0 = 45 ∧ owes5 claimE x 0 0 = 0 ∧
      x 1 1 < claimE.prod.D (x 1 0) ∧ 0 < rnC claimE x 1 := by
  have hq : (1 : ℝ) / 2 ≤ (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota := le_rfl
  have h := claimE_hyp
  have hc := hz.toConsistent5
  have hx0 : xC claimE x 0 0 = 5 / 9 := x_zero hq hc 0
  have hl0 : claimE.ℓ 0 = 0 := rfl
  have hlam : claimE.lam 0 = 1 / 16 := vLam_eq 0
  have hd : VotingPower.Decisive (claimE.rule.weights (xC claimE x 0)) claimE.rule.quota {0} := by
    have h1 : ∑ k, xC claimE x 0 k = 1 := xC_sum h hc 0
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ k, xC claimE x 0 k < ∑ k ∈ {0}, xC claimE x 0 k
    rw [h1, sum_singleton, hx0]; norm_num
  have t0 : x 0 2 = 0 := split_bottom5 h hz 0 (by rw [hlam]; norm_num) hd fun j hj => by
    rw [mem_singleton.mp hj, hl0, hx0]; norm_num
  have hs := owners_keep_scarce5 h hz 0 (useful_zero5 hq hc).1 hd
    (by show (1 / 2 + 1 / 4 : ℝ) * (1 / 4) < 1 / 4; norm_num) fun j hj => by
    rw [mem_singleton.mp hj, hl0]
  refine ⟨t0, ?_, ?_, hs⟩
  · show (1 - 1 / 2 - 1 / 4 - (1 - x 0 2) * vLam 0) * YC claimE x 0 = 45
    rw [Y_zero hc, t0, vLam_eq]; norm_num
  · unfold owes5; rw [t0, hl0]; ring

/-- What one household one vote gives. -/
theorem head_date5 {x : Path5} (hz : IsVoteEq5 headcE vb x) :
    x 0 2 = 1 ∧ wgC headcE x 0 = 60 ∧ owes5 headcE x 0 0 = 25 / 3 ∧
      x 1 1 = headcE.prod.D (x 1 0) ∧ rnC headcE x 1 = 0 := by
  have hq : (1 : ℝ) / 2 ≤ (CompleteLoopVoteWitness.headRule (Fin 3)).quota := le_rfl
  have h := headcE_hyp
  have hc := hz.toConsistent5
  have hx := hc.box
  have hlam : ∀ t, headcE.lam t = 1 / 16 := vLam_eq
  have hd : ∀ t, VotingPower.Decisive (headcE.rule.weights (xC headcE x t)) headcE.rule.quota
      {1, 2} := fun t => by
    unfold VotingPower.Decisive VotingPower.weight
    show (1 / 2 : ℝ) * ∑ _k : Fin 3, (1 : ℝ) < ∑ _k ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ)
    rw [sum_const, sum_const, card_univ, Fintype.card_fin,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  have hne : ∀ j ∈ ({1, 2} : Finset (Fin 3)), j ≠ 0 := by decide
  have t0 : x 0 2 = 1 := split_top5 h hz 0 (by rw [hlam]; norm_num) (hd 0) fun j hj => by
    obtain ⟨-, h2, h3⟩ := worker_one hq hc j (hne j hj)
    rw [h2, h3]; norm_num
  obtain ⟨hJ, hgap, hpay⟩ := useful_zero5 hq hc
  have hfull : x 0 3 = 1 := workers_build_full5 h hz 0 hJ (hd 0) fun j hj => by
    obtain ⟨h1, h2, h3⟩ := worker_one hq hc j (hne j hj)
    have hR : (blk headcE x).R 1 ≤ 769 := (ret_mem h hx 1).2
    have hτ := (hx 1).2.2.1
    have hτ0 : 0 ≤ x 1 2 := hτ.1
    have hτ1 : x 1 2 ≤ 1 := hτ.2
    rw [h2, h3]
    show 2 / 9 * (1 / 500 * (blk headcE x).R 1) < uc vP * (1 / 4 / (1 / 4)
      * (1 / 2 * (1 - 1 / 2 - 1 / 4 - (1 - x 1 2) * vLam 1)
        + xC headcE x 1 j * (1 / 2 - x 1 2 * vLam 1)) - xC headcE x 1 j * (1 - 1 / 4))
    rw [vP_uc, vLam_eq, div_self (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    have h4 : xC headcE x 1 j * (1 - 1 / 2 - 1 / 4 + x 1 2 * (1 / 16))
        ≤ 343 / 1000 * (1 - 1 / 2 - 1 / 4 + x 1 2 * (1 / 16)) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  have hs := full_meets_demand5 h hz 0 hfull hgap hpay
  refine ⟨t0, ?_, ?_, hs⟩
  · show (1 - 1 / 2 - 1 / 4 - (1 - x 0 2) * vLam 0) * YC headcE x 0 = 60
    rw [Y_zero hc, t0, vLam_eq]; norm_num
  · have hx0 : xC headcE x 0 0 = 5 / 9 := x_zero hq hc 0
    have hl0 : headcE.ℓ 0 = 0 := rfl
    unfold owes5
    rw [t0, hl0, hx0, hlam, Y_zero hc]; norm_num

/-- **Votes change the CRRA economy (PROVED, non-vacuity).** One owner holds
`5/9` of the claims, two workers hold `2/9` each and do half of the work
each. An equilibrium exists under each ballot, and the milestone chain
closes on it at every date. On every equilibrium with votes by claims the
owner puts the upkeep on wages, which are `45` at date 0, owes nothing, and
leaves compute short at date 1, with a positive rent. On every equilibrium
with one household one vote the same upkeep falls on capital income, wages
are `60`, the owner owes `25/3`, and compute at date 1 meets demand, with
no rent. -/
theorem votes_change_crra_economy :
    (∃ x, IsVoteEq5 claimE vb x ∧
      ∀ t, VoteChain5 claimE (1 / 6400) canonicalInstitutionalState quiet x t) ∧
    (∃ x, IsVoteEq5 headcE vb x ∧
      ∀ t, VoteChain5 headcE (1 / 6400) canonicalInstitutionalState quiet x t) ∧
    (∀ x, IsVoteEq5 claimE vb x → x 0 2 = 0 ∧ wgC claimE x 0 = 45 ∧ owes5 claimE x 0 0 = 0 ∧
      x 1 1 < claimE.prod.D (x 1 0) ∧ 0 < rnC claimE x 1) ∧
    (∀ x, IsVoteEq5 headcE vb x → x 0 2 = 1 ∧ wgC headcE x 0 = 60 ∧ owes5 headcE x 0 0 = 25 / 3 ∧
      x 1 1 = headcE.prod.D (x 1 0) ∧ rnC headcE x 1 = 0) :=
  ⟨vote_chain5_exists claimE_hyp (fun j => continuous_apply j) rfl canonical_institutional_viability,
    vote_chain5_exists headcE_hyp (fun _ => continuous_const) rfl canonical_institutional_viability,
    fun _ hz => claim_date hz, fun _ hz => head_date5 hz⟩

/-! ## NEGATIVE: a quota below one half -/

/-- One household one vote, where more than a quarter of the votes is enough. -/
noncomputable def lowRule : VotingRulesOnMenu.VotingRule (Fin 3) where
  weights := fun _ _ => 1
  quota := 1 / 4
  weights_nonneg := fun _ _ _ => zero_le_one

/-- **NEGATIVE: drop only the quota.** With a quota of one quarter every
other condition holds, and there is no vote equilibrium. The owner alone
can move the levy to wages and the two workers can move it to capital
income, so at date 0 every split is beaten. -/
theorem low_quota_NEGATIVE :
    CBase (cE lowRule) vb ∧ (∀ j, Continuous fun y => (cE lowRule).rule.weights y j) ∧
      ¬ ∃ x, IsVoteEq5 (cE lowRule) vb x := by
  refine ⟨cE_base _, fun _ => continuous_const, ?_⟩
  rintro ⟨x, hz⟩
  -- shares, output and payoffs do not depend on the rule
  have h := headcE_hyp
  have hq : (1 : ℝ) / 2 ≤ (CompleteLoopVoteWitness.headRule (Fin 3)).quota := le_rfl
  have hc : Consistent5 headcE vb x := ⟨hz.box, hz.capital, hz.capacity, hz.wealth⟩
  have hY0 : YC headcE x 0 = 240 := Y_zero hc
  have hY : YC (cE lowRule) x 0 = 240 := hY0
  have hl : (cE lowRule).lam 0 = 1 / 16 := vLam_eq 0
  have hsub := fun τ j => payTC_sub (cE lowRule) x 0 (x 0 2) τ j
  have hτ := (hz.box 0).2.2.1
  have hτ0 : 0 ≤ x 0 2 := hτ.1
  rcases hτ0.eq_or_lt with h0 | h0
  · -- all on wages: the two workers move it
    refine hz.split_unbeaten 0 1 ⟨zero_le_one, le_rfl⟩ ⟨{1, 2}, ?_, fun j hj => ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
      show (1 / 4 : ℝ) * ∑ _k : Fin 3, (1 : ℝ) < ∑ _k ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ)
      rw [sum_const, sum_const, card_univ, Fintype.card_fin,
        show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
      norm_num
    · have hne : ∀ j ∈ ({1, 2} : Finset (Fin 3)), j ≠ 0 := by decide
      obtain ⟨-, h2, h3⟩ := worker_one hq hc j (hne j hj)
      have h4 : dTC (cE lowRule) x 0 j = 1 / 2 - 2 / 9 := congrArg₂ (· - ·) h2 h3
      have := hsub 1 j
      rw [hY, hl, h4, ← h0] at this
      norm_num at this
      rw [← h0]
      linarith
  · -- any part on capital income: the owner moves it to wages
    refine hz.split_unbeaten 0 0 ⟨le_rfl, zero_le_one⟩ ⟨{0}, ?_, fun j hj => ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
      show (1 / 4 : ℝ) * ∑ _k : Fin 3, (1 : ℝ) < ∑ _k ∈ ({0} : Finset (Fin 3)), (1 : ℝ)
      rw [sum_const, sum_const, card_univ, Fintype.card_fin, card_singleton]
      norm_num
    · rw [mem_singleton.mp hj]
      have h4 : dTC (cE lowRule) x 0 0 = 0 - 5 / 9 :=
        congrArg₂ (· - ·) (rfl : (cE lowRule).ℓ 0 = 0) (x_zero hq hc 0)
      have := hsub 0 0
      rw [hY, hl, h4] at this
      nlinarith

end CompleteLoopVoteCRRAWitness

#print axioms CompleteLoopVoteCRRAWitness.vAdmin
#print axioms CompleteLoopVoteCRRAWitness.vLam_eq
#print axioms CompleteLoopVoteCRRAWitness.vP_regular
#print axioms CompleteLoopVoteCRRAWitness.vP_uc
#print axioms CompleteLoopVoteCRRAWitness.vP_compute
#print axioms CompleteLoopVoteCRRAWitness.vP_out
#print axioms CompleteLoopVoteCRRAWitness.vP_bse
#print axioms CompleteLoopVoteCRRAWitness.quarter
#print axioms CompleteLoopVoteCRRAWitness.vP_cap
#print axioms CompleteLoopVoteCRRAWitness.m_half
#print axioms CompleteLoopVoteCRRAWitness.m_two_thirds
#print axioms CompleteLoopVoteCRRAWitness.M_half
#print axioms CompleteLoopVoteCRRAWitness.M_two_thirds
#print axioms CompleteLoopVoteCRRAWitness.out_m
#print axioms CompleteLoopVoteCRRAWitness.out_M
#print axioms CompleteLoopVoteCRRAWitness.vb_ulo
#print axioms CompleteLoopVoteCRRAWitness.neg_one_pow
#print axioms CompleteLoopVoteCRRAWitness.cE_base
#print axioms CompleteLoopVoteCRRAWitness.cE_hyp
#print axioms CompleteLoopVoteCRRAWitness.phi_common
#print axioms CompleteLoopVoteCRRAWitness.BC_common
#print axioms CompleteLoopVoteCRRAWitness.th_common
#print axioms CompleteLoopVoteCRRAWitness.claims_common5
#print axioms CompleteLoopVoteCRRAWitness.K_sq
#print axioms CompleteLoopVoteCRRAWitness.K_zero
#print axioms CompleteLoopVoteCRRAWitness.C_zero
#print axioms CompleteLoopVoteCRRAWitness.Y_zero
#print axioms CompleteLoopVoteCRRAWitness.rn_zero
#print axioms CompleteLoopVoteCRRAWitness.gap_one
#print axioms CompleteLoopVoteCRRAWitness.useful_zero5
#print axioms CompleteLoopVoteCRRAWitness.x_zero
#print axioms CompleteLoopVoteCRRAWitness.worker_one
#print axioms CompleteLoopVoteCRRAWitness.claimE_hyp
#print axioms CompleteLoopVoteCRRAWitness.headcE_hyp
#print axioms CompleteLoopVoteCRRAWitness.claim_date
#print axioms CompleteLoopVoteCRRAWitness.head_date5
#print axioms CompleteLoopVoteCRRAWitness.votes_change_crra_economy
#print axioms CompleteLoopVoteCRRAWitness.low_quota_NEGATIVE
