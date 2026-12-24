/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteHours
import CompleteLoopVoteCRRAWitness

/-!
# Two ballots when households choose their hours

Three households with curvature `2` and patience `1/128`. Half of capital
wears out each date. One owner holds `5/9` of the claims and cannot work.
Two workers hold `2/9` each and choose their hours. Upkeep takes `1/40` of
output. Only the ballot differs.

`votes_change_hours_economy` (**PROVED**): an equilibrium exists under each
ballot, with the milestone chain, a labour market that clears at chosen
hours at every date, and no better plan of consumption, hours and claims.
On every equilibrium:

| | votes by claims | one household one vote |
|---|---|---|
| who pays the upkeep at date 0 | wages, all of it | capital income, all of it |
| pay net of the cost of work, after the levy, at date 0 | 42 | 48 |
| what the owner owes at date 0 | 0 | 10/3 |
| each worker's hours squared at date 0 | 240 | 240 |
| compute at date 1 | below demand, rent positive | equal to demand, no rent |

Hours at date 0 are the same because labour's part of the levy is a head
charge.
-/

namespace CompleteLoopVoteHoursWitness

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopRationed CompleteLoopJoins CompleteLoopCRRADated
  CompleteLoopVoteEconomy CompleteLoopVoteHouseholds CompleteLoopVoteBallot CompleteLoopHours
  CompleteLoopHoursMarket CompleteLoopVoteMarket CompleteLoopVoteCRRA CompleteLoopVoteCRRAExistence
  CompleteLoopVoteCRRAChain CompleteLoopVoteHours
open CompleteLoopVoteCRRAWitness (quiet vP m_half m_two_thirds M_half M_two_thirds quarter
  neg_one_pow K_sq claims_common5 BC_common vAdmin)
open CompleteLoopSavingWorkers (lamI)
open CompleteLoopProduction hiding res

/-! ## The economy -/

/-- Primitives: `Y = 64 K^{2/5} C^{1/5} N^{2/5}`, half of capital wears out
each date, patience `1/128` for everyone. -/
noncomputable def hP : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) :=
  { vP with A := 64, α := 2 / 5, γ := 1 / 5, q := fun _ => 256 / 5 }

/-- The levy path drawn by the institution. -/
noncomputable def hLam : ℕ → ℝ := lamI (1 / 16000) canonicalInstitutionalState quiet

/-- The households: the owner cannot work, and the two workers choose hours. -/
noncomputable def hG : HEcon (Fin 3) (Fin 1) (Fin 1) where
  P := hP
  σ := fun _ => 2
  e := ![0, 1, 1]
  χ := ![1, 1 / 5, 1 / 5]
  ψ := 1
  τ := 0
  lam := hLam
  shi := 0

/-- The economy under a voting rule. -/
noncomputable abbrev hE (r : VotingRulesOnMenu.VotingRule (Fin 3)) :
    CEcon (Fin 3) (Fin 1) (Fin 1) :=
  hoursEcon hG r (1 / 3) (1 / 500) 0 1 ((3 / 7) ^ 4)

/-- The bounds: capital between `1/64` and `46656`. -/
noncomputable def hb : Bds where
  m := 1 / 64
  M := 46656
  ch := 1296
  Rlo := 69 / 100
  Rhi := 615
  k := 1 / 81
  ρlo := 1 / 281
  r := 1 / 9
  alo := 7 / 11

theorem hLam_eq (t : ℕ) : hLam t = 1 / 40 := by
  unfold hLam lamI
  have : ((maintenanceAction (instPath canonicalInstitutionalState quiet t)).funding : ℝ)
      = 400 := by
    show ((4 * adminCost (instPath canonicalInstitutionalState quiet t) : ℕ) : ℝ) = 400
    rw [vAdmin]; norm_num
  rw [this]; norm_num

theorem hP_regular : Regular hP where
  β_pos := fun _ => by norm_num [hP, vP]
  A_pos := by norm_num [hP]
  α_pos := by norm_num [hP]
  α_lt_one := by norm_num [hP]
  δ_le_one := by norm_num [hP, vP]
  K0_pos := by norm_num [hP, vP]
  x0_pos := fun i => by fin_cases i <;> norm_num [hP, vP]
  x0_sum := by simp [hP, vP, Fin.sum_univ_three]; norm_num
  Lbar_pos := by norm_num [hP, vP]
  γ_pos := by norm_num [hP]
  γ_lt_one := by norm_num [hP]
  unitCost_pos := by norm_num [hP, vP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [hP, vP]
  cap_pos := by norm_num [hP, vP]

theorem hG_reg : HReg hG where
  reg := hP_regular
  δ_nonneg := by norm_num [hG, hP, vP]
  ψ_pos := by norm_num [hG]
  e_nonneg := fun j => by fin_cases j <;> norm_num [hG]
  works := ⟨1, by norm_num [hG]⟩
  χ_pos := fun j => by fin_cases j <;> norm_num [hG]
  τ_nonneg := le_rfl
  wage_room := by norm_num [hG, hP]

theorem hP_uc : uc hP = 256 / 5 := by simp [uc, hP, vP, JointComputeFactorChoice.unitCost]
theorem hP_cap : capTot hP = (15 / 16) ^ 4 := by unfold capTot; simp [hP, vP]

theorem hG_Th : Th hG = 10 := by
  norm_num [Th, eff, hG, Fin.sum_univ_three]

theorem hG_ell : ell hG = ![0, 1 / 2, 1 / 2] := by
  funext j
  unfold ell
  rw [hG_Th]
  fin_cases j <;> norm_num [eff, hG]

theorem hG_G0 : G0 hG = 4 := by
  unfold G0; rw [hG_Th]; norm_num [hG, hP]

theorem hG_s1 : s1 hG = 256 := by
  have e : qx hG / (qx hG - r1 hG.P) = 4 / 3 := by norm_num [qx, r1, hG, hP]
  have hD : D1 hG.P = (2 : ℝ) ^ (11 / 2 : ℝ) := by
    unfold D1
    rw [show uc hG.P = 256 / 5 from hP_uc, show hG.P.A = (2 : ℝ) ^ (6 : ℝ) by norm_num [hG, hP],
      show hG.P.γ / (256 / 5) = (2 : ℝ) ^ (-8 : ℝ) by
        rw [Real.rpow_neg (by norm_num)]; norm_num [hG, hP],
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num [hG, hP]
  unfold s1
  rw [hG_G0, e, hD, show (4 : ℝ) * 2 ^ (11 / 2 : ℝ) = (2 : ℝ) ^ (15 / 2 : ℝ) by
    rw [show (15 / 2 : ℝ) = 2 + 11 / 2 by norm_num, Real.rpow_add (by norm_num)]; norm_num,
    ← Real.rpow_mul (by norm_num), show (15 / 2 * (4 / 3) : ℝ) = (10 : ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem hG_s2 : s2 hG = 256 := by
  have e : qx hG / (qx hG - r2 hG.P) = 5 / 4 := by norm_num [qx, r2, hG, hP]
  unfold s2
  rw [hG_G0, e, show (4 : ℝ) * hG.P.A = (2 : ℝ) ^ (8 : ℝ) by norm_num [hG, hP],
    ← Real.rpow_mul (by norm_num), show (8 * (5 / 4) : ℝ) = (10 : ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

/-- **Production at chosen hours:** `min (256 K^{2/3}) (256 K^{1/2} C^{1/4})`. -/
theorem hMkt : hoursMkt hG
    = cd (2 / 5) (1 / 5) (1 / 5) (256 / 5) 256 256 (2 / 3) (1 / 2) (1 / 4) := by
  have e1 : theta hG.P * (qx hG / (qx hG - r1 hG.P)) = 2 / 3 := by
    norm_num [theta, qx, r1, hG, hP]
  have e2 : hG.P.α * (qx hG / (qx hG - r2 hG.P)) = 1 / 2 := by norm_num [qx, r2, hG, hP]
  have e3 : hG.P.γ * (qx hG / (qx hG - r2 hG.P)) = 1 / 4 := by norm_num [qx, r2, hG, hP]
  have e4 : (1 - hG.P.α - hG.P.γ) / (1 + hG.ψ) = 1 / 5 := by norm_num [hG, hP]
  unfold hoursMkt
  rw [e1, e2, e3, e4, hG_s1, hG_s2, show uc hG.P = 256 / 5 from hP_uc]
  rfl

theorem mω : (hoursMkt hG).ω = 1 / 5 := by rw [hMkt]; rfl
theorem mg : (hoursMkt hG).g = 1 / 4 := by rw [hMkt]; rfl
theorem mα : (hoursMkt hG).α = 2 / 5 := rfl
theorem mγ : (hoursMkt hG).γ = 1 / 5 := rfl
theorem muc : (hoursMkt hG).uc = 256 / 5 := hP_uc
theorem mtop (K : ℝ) : (hoursMkt hG).top K = 256 * K ^ (2 / 3 : ℝ) := by rw [hMkt]; rfl
theorem mbs (K : ℝ) : (hoursMkt hG).bs K = 256 * K ^ (1 / 2 : ℝ) := by rw [hMkt]; rfl
theorem mD (K : ℝ) : (hoursMkt hG).D K = K ^ (2 / 3 : ℝ) := by
  rw [hMkt]; show 1 / 5 * (256 * K ^ (2 / 3 : ℝ)) / (256 / 5) = _; ring
theorem mY (C K : ℝ) : (hoursMkt hG).Y C K
    = min (256 * K ^ (2 / 3 : ℝ)) (256 * K ^ (1 / 2 : ℝ) * C ^ (1 / 4 : ℝ)) := by rw [hMkt]; rfl

theorem out_m : (hoursMkt hG).Y ((3 / 7) ^ 4) (1 / 64) = 96 / 7 := by
  rw [mY, m_half, m_two_thirds, quarter _ (by norm_num)]; norm_num
theorem out_M : (hoursMkt hG).Y ((3 / 7) ^ 4) 46656 = 165888 / 7 := by
  rw [mY, M_half, M_two_thirds, quarter _ (by norm_num)]; norm_num

theorem hb_ulo : hb.ulo = 56 / 99 := by norm_num [Bds.ulo, hb]

/-- **The conditions hold whatever the voting rule.** -/
theorem hE_base (r : VotingRulesOnMenu.VotingRule (Fin 3)) : CBase (hE r) hb where
  reg := hP_regular
  mreg := hoursMkt_reg hG_reg
  σ_pos := fun _ => by norm_num [hoursEcon, hG]
  σ_ne_one := fun _ => by norm_num [hoursEcon, hG]
  ℓ_nonneg := fun j => ell_nonneg hG_reg j
  ℓ_sum := by show ∑ j, ell hG j = 1; rw [hG_ell]; simp [Fin.sum_univ_three]; norm_num
  lam_nonneg := fun t => by show 0 ≤ hLam t; rw [hLam_eq]; norm_num
  dc_nonneg := by norm_num [hoursEcon]
  dc_lt_one := by norm_num [hoursEcon]
  bc_pos := by norm_num [hoursEcon]
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [hoursEcon]
  thi_le_one := le_rfl
  cap_ok := fun t => by show 1 * hLam t < 2 / 5; rw [hLam_eq]; norm_num
  wage_ok := fun t => by show (1 - 0) * hLam t < (hoursMkt hG).ω; rw [hLam_eq, mω]; norm_num
  alo_pos := by norm_num [hb]
  alo_le_one := by norm_num [hb]
  share_lo := fun t => by
    show 7 / 11 * (2 / 5 + (hoursMkt hG).ω - hLam t) ≤ 2 / 5 - 1 * hLam t
    rw [hLam_eq, mω]; norm_num
  m_pos := by norm_num [hb]
  m_le := by norm_num [hb, hoursEcon, hG, hP, vP]
  le_M := by norm_num [hb, hoursEcon, hG, hP, vP]
  top := by
    show 1 / 9 * ((hoursMkt hG).top 46656 + (1 - 1 / 2) * 46656) ≤ 46656
    rw [mtop, M_two_thirds]; norm_num
  bot := fun t => by
    show 1 / 64 ≤ hb.slo * ((2 / 5 + (hoursMkt hG).ω - hLam t)
      * (hoursMkt hG).Y ((3 / 7) ^ 4) (1 / 64) + (1 - 1 / 2) * (1 / 64))
    rw [hLam_eq, mω, out_m, Bds.slo, hb_ulo]
    norm_num [hb]
  cl_pos := by norm_num [hoursEcon]
  cl_le := by show _ ≤ capTot hP; rw [hP_cap]; norm_num [hoursEcon]
  le_ch := by show capTot hP ≤ _; rw [hP_cap]; norm_num [hb]
  demand_ch := by show (hoursMkt hG).D 46656 ≤ 1296; rw [mD, M_two_thirds]
  cl_demand := by
    show (3 / 7 : ℝ) ^ 4 ≤ (1 - 1 / 3) * (hoursMkt hG).D (1 / 64)
    rw [mD, m_two_thirds]; norm_num
  floor_rent := by
    show ((hoursMkt hG).uc / (1 - 1 / 3) + 1 / 500 * (1 / 3)) * (3 / 7) ^ 4
      ≤ 1 / 5 * ((hoursMkt hG).bs (1 / 64) * ((3 / 7 : ℝ) ^ 4) ^ (hoursMkt hG).g)
    rw [muc, mbs, mg, m_half, quarter _ (by norm_num)]; norm_num
  Rlo_pos := by norm_num [hb]
  ret_lo := fun t => by
    show 69 / 100 ≤ (2 / 5 - 1 * hLam t) * ((hoursMkt hG).Y ((3 / 7) ^ 4) 46656 / 46656) + (1 - 1 / 2)
    rw [hLam_eq, out_M]; norm_num
  ret_hi := by
    show (2 / 5 + 1 / 5) * ((hoursMkt hG).top (1 / 64) / (1 / 64)) + (1 - 1 / 2) ≤ 615
    rw [mtop, m_two_thirds]; norm_num
  k_lt_one := by norm_num [hb]
  hk := fun j R h1 _ => by
    show 1 / 128 * R ^ (1 - 2 : ℝ) ≤ 1 / 81
    have h1 : 69 / 100 ≤ R := h1
    rw [neg_one_pow, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  ρlo_pos := by norm_num [hb]
  hρ := fun j R h1 h2 => by
    show 1 / 281 ≤ (1 / 128 * R ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ)
    have h1 : 69 / 100 ≤ R := h1
    have h2 : R ≤ 615 := h2
    have hR : 0 < R := by linarith
    rw [neg_one_pow, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hR]
    linarith
  r_lt_one := by norm_num [hb]
  hr := fun j => by
    show (1 / 81 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 9
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  one_curvature := fun _ _ => rfl
  patient_labour := fun _ _ _ => le_rfl
  start_claims := fun j => by
    show ell hG j * (1 - hb.ulo) ≤ hP.x0 j
    rw [hb_ulo, hG_ell]; fin_cases j <;> norm_num [hP, vP]

theorem hE_hyp {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) :
    CHyp (hE r) hb := { hE_base r with quota := hq }

/-! ## Numbers -/

section Dates

variable {r : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ r.quota) {x : Path5}
  (hc : Consistent5 (hE r) hb x)
include hq hc

omit hq in
theorem K_zero : x 0 0 = 1 := hc.capital 0
omit hq in
theorem C_zero : x 0 1 = (15 / 16) ^ 4 := (hc.capacity 0).trans hP_cap

omit hq in
theorem Y_zero : YC (hE r) x 0 = 240 := by
  show (hoursMkt hG).Y (x 0 1) (x 0 0) = 240
  rw [K_zero hc, C_zero hc, mY, Real.one_rpow, Real.one_rpow, quarter _ (by norm_num)]
  norm_num

omit hq in
theorem rn_zero : rnC (hE r) x 0 = 48 - 256 / 5 * (15 / 16) ^ 4 := by
  have hY : (hoursMkt hG).Y (x 0 1) (x 0 0) = 240 := Y_zero hc
  have h1 : 0 < x 0 1 := by rw [C_zero hc]; norm_num
  have h2 : 0 < x 0 0 := by rw [K_zero hc]; norm_num
  show (hoursMkt hG).rn (x 0 1) (x 0 0) = _
  rw [(hoursMkt_reg hG_reg).rn_eq h1 h2, hY, mD, muc, mγ, K_zero hc, C_zero hc, Real.one_rpow,
    min_eq_right (by norm_num)]
  norm_num

/-- **Capital at date 1 is large enough to want new compute.** -/
theorem gap_one : 2 / 3 * (15 / 16) ^ 4 < x 1 0 ^ (2 / 3 : ℝ) := by
  have h := hE_hyp hq
  have hx := hc.box
  have hK := K_pos h hx 1
  set K := x 1 0 with hKdef
  by_contra hn
  push Not at hn
  set p := K ^ (2 / 3 : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hK _
  have hp1 : p ≤ 103 / 200 := hn.trans (by norm_num)
  have hK1 : K ≤ 37 / 100 := by
    have h1 := K_sq hK
    have h2 : p ^ 3 ≤ (103 / 200) ^ 3 := pow_le_pow_left₀ hp0.le hp1 3
    rw [← hp] at h1
    by_contra h3
    push Not at h3
    nlinarith
  -- capital income at date 1 is small
  have hcap : capC (hE r) x 1 ≤ 768 / 5 * p + K / 2 := by
    have hY : YC (hE r) x 1 ≤ 256 * p := (mY _ _).le.trans (min_le_left _ _)
    have hY0 := Y_pos h hx 1
    have h1 : rnC (hE r) x 1 ≤ 1 / 5 * YC (hE r) x 1 := (rn_bounds h hx 1).2
    have h2 := (I_bounds h hx 1).2.2.1
    have h3 : 0 ≤ x 1 2 := (hx 1).2.2.1.1
    have h4 : capC (hE r) x 1 = (2 / 5 - x 1 2 * hLam 1) * YC (hE r) x 1
        + (rnC (hE r) x 1 - IC (hE r) x 1) + (1 - 1 / 2) * K := rfl
    rw [h4, hLam_eq]
    nlinarith [mul_nonneg h3 hY0.le]
  have hcap0 := cap_pos h hx 1
  -- the saved fraction at date 0
  have hpath : PathHyp 2 (1 / 128) (blk (hE r) x).R (1 / 81) := (blk_hyp h hx).path 0
  set ρ := rho 2 (1 / 128) (blk (hE r) x).R 0 with hρ
  have hρ0 : 0 < ρ := rho_pos hpath 0
  have hρ2 : ρ ^ 2 * capC (hE r) x 1 = 1 / 128 * K := by
    have e : ρ = (1 / 128 * (capC (hE r) x 1 / K)⁻¹) ^ (1 / 2 : ℝ) := by
      rw [hρ]; unfold rho; rw [kapT_eq, neg_one_pow]; rfl
    rw [e, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    field_simp
  have hρ1 : ρ ≤ 1 / 9 := by
    refine (rho_le hpath 0).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : 9 / 10 * ρ ≤ BC (hE r) x 0 := by
    rw [BC_common h hx (fun _ _ => rfl) 0]
    show _ ≤ ρ * z 2 (1 / 128) (blk (hE r) x).R 1 / z 2 (1 / 128) (blk (hE r) x).R 0
    have hz1 := (z_bounds hpath 1).1
    have hz := z_rec hpath 0
    rw [le_div_iff₀ (z_pos hpath 0), hz]
    show 9 / 10 * ρ * (1 + ρ * z 2 (1 / 128) (blk (hE r) x).R 1) ≤ _
    set y := z 2 (1 / 128) (blk (hE r) x).R 1
    nlinarith [mul_nonneg hρ0.le (sub_nonneg.mpr hz1),
      mul_nonneg (mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)) (by linarith : 0 ≤ y)]
  -- so capital at date 1 could not be this small
  obtain ⟨-, hB0, -, -⟩ := B_bounds h hx 0
  obtain ⟨d0, d1⟩ := den_bounds h hx 0
  have hu : 56 / 99 ≤ x 1 4 := by have := (hx 1).2.2.2.2.1; rwa [hb_ulo] at this
  have hf : 138 ≤ fC (hE r) x 0 := by
    have h1 := (I_bounds h hx 0).2.2.2
    rw [f_eq, K_zero hc]
    show 138 ≤ (2 / 5 + (hoursMkt hG).ω - hLam 0) * YC (hE r) x 0
      + (rnC (hE r) x 0 - IC (hE r) x 0) + (1 - 1 / 2) * 1
    rw [Y_zero hc, hLam_eq, mω]; linarith
  have hKs : K = BC (hE r) x 0 * x 1 4 / (1 - BC (hE r) x 0 + BC (hE r) x 0 * x 1 4)
      * fC (hE r) x 0 := hc.capital 1
  have hs : 9 / 10 * ρ * (56 / 99) ≤ BC (hE r) x 0 * x 1 4
      / (1 - BC (hE r) x 0 + BC (hE r) x 0 * x 1 4) := by
    rw [le_div_iff₀ d0]
    have h1 : 9 / 10 * ρ * (56 / 99) ≤ BC (hE r) x 0 * x 1 4 :=
      mul_le_mul hB hu (by norm_num) hB0.le
    refine le_trans ?_ h1
    exact mul_le_of_le_one_right (by positivity) d1
  have hK2 : 70 * ρ ≤ K := by
    rw [hKs]
    calc 70 * ρ ≤ 9 / 10 * ρ * (56 / 99) * 138 := by linarith
      _ ≤ _ := mul_le_mul hs hf (by norm_num) (le_trans (by positivity) hs)
  have h1 : (70 * ρ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hK2 2
  have h2 : 70 ^ 2 * (1 / 128) * K ≤ K * (K * capC (hE r) x 1) := by
    calc 70 ^ 2 * (1 / 128) * K = (70 * ρ) ^ 2 * capC (hE r) x 1 := by
          rw [mul_pow, mul_assoc _ (ρ ^ 2), hρ2]; ring
      _ ≤ K ^ 2 * capC (hE r) x 1 := mul_le_mul_of_nonneg_right h1 hcap0.le
      _ = _ := by ring
  have h3 : (38 : ℝ) ≤ K * capC (hE r) x 1 := by
    have := le_of_mul_le_mul_left (by linarith : K * (70 ^ 2 * (1 / 128)) ≤ K * (K * capC (hE r) x 1)) hK
    linarith
  have h4 : K * capC (hE r) x 1 ≤ 37 / 100 * (768 / 5 * (103 / 200) + 37 / 200) :=
    mul_le_mul hK1 (by linarith) hcap0.le (by norm_num)
  linarith

/-- There is something useful to build at date 0, and the rent can pay for it. -/
theorem useful_zero : 0 < topC (hE r) x 0 - baseC (hE r) x 0 ∧
    (1 - (hE r).dc) * x 0 1 ≤ (hE r).prod.D (x 1 0) ∧
    (hE r).bc * ((hE r).prod.D (x 1 0) - (1 - (hE r).dc) * x 0 1) ≤ rnC (hE r) x 0 := by
  have h := hE_hyp hq
  have hx := hc.box
  have hg := gap_one hq hc
  have hK := K_pos h hx 1
  have hr := rn_zero hc
  have hD : (hE r).prod.D (x 1 0) = x 1 0 ^ (2 / 3 : ℝ) := mD _
  have hC : (1 - (hE r).dc) * x 0 1 = 2 / 3 * (15 / 16) ^ 4 := by
    rw [C_zero hc]; show (1 - 1 / 3 : ℝ) * _ = _; norm_num
  have hD1 : (hE r).prod.D (x 1 0) ≤ 1296 :=
    (h.mreg.D_mono hK (hx 1).1.2).trans h.demand_ch
  have hb0 : baseC (hE r) x 0 = 0 := by
    unfold baseC
    rw [hC, max_eq_left (by norm_num [hoursEcon]), mul_zero]
  have hgap : (1 - (hE r).dc) * x 0 1 < (hE r).prod.D (x 1 0) := by rw [hC, hD]; exact hg
  refine ⟨?_, hgap.le, ?_⟩
  · rw [hb0, sub_zero]
    exact lt_min (by rw [hr]; norm_num)
      (mul_pos h.bc_pos (lt_max_of_lt_right (sub_pos.mpr hgap)))
  · rw [hr, hC]
    show 1 / 500 * ((hE r).prod.D (x 1 0) - _) ≤ _
    norm_num
    linarith

/-- Claim shares at date 0. -/
theorem x_zero (j : Fin 3) : xC (hE r) x 0 j = (![5 / 9, 2 / 9, 2 / 9] : Fin 3 → ℝ) j :=
  xC_zero (hE_hyp hq) hc j

/-- A worker's claim share at date 1 stays well below its labour share. -/
theorem worker_one (j : Fin 3) (hj : j ≠ 0) :
    xC (hE r) x 1 j ≤ 343 / 1000 ∧ (hE r).ℓ j = 1 / 2 ∧ xC (hE r) x 0 j = 2 / 9 := by
  have h := hE_hyp hq
  have hx := hc.box
  have h1 := claims_common5 h hx (fun _ _ => rfl) j 1
  have hx0 : (hE r).P.x0 j = 2 / 9 := by
    show hP.x0 j = _
    fin_cases j
    · exact absurd rfl hj
    · simp [hP, vP]
    · simp [hP, vP]
  have hl : (hE r).ℓ j = 1 / 2 := by
    show ell hG j = _
    rw [hG_ell]
    fin_cases j
    · exact absurd rfl hj
    · simp
    · simp
  refine ⟨?_, hl, (xC_zero h hc j).trans hx0⟩
  rw [hx0, hl] at h1
  have hu0 : 56 / 99 ≤ x 0 4 := by have := (hx 0).2.2.2.2.1; rwa [hb_ulo] at this
  have hu1 := (hx 1).2.2.2.2.2
  have hu := u_pos h hx 1
  by_contra hn
  push Not at hn
  nlinarith

omit hq in
/-- **Each worker's hours at date 0**, whatever the split. -/
theorem hours_zero (j : Fin 3) (hj : j ≠ 0) :
    0 < hoursV hG x j 0 ∧ hoursV hG x j 0 ^ 2 = 240 := by
  have hK : 0 < x 0 0 := by rw [K_zero hc]; norm_num
  have hC : 0 < x 0 1 := by rw [C_zero hc]; norm_num
  have hag := one_sub_ag_pos hG_reg
  have H' := mkt_reg hG_reg hC le_rfl hag
  have hN := LN_pos H' hK
  have hY : YH (mkt hG (x 0 1) 0) (x 0 0) = 240 :=
    (hours_out hG_reg hK hC).symm.trans (Y_zero hc)
  have h1 := LN_pow H' hK
  rw [show gK (mkt hG (x 0 1) 0) = 4 by
    rw [← hG_G0]; unfold gK nu G0; simp [mkt, atCap, Th, eff], hY,
    show qx (mkt hG (x 0 1) 0) = ((2 : ℕ) : ℝ) by
      show 1 + 1 / (1 : ℝ) = _; norm_num, Real.rpow_natCast] at h1
  have h2 := ehours_share H' hK j
  have h3 : (mkt hG (x 0 1) 0).e j = 1 := by
    show (![0, 1, 1] : Fin 3 → ℝ) j = 1
    fin_cases j
    · exact absurd rfl hj
    · simp
    · simp
  have h4 : ell (mkt hG (x 0 1) 0) j = 1 / 2 := by
    show ell hG j = _
    rw [hG_ell]
    fin_cases j
    · exact absurd rfl hj
    · simp
    · simp
  rw [h3, h4, one_mul] at h2
  have h5 : hoursV hG x j 0 = 1 / 2 * LN (mkt hG (x 0 1) 0) (x 0 0) := h2
  rw [h5]
  exact ⟨by linarith, by rw [mul_pow, h1]; norm_num⟩

end Dates

/-! ## Two ballots -/

/-- One claim one vote. -/
noncomputable abbrev claimH : CEcon (Fin 3) (Fin 1) (Fin 1) := hE VotingRulesOnMenu.majorityRule
/-- One household one vote. -/
noncomputable abbrev headH : CEcon (Fin 3) (Fin 1) (Fin 1) :=
  hE (CompleteLoopVoteWitness.headRule (Fin 3))

theorem claimH_hyp : CHyp claimH hb := hE_hyp (by norm_num [VotingRulesOnMenu.majorityRule])
theorem headH_hyp : CHyp headH hb :=
  hE_hyp (by norm_num [CompleteLoopVoteWitness.headRule])

theorem owner_ell : ell hG 0 = 0 := by rw [hG_ell]; rfl

/-- What votes by claims give. -/
theorem claim_dateH {x : Path5} (hz : IsVoteEq5 claimH hb x) :
    x 0 2 = 0 ∧ wgC claimH x 0 = 42 ∧ owes5 claimH x 0 0 = 0 ∧
      (∀ j, j ≠ 0 → 0 < hoursV hG x j 0 ∧ hoursV hG x j 0 ^ 2 = 240) ∧
      x 1 1 < claimH.prod.D (x 1 0) ∧ 0 < rnC claimH x 1 := by
  have hq : (1 : ℝ) / 2 ≤ (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota := le_rfl
  have h := claimH_hyp
  have hc := hz.toConsistent5
  have hx0 : xC claimH x 0 0 = 5 / 9 := x_zero hq hc 0
  have hl0 : claimH.ℓ 0 = 0 := owner_ell
  have hlam : claimH.lam 0 = 1 / 40 := hLam_eq 0
  have hd : VotingPower.Decisive (claimH.rule.weights (xC claimH x 0)) claimH.rule.quota {0} := by
    have h1 : ∑ k, xC claimH x 0 k = 1 := xC_sum h hc 0
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ k, xC claimH x 0 k < ∑ k ∈ {0}, xC claimH x 0 k
    rw [h1, sum_singleton, hx0]; norm_num
  have t0 : x 0 2 = 0 := split_bottom5 h hz 0 (by rw [hlam]; norm_num) hd fun j hj => by
    rw [mem_singleton.mp hj, hl0, hx0]; norm_num
  have hs := owners_keep_scarce5 h hz 0 (useful_zero hq hc).1 hd (hours_own hG_reg) fun j hj => by
    rw [mem_singleton.mp hj, hl0]
  refine ⟨t0, ?_, ?_, fun j hj => hours_zero hc j hj, hs⟩
  · show ((hoursMkt hG).ω - (1 - x 0 2) * hLam 0) * YC claimH x 0 = 42
    rw [Y_zero hc, t0, hLam_eq, mω]; norm_num
  · unfold owes5; rw [t0, hl0]; ring

/-- What one household one vote gives. -/
theorem head_dateH {x : Path5} (hz : IsVoteEq5 headH hb x) :
    x 0 2 = 1 ∧ wgC headH x 0 = 48 ∧ owes5 headH x 0 0 = 10 / 3 ∧
      (∀ j, j ≠ 0 → 0 < hoursV hG x j 0 ∧ hoursV hG x j 0 ^ 2 = 240) ∧
      x 1 1 = headH.prod.D (x 1 0) ∧ rnC headH x 1 = 0 := by
  have hq : (1 : ℝ) / 2 ≤ (CompleteLoopVoteWitness.headRule (Fin 3)).quota := le_rfl
  have h := headH_hyp
  have hc := hz.toConsistent5
  have hx := hc.box
  have hlam : ∀ t, headH.lam t = 1 / 40 := hLam_eq
  have hd : ∀ t, VotingPower.Decisive (headH.rule.weights (xC headH x t)) headH.rule.quota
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
  obtain ⟨hJ, hgap, hpay⟩ := useful_zero hq hc
  have hfull : x 0 3 = 1 := workers_build_full5 h hz 0 hJ (hd 0) fun j hj => by
    obtain ⟨h1, h2, h3⟩ := worker_one hq hc j (hne j hj)
    have hR : (blk headH x).R 1 ≤ 615 := (ret_mem h hx 1).2
    have hτ := (hx 1).2.2.1
    have hτ0 : 0 ≤ x 1 2 := hτ.1
    have hτ1 : x 1 2 ≤ 1 := hτ.2
    rw [h2, h3]
    show 2 / 9 * (1 / 500 * (blk headH x).R 1) < (hoursMkt hG).uc * ((hoursMkt hG).g / (1 / 5)
      * (1 / 2 * ((hoursMkt hG).ω - (1 - x 1 2) * hLam 1)
        + xC headH x 1 j * (2 / 5 - x 1 2 * hLam 1)) - xC headH x 1 j * (1 - (hoursMkt hG).g))
    rw [muc, mg, mω, hLam_eq]
    have h4 : xC headH x 1 j * (1 / 4 + x 1 2 * (1 / 32))
        ≤ 343 / 1000 * (1 / 4 + x 1 2 * (1 / 32)) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  have hs := full_meets_demand5 h hz 0 hfull hgap hpay
  refine ⟨t0, ?_, ?_, fun j hj => hours_zero hc j hj, hs⟩
  · show ((hoursMkt hG).ω - (1 - x 0 2) * hLam 0) * YC headH x 0 = 48
    rw [Y_zero hc, t0, hLam_eq, mω]; norm_num
  · have hx0 : xC headH x 0 0 = 5 / 9 := x_zero hq hc 0
    have hl0 : headH.ℓ 0 = 0 := owner_ell
    unfold owes5
    rw [t0, hl0, hx0, hlam, Y_zero hc]; norm_num

/-- **Votes change the economy when households choose their hours (PROVED,
non-vacuity).** An equilibrium exists under each ballot. At every date the
milestone chain closes and the labour market clears at chosen hours, and no
household has a better plan of consumption, hours and claims. With votes by
claims the upkeep falls on labour, pay net of the cost of work is `42`, the
owner owes nothing and compute stays short at date 1. With one household
one vote it falls on capital income, that pay is `48`, the owner owes
`10/3` and compute at date 1 meets demand. Each worker's hours at date 0
are the same, with square `240`, because labour's part of the levy is a
head charge. -/
theorem votes_change_hours_economy :
    (∃ x, IsVoteEq5 claimH hb x ∧
      (∀ t, VoteChain5 claimH (1 / 16000) canonicalInstitutionalState quiet x t ∧
        HoursDate hG claimH x t) ∧ HoursPlans hG claimH x) ∧
    (∃ x, IsVoteEq5 headH hb x ∧
      (∀ t, VoteChain5 headH (1 / 16000) canonicalInstitutionalState quiet x t ∧
        HoursDate hG headH x t) ∧ HoursPlans hG headH x) ∧
    (∀ x, IsVoteEq5 claimH hb x → x 0 2 = 0 ∧ wgC claimH x 0 = 42 ∧ owes5 claimH x 0 0 = 0 ∧
      (∀ j, j ≠ 0 → 0 < hoursV hG x j 0 ∧ hoursV hG x j 0 ^ 2 = 240) ∧
      x 1 1 < claimH.prod.D (x 1 0) ∧ 0 < rnC claimH x 1) ∧
    (∀ x, IsVoteEq5 headH hb x → x 0 2 = 1 ∧ wgC headH x 0 = 48 ∧ owes5 headH x 0 0 = 10 / 3 ∧
      (∀ j, j ≠ 0 → 0 < hoursV hG x j 0 ∧ hoursV hG x j 0 ^ 2 = 240) ∧
      x 1 1 = headH.prod.D (x 1 0) ∧ rnC headH x 1 = 0) :=
  ⟨hours_votes_exist hG_reg claimH_hyp (fun j => continuous_apply j) rfl
      canonical_institutional_viability,
    hours_votes_exist hG_reg headH_hyp (fun _ => continuous_const) rfl
      canonical_institutional_viability,
    fun _ hz => claim_dateH hz, fun _ hz => head_dateH hz⟩

end CompleteLoopVoteHoursWitness

#print axioms CompleteLoopVoteHoursWitness.hLam_eq
#print axioms CompleteLoopVoteHoursWitness.hP_regular
#print axioms CompleteLoopVoteHoursWitness.hG_reg
#print axioms CompleteLoopVoteHoursWitness.hP_uc
#print axioms CompleteLoopVoteHoursWitness.hP_cap
#print axioms CompleteLoopVoteHoursWitness.hG_Th
#print axioms CompleteLoopVoteHoursWitness.hG_ell
#print axioms CompleteLoopVoteHoursWitness.hG_G0
#print axioms CompleteLoopVoteHoursWitness.hG_s1
#print axioms CompleteLoopVoteHoursWitness.hG_s2
#print axioms CompleteLoopVoteHoursWitness.hMkt
#print axioms CompleteLoopVoteHoursWitness.mω
#print axioms CompleteLoopVoteHoursWitness.mg
#print axioms CompleteLoopVoteHoursWitness.mα
#print axioms CompleteLoopVoteHoursWitness.mγ
#print axioms CompleteLoopVoteHoursWitness.muc
#print axioms CompleteLoopVoteHoursWitness.mtop
#print axioms CompleteLoopVoteHoursWitness.mbs
#print axioms CompleteLoopVoteHoursWitness.mD
#print axioms CompleteLoopVoteHoursWitness.mY
#print axioms CompleteLoopVoteHoursWitness.out_m
#print axioms CompleteLoopVoteHoursWitness.out_M
#print axioms CompleteLoopVoteHoursWitness.hb_ulo
#print axioms CompleteLoopVoteHoursWitness.hE_base
#print axioms CompleteLoopVoteHoursWitness.hE_hyp
#print axioms CompleteLoopVoteHoursWitness.K_zero
#print axioms CompleteLoopVoteHoursWitness.C_zero
#print axioms CompleteLoopVoteHoursWitness.Y_zero
#print axioms CompleteLoopVoteHoursWitness.rn_zero
#print axioms CompleteLoopVoteHoursWitness.gap_one
#print axioms CompleteLoopVoteHoursWitness.useful_zero
#print axioms CompleteLoopVoteHoursWitness.x_zero
#print axioms CompleteLoopVoteHoursWitness.worker_one
#print axioms CompleteLoopVoteHoursWitness.hours_zero
#print axioms CompleteLoopVoteHoursWitness.claimH_hyp
#print axioms CompleteLoopVoteHoursWitness.headH_hyp
#print axioms CompleteLoopVoteHoursWitness.owner_ell
#print axioms CompleteLoopVoteHoursWitness.claim_dateH
#print axioms CompleteLoopVoteHoursWitness.head_dateH
#print axioms CompleteLoopVoteHoursWitness.votes_change_hours_economy
