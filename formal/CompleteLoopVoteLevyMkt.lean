/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyTree

/-!
# Production at chosen hours with a wage levy: regularity and identities

**Status: PARTIAL.** This file closes obligations 1 and 2 listed in
`CompleteLoopVoteLevyTree`: the split-dependent production `mktAt G τ`
meets the votes' market conditions, and its output and rent are exactly
the output and rent of the one-date labour market at wage levy rate `τ`.
Finite-tree and infinite-horizon existence remain **OPEN**: capital and
capacity floors uniform in the split, household optimality at
split-dependent wages, ballot slopes, the investment ballot and the
infinite-horizon limit are not proved here.

- `mktAt_reg` (**PROVED**): `MktReg (mktAt G τ)` for
  `0 ≤ τ < 1 - α - γ`, by `cd_reg` with the branches meeting where
  compute earns its running cost (`mktAt_meet`), generalising
  `hoursMkt_reg`.
- `mktAt_out` / `mktAt_rent` (**PROVED**): `(mktAt G τ).Y C K = YM G K C τ`
  and `(mktAt G τ).rn C K = rentM G K C τ`, generalising `hours_out` and
  `hours_rent`. At `τ = tau lam s` these are `out` and `rentAt` of
  `CompleteLoopVoteLevyHours` (`mktAt_out_split`, `mktAt_rent_split`).
- `mktAt_zero` (**PROVED**): at no wage levy this is `hoursMkt`.
- `mktAt_witness` (**PROVED**, non-vacuity): the two-worker economy at
  wage levy `1/8`, output `12`.
- `full_wage_levy_NEGATIVE` (**PROVED**): dropping `τ < 1 - α - γ`, at
  `τ = 1 - α - γ` labour keeps nothing and regularity fails.
-/

namespace CompleteLoopVoteLevyMkt

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopVoteEconomy CompleteLoopVoteMarket CompleteLoopHours
  CompleteLoopHoursMarket CompleteLoopVoteHouseholds CompleteLoopVoteBallot
  CompleteLoopVoteCRRA CompleteLoopVoteCRRAExistence CompleteLoopVoteCRRAChain
  InstitutionalAccessControl EndogenousLoopGaps CompleteLoopCore CompleteLoopCRRADated
  CompleteLoopVoteHours CompleteLoopVoteLevyHours CompleteLoopVoteLevyTree
open CompleteLoopSavingWorkers (lamI)

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

section Props

variable {G : HEcon I κ J} (H : HReg G) {τ : ℝ} (hτ : τ < 1 - G.P.α - G.P.γ)
include H hτ

theorem Gτ_pos : 0 < Gτ G τ :=
  mul_pos (Real.rpow_pos_of_pos (Th_pos H) _) (sub_pos.mpr hτ)

theorem n1τ_pos {K : ℝ} (hK : 0 < K) :
    0 < (Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P)) :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (Gτ_pos H hτ) (D1_pos H.reg))
    (Real.rpow_pos_of_pos hK _)) _

/-- Output on the first branch, from its labour. -/
theorem top_eqτ {K : ℝ} (hK : 0 < K) :
    ((Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P))) ^ qx G / Gτ G τ
      = s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P))) := by
  have h1 := mul_pos (Gτ_pos H hτ) (D1_pos H.reg)
  have h2 := Real.rpow_pos_of_pos hK (theta G.P)
  rw [← Real.rpow_mul (mul_pos h1 h2).le, one_div_mul_eq_div, Real.mul_rpow h1.le h2.le,
    ← Real.rpow_mul hK.le]
  unfold s1τ
  ring

/-- Output on the second branch, from its labour. -/
theorem bs_eqτ {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ((Gτ G τ * (G.P.A * C ^ G.P.γ) * K ^ G.P.α) ^ (1 / (qx G - r2 G.P))) ^ qx G / Gτ G τ
      = s2τ G τ * K ^ (G.P.α * (qx G / (qx G - r2 G.P)))
        * C ^ (G.P.γ * (qx G / (qx G - r2 G.P))) := by
  have h1 := mul_pos (Gτ_pos H hτ) H.reg.A_pos
  have h2 := Real.rpow_pos_of_pos hK G.P.α
  have h3 := Real.rpow_pos_of_pos hC G.P.γ
  rw [show Gτ G τ * (G.P.A * C ^ G.P.γ) * K ^ G.P.α
      = Gτ G τ * G.P.A * (C ^ G.P.γ * K ^ G.P.α) by ring,
    ← Real.rpow_mul (mul_pos h1 (mul_pos h3 h2)).le, one_div_mul_eq_div,
    Real.mul_rpow h1.le (mul_pos h3 h2).le, Real.mul_rpow h3.le h2.le,
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hC.le]
  unfold s2τ
  ring

/-- **The branches meet where compute earns its running cost (PROVED)**,
at every wage levy rate below labour's share. -/
theorem mktAt_meet {K : ℝ} (hK : 0 < K) :
    s2τ G τ * K ^ (G.P.α * (qx G / (qx G - r2 G.P)))
        * (G.P.γ * (s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P)))) / uc G.P)
          ^ (G.P.γ * (qx G / (qx G - r2 G.P)))
      = s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P))) := by
  have hG := Gτ_pos H hτ
  have hu : 0 < uc G.P := H.reg.unitCost_pos
  have hn := n1τ_pos H hτ hK
  set n := (Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P)) with hndef
  obtain ⟨f1, f2, f3⟩ := slack_facts H hK hn
  have hc := computeAt_pos (atL_regular H.reg hn) hK
  set c := computeAt (atL G.P n) K with hcdef
  have e1 : n ^ qx G = Gτ G τ * outY (atL G.P n) K := by
    rw [f1]
    have := (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
      (Real.rpow_pos_of_pos hK (theta G.P))) hn).mpr hndef
    rw [this]; ring
  have e2 : s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P))) = outY (atL G.P n) K := by
    rw [← top_eqτ H hτ hK, ← hndef, e1]; field_simp
  have e3 : G.P.γ * outY (atL G.P n) K / uc G.P = c := by
    rw [← f2]; field_simp
  rw [e2, e3, ← bs_eqτ H hτ hK hc]
  have e4 : n = (Gτ G τ * (G.P.A * c ^ G.P.γ) * K ^ G.P.α) ^ (1 / (qx G - r2 G.P)) := by
    refine (branch_eq (r2_lt H) (mul_pos (mul_pos hG (mul_pos H.reg.A_pos
      (Real.rpow_pos_of_pos hc _))) (Real.rpow_pos_of_pos hK _)) hn).mp ?_
    rw [e1, f3]; ring
  rw [← e4, e1]
  field_simp

/-- **Production at chosen hours with wage levy `τ` meets the votes'
conditions (PROVED)** for `0 ≤ τ < 1 - α - γ`. Labour keeps
`(1 - α - γ - τ) / (1 + ψ)` of output, its pay less the cost of work
and less the levy. -/
theorem mktAt_reg (h0 : 0 ≤ τ) : MktReg (mktAt G τ) := by
  have hP := H.reg
  have hψ := H.ψ_pos
  have hroom : 0 < 1 - G.P.α - G.P.γ - τ := sub_pos.mpr hτ
  have hG := Gτ_pos H hτ
  have hq := qx_gt H
  have h1 := q1_pos H
  have h2 := q2_pos H
  have hθ := theta_mem H
  have hr1 := r1_eq H
  have hr2 : r2 G.P = 1 - G.P.α - G.P.γ := rfl
  have hq0 : 0 < qx G := by linarith
  refine cd_reg hP.α_pos hP.γ_pos (div_pos hroom (by linarith)) ?_ ?_ ?_ hP.unitCost_pos
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG (D1_pos hP)) _))
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG hP.A_pos) _))
    (mul_pos hθ.1 (div_pos hq0 h1)) ?_ (mul_pos hP.α_pos (div_pos hq0 h2)) ?_
    fun hK => mktAt_meet H hτ hK
  · have hle : (1 - G.P.α - G.P.γ - τ) / (1 + G.ψ) ≤ 1 - G.P.α - G.P.γ - τ :=
      div_le_self hroom.le (by linarith)
    linarith
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.α_pos (sub_pos.mpr hq), hP.α_pos,
      mul_pos (one_sub_ag_pos H) (sub_pos.mpr hq)]
  · rw [mul_div_assoc', le_div_iff₀ h2, hr2]
    nlinarith [mul_pos hP.γ_pos (one_sub_ag_pos H)]
  · rw [mul_div_assoc', div_lt_one h1, hr1]
    nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hq)]
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.γ_pos (sub_pos.mpr hq), hP.γ_pos,
      mul_pos (one_sub_ag_pos H) (sub_pos.mpr hq)]

/-- **Its output is the output of the labour market at wage levy `τ`
(PROVED).** -/
theorem mktAt_out (h0 : 0 ≤ τ) {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    (mktAt G τ).Y C K = YM G K C τ := by
  have hM := mkt_reg H hC h0 hτ
  have hG := Gτ_pos H hτ
  have hq0 : 0 < qx G := by linarith [qx_gt H]
  have e1 : YM G K C τ = NM G K C τ ^ qx G / Gτ G τ := by
    have := YH_eq hM hK
    rw [show gK (mkt G C τ) = Gτ G τ by unfold gK nu Gτ; simp [mkt, atCap, Th, eff]] at this
    exact this
  have e2 : NM G K C τ = min ((Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P)))
      ((Gτ G τ * (G.P.A * C ^ G.P.γ) * K ^ G.P.α) ^ (1 / (qx G - r2 G.P))) := by
    rw [NM_formula H]; rfl
  have hb : 0 < (Gτ G τ * (G.P.A * C ^ G.P.γ) * K ^ G.P.α) ^ (1 / (qx G - r2 G.P)) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hG (mul_pos H.reg.A_pos (Real.rpow_pos_of_pos hC _)))
      (Real.rpow_pos_of_pos hK _)) _
  rw [e1, e2, min_rpow (n1τ_pos H hτ hK).le hb.le hq0.le, ← min_div_div_right hG.le,
    top_eqτ H hτ hK, bs_eqτ H hτ hK hC]
  rfl

/-- **Its rent is the rent of the cleared compute market at wage levy
`τ` (PROVED).** -/
theorem mktAt_rent (h0 : 0 ≤ τ) {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    (mktAt G τ).rn C K = rentM G K C τ := by
  classical
  have hG := Gτ_pos H hτ
  have hR := mktAt_reg H hτ h0
  have hu : 0 < uc G.P := H.reg.unitCost_pos
  have hN := NM_pos H hK hC h0 hτ
  set N := NM G K C τ with hNdef
  have hY : YM G K C τ = outC (atL G.P N) C K := YM_eq_outC H hK hC h0 hτ
  have hPN := atL_regular H.reg hN
  have hn := n1τ_pos H hτ hK
  set n := (Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P)) with hndef
  have hq0 : 0 < qx G := by linarith [qx_gt H]
  have hM := mkt_reg H hC h0 hτ
  have eN : N ^ qx G = Gτ G τ * YM G K C τ := by
    have := LN_pow hM hK
    rw [show gK (mkt G C τ) = Gτ G τ by unfold gK nu Gτ; simp [mkt, atCap, Th, eff]] at this
    exact this
  have hDn : computeAt (atL G.P n) K = (mktAt G τ).D K := by
    obtain ⟨-, f2, -⟩ := slack_facts H hK hn
    obtain ⟨f1, -, -⟩ := slack_facts H hK hn
    have e1 : n ^ qx G = Gτ G τ * outY (atL G.P n) K := by
      rw [f1]
      have := (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
        (Real.rpow_pos_of_pos hK (theta G.P))) hn).mpr hndef
      rw [this]; ring
    show _ = G.P.γ * (s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P)))) / uc G.P
    rw [← top_eqτ H hτ hK, ← hndef, e1, eq_div_iff hu.ne', mul_comm, f2]
    field_simp
  have same : computeAt (atL G.P N) K ≤ C → N = n := fun h => by
    have h1 : outC (atL G.P N) C K = outY (atL G.P N) K := by
      refine min_eq_left ?_
      show bse (atL G.P N) K * computeAt (atL G.P N) K ^ G.P.γ ≤ bse (atL G.P N) K * C ^ G.P.γ
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos hPN hK).le h
        H.reg.γ_pos.le) (bse_pos hPN hK).le
    refine (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
      (Real.rpow_pos_of_pos hK (theta G.P))) hN).mp ?_
    rw [eN, hY, h1, (slack_facts H hK hN).1]; ring
  have hmin : min ((mktAt G τ).D K) C = min (computeAt (atL G.P N) K) C := by
    rcases le_or_gt (computeAt (atL G.P N) K) C with h | h
    · rw [same h, hDn]
    · rw [min_eq_right h.le]
      refine min_eq_right ?_
      by_contra hlt
      push Not at hlt
      have h1 : (mktAt G τ).rn C K = 0 := le_antisymm (not_lt.mp fun hr =>
        absurd ((hR.rn_pos_iff hC hK).mp hr) (not_lt.mpr hlt.le)) (hR.rn_nonneg hC hK)
      rw [hR.rn_eq hC hK, min_eq_left hlt.le, mktAt_out H hτ h0 hK hC] at h1
      have h1 : G.P.γ * YM G K C τ - uc G.P * (mktAt G τ).D K = 0 := h1
      have h2 : uc G.P * (mktAt G τ).D K = G.P.γ * (mktAt G τ).top K := by
        show uc G.P * (G.P.γ * (mktAt G τ).top K / uc G.P) = _
        field_simp
      have h3 : YM G K C τ = (mktAt G τ).top K := by
        have hγ := H.reg.γ_pos.ne'
        have h4 : G.P.γ * YM G K C τ = G.P.γ * (mktAt G τ).top K := by linarith
        exact mul_left_cancel₀ hγ h4
      have h5 : N ^ qx G = n ^ qx G := by
        rw [eN, h3]
        show Gτ G τ * (s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P)))) = _
        rw [← top_eqτ H hτ hK, ← hndef]; field_simp
      have h6 : N = n := (Real.rpow_left_inj hN.le hn.le hq0.ne').mp h5
      rw [h6, hDn] at h
      linarith
  have e : rentM G K C τ = G.P.γ * YM G K C τ - uc G.P * min (computeAt (atL G.P N) K) C := by
    rw [hY]; rfl
  rw [e, hR.rn_eq hC hK, mktAt_out H hτ h0 hK hC, hmin]
  rfl

end Props

/-- **Output at the voted split (PROVED)**: production at wage levy
`tau lam s` has the node output of `CompleteLoopVoteLevyHours`. -/
theorem mktAt_out_split {G : HEcon I κ J} (H : HReg G) {K C lam s : ℝ}
    (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ tau lam s)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) :
    (mktAt G (tau lam s)).Y C K = out G K C lam s :=
  mktAt_out H hroom h0 hK hC

/-- **Rent at the voted split (PROVED).** -/
theorem mktAt_rent_split {G : HEcon I κ J} (H : HReg G) {K C lam s : ℝ}
    (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ tau lam s)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) :
    (mktAt G (tau lam s)).rn C K = rentAt G K C lam s :=
  mktAt_rent H hroom h0 hK hC

/-- **At no wage levy this is the existing production (PROVED).** -/
theorem mktAt_zero (G : HEcon I κ J) : mktAt G 0 = hoursMkt G := by
  unfold mktAt hoursMkt s1τ s2τ Gτ s1 s2 G0
  simp

/-- **Witness (PROVED).** In the two-worker economy at capital one,
capacity sixteen and wage levy `1/8` (total levy `1/4`, half on capital
income), production is regular and output is `12`. -/
theorem mktAt_witness :
    MktReg (mktAt witM (1 / 8)) ∧ (mktAt witM (1 / 8)).Y 16 1 = 12 := by
  have hroom : (1 : ℝ) / 8 < 1 - witM.P.α - witM.P.γ := by
    show (1 : ℝ) / 8 < 1 - witP.α - witP.γ
    norm_num [witP]
  refine ⟨mktAt_reg witM_reg hroom (by norm_num), ?_⟩
  rw [mktAt_out witM_reg hroom (by norm_num) one_pos (by norm_num)]
  have h := split_witness.2.1
  unfold out tau at h
  norm_num at h
  exact h

/-- **NEGATIVE: drop the wage room.** At `τ = 1 - α - γ` labour keeps
nothing, so production is not regular. -/
theorem full_wage_levy_NEGATIVE (G : HEcon I κ J) :
    ¬ MktReg (mktAt G (1 - G.P.α - G.P.γ)) := by
  intro hR
  have hω : (mktAt G (1 - G.P.α - G.P.γ)).ω = 0 := by
    simp [mktAt, cd]
  rw [hω] at hR
  exact lt_irrefl 0 hR.ω_pos

#print axioms CompleteLoopVoteLevyMkt.mktAt_reg
#print axioms CompleteLoopVoteLevyMkt.mktAt_out
#print axioms CompleteLoopVoteLevyMkt.mktAt_rent

end CompleteLoopVoteLevyMkt
