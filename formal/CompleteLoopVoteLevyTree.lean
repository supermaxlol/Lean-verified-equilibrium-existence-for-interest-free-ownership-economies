/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyHours
import CompleteLoopVoteTreeHours

/-!
# Votes on the tree when labour's levy part is collected on wages

**Status: PARTIAL / OPEN.** It introduces
split-dependent production and work data: at a node with total levy `lam`
and voted capital share `s`, the wage levy rate is `tau lam s = (1 - s) * lam`
and output, rent, hours, work cost and incomes are recomputed at that rate,
reusing `CompleteLoopVoteLevyHours`. It does not yet prove finite-tree or
infinite-horizon existence. The exact remaining obligations are listed at
the end of this header.

## What is defined here

- `mktAt G τ`: production at chosen hours with wage levy rate `τ`, the
  `τ`-generalisation of `hoursMkt` (which is the case `τ = 0`).
- `SData` / `STree`: voting data whose production and work cost take the
  node's levy and split as arguments, replacing the fixed `VData.prod`
  and `VData.work`.
- `yS`, `rnS`, `hoursS`, `workS`, `capIS`, `wgS`, `numsS`: node output,
  rent, hours, work cost, capital income, net wages and household numbers,
  all recomputed at `tau (lam n) (z n 2)`.
- `ySplitS`: the split counterfactual. Changing the split at node `n`
  recomputes output, rent, hours and incomes at the new rate. This is the
  point where the old `ySplit` only redivided a fixed levy amount.
- `MovesS`: a coalition carries a change under the recomputed incomes.
  Vote equilibrium existence is not proved here.

## Remaining obligations before existence can be claimed

1. `mktAt_reg`, `mktAt_out`, `mktAt_rent` (**PROVED** below):
   regularity and the output and rent identities at every wage levy rate
   below labour's share.
2. Node bounds uniform in the split and household hours optimality
   (**PROVED** below). Capital and capacity floors for an equilibrium
   path are still **OPEN**.
3. Ballot slopes: the exact finite-difference slope and sufficient sign
   conditions are proved below. The smoothed-majority limit and finite
   tree existence are still **OPEN**.
4. Investment ballot: split-dependent `baseS`, `topS`, `spS`, `capOutS`
   and `yInvS` are defined below, with bounds under the floor-rent
   condition. Existence with the investment ballot is still **OPEN**.
5. Infinite horizon is still **OPEN**: it needs equilibrium floors
   uniform in tree length, then a limit argument. Positive net wages at
   the worst split, `(1 - tlo) * lbar < 1 - α - γ`, is binding.
-/

namespace CompleteLoopVoteLevyTree

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopTree
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopHours
  CompleteLoopHoursMarket CompleteLoopVoteHours CompleteLoopVoteLevyHours
  CompleteLoopNodeRange CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeWitness CompleteLoopTreeRangeWitness
  CompleteLoopRepairEquilibrium CrraGeneralSigma

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The labour-market constant at wage levy rate `τ`. -/
noncomputable def Gτ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  Th G ^ (1 / G.ψ) * (1 - G.P.α - G.P.γ - τ)

/-- Output scale, compute slack, at wage levy rate `τ`. -/
noncomputable def s1τ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  (Gτ G τ)⁻¹ * (Gτ G τ * D1 G.P) ^ (qx G / (qx G - r1 G.P))

/-- Output scale, capacity binding, at wage levy rate `τ`. -/
noncomputable def s2τ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  (Gτ G τ)⁻¹ * (Gτ G τ * G.P.A) ^ (qx G / (qx G - r2 G.P))

/-- **Production at chosen hours with wage levy rate `τ`.** Labour keeps
the share `(1 - α - γ - τ) / (1 + ψ)` of the output its hours induce.
At `τ = 0` this is `hoursMkt`. -/
noncomputable def mktAt (G : HEcon I κ J) (τ : ℝ) : Mkt :=
  cd G.P.α G.P.γ ((1 - G.P.α - G.P.γ - τ) / (1 + G.ψ)) (uc G.P)
    (s1τ G τ) (s2τ G τ)
    (theta G.P * (qx G / (qx G - r1 G.P))) (G.P.α * (qx G / (qx G - r2 G.P)))
    (G.P.γ * (qx G / (qx G - r2 G.P)))


section MarketAt

variable {G : HEcon I κ J} (H : HReg G) {τ : ℝ}
include H

theorem Gτ_pos (hτ : τ < 1 - G.P.α - G.P.γ) : 0 < Gτ G τ :=
  mul_pos (Real.rpow_pos_of_pos (Th_pos H) _) (sub_pos.mpr hτ)

theorem top_eqτ {K : ℝ} (hτ : τ < 1 - G.P.α - G.P.γ) (hK : 0 < K) :
    ((Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P))) ^ qx G / Gτ G τ
      = s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P))) := by
  have h1 := mul_pos (Gτ_pos H hτ) (D1_pos H.reg)
  have h2 := Real.rpow_pos_of_pos hK (theta G.P)
  rw [← Real.rpow_mul (mul_pos h1 h2).le, one_div_mul_eq_div, Real.mul_rpow h1.le h2.le,
    ← Real.rpow_mul hK.le]
  unfold s1τ
  ring

theorem bs_eqτ {K C : ℝ} (hτ : τ < 1 - G.P.α - G.P.γ) (hK : 0 < K) (hC : 0 < C) :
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

theorem n1τ_pos {K : ℝ} (hτ : τ < 1 - G.P.α - G.P.γ) (hK : 0 < K) :
    0 < (Gτ G τ * D1 G.P * K ^ theta G.P) ^ (1 / (qx G - r1 G.P)) :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (Gτ_pos H hτ) (D1_pos H.reg))
    (Real.rpow_pos_of_pos hK _)) _

theorem mktAt_meet (hτ : τ < 1 - G.P.α - G.P.γ) {K : ℝ} (hK : 0 < K) :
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

/-- **Production at chosen hours and wage levy rate `τ` meets the votes'
conditions (PROVED)** for `0 ≤ τ < 1 - α - γ`. -/
theorem mktAt_reg (h0 : 0 ≤ τ) (hτ : τ < 1 - G.P.α - G.P.γ) :
    MktReg (mktAt G τ) := by
  have hP := H.reg
  have hag := one_sub_ag_pos H
  have hroom : 0 < 1 - G.P.α - G.P.γ - τ := sub_pos.mpr hτ
  have hG := Gτ_pos H hτ
  have hq := qx_gt H
  have h1 := q1_pos H
  have h2 := q2_pos H
  have hθ := theta_mem H
  have hr1 := r1_eq H
  have hr2 : r2 G.P = 1 - G.P.α - G.P.γ := rfl
  have hq0 : 0 < qx G := by linarith
  refine cd_reg hP.α_pos hP.γ_pos (div_pos hroom (by linarith [H.ψ_pos])) ?_ ?_ ?_
    hP.unitCost_pos
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG (D1_pos hP)) _))
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG hP.A_pos) _))
    (mul_pos hθ.1 (div_pos hq0 h1)) ?_ (mul_pos hP.α_pos (div_pos hq0 h2)) ?_
    fun hK => mktAt_meet H hτ hK
  · have hle : (1 - G.P.α - G.P.γ - τ) / (1 + G.ψ) ≤ 1 - G.P.α - G.P.γ :=
      (div_le_self hroom.le (by linarith [H.ψ_pos])).trans (by linarith)
    linarith
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.α_pos (sub_pos.mpr hq), hP.α_pos, mul_pos hag (sub_pos.mpr hq)]
  · rw [mul_div_assoc', le_div_iff₀ h2, hr2]
    nlinarith [mul_pos hP.γ_pos hag]
  · rw [mul_div_assoc', div_lt_one h1, hr1]
    nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hq)]
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.γ_pos (sub_pos.mpr hq), hP.γ_pos, mul_pos hag (sub_pos.mpr hq)]

/-- **Its output is the cleared labour market output at rate `τ` (PROVED).** -/
theorem mktAt_out (h0 : 0 ≤ τ) (hτ : τ < 1 - G.P.α - G.P.γ)
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C) : (mktAt G τ).Y C K = YM G K C τ := by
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

/-- **Its rent is the cleared compute market rent at rate `τ` (PROVED).** -/
theorem mktAt_rent [DecidableEq J] (h0 : 0 ≤ τ) (hτ : τ < 1 - G.P.α - G.P.γ)
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C) : (mktAt G τ).rn C K = rentM G K C τ := by
  classical
  have hG := Gτ_pos H hτ
  have hR := mktAt_reg H h0 hτ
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
      rw [hR.rn_eq hC hK, min_eq_left hlt.le, mktAt_out H h0 hτ hK hC] at h1
      have h1 : G.P.γ * YM G K C τ - uc G.P * (mktAt G τ).D K = 0 := h1
      have h2 : uc G.P * (mktAt G τ).D K = G.P.γ * (mktAt G τ).top K := by
        show uc G.P * (G.P.γ * (mktAt G τ).top K / uc G.P) = _
        field_simp
      have h3 : YM G K C τ = (mktAt G τ).top K := by
        have := H.reg.γ_pos.ne'
        have h4 : G.P.γ * YM G K C τ = G.P.γ * (mktAt G τ).top K := by linarith
        exact mul_left_cancel₀ this h4
      have h5 : N ^ qx G = n ^ qx G := by
        rw [eN, h3]
        show Gτ G τ * (s1τ G τ * K ^ (theta G.P * (qx G / (qx G - r1 G.P)))) = _
        rw [← top_eqτ H hτ hK, ← hndef]; field_simp
      have h6 : N = n := (Real.rpow_left_inj hN.le hn.le hq0.ne').mp h5
      rw [h6, hDn] at h
      linarith
  have e : rentM G K C τ = G.P.γ * YM G K C τ
      - uc G.P * min (computeAt (atL G.P N) K) C := by
    rw [hY]; rfl
  rw [e, hR.rn_eq hC hK, mktAt_out H h0 hτ hK hC, hmin]
  rfl

end MarketAt

/-- **Split-dependent voting data.** Production and work cost take the
node's total levy and voted split. -/
structure SData (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] where
  G : HEcon I κ J
  x0 : I → ℝ
  dc : ℝ
  bc : ℝ
  tlo : ℝ
  thi : ℝ
  rule : VotingRulesOnMenu.VotingRule I

/-- Production at total levy `lam` and capital share `s`. -/
noncomputable def prodAt (D : SData I κ J) (lam s : ℝ) : Mkt :=
  mktAt D.G (tau lam s)

/-- Household `j`'s work cost at capacity `C`, capital `K`, levy `lam`
and split `s`, at the hours it chooses there. -/
noncomputable def workAt (D : SData I κ J) (j : I) (C K lam s : ℝ) : ℝ :=
  cost D.G.ψ (D.G.χ j) (hoursAt D.G K C lam s j)

/-- The split-dependent economy on a finite tree of shocks. -/
structure STree (Nd I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] extends SData I κ J where
  tr : CompleteLoopTree.Tree Nd
  lam : Nd → ℝ
  kap : Nd → ℝ
  pr : Nd → ℝ
  cl : Nd → ℝ

section Node

variable (V : STree Nd I κ J) (z : Plan Nd)

/-- Capital at a node, as in `kN` with the plain reading. -/
noncomputable def kS (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.G.P.K0
  | some m => z m 0

/-- Capacity at a node. -/
noncomputable def capS (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => capTot V.G.P
  | some m => z m 1

/-- **Output at a node, recomputed at the voted split.** -/
noncomputable def yS (n : Nd) : ℝ := out V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)

/-- **Compute rent at a node, recomputed at the voted split.** -/
noncomputable def rnS (n : Nd) : ℝ :=
  rentAt V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)

/-- **Chosen hours at a node, responding to the split.** -/
noncomputable def hoursS (j : I) (n : Nd) : ℝ :=
  hoursAt V.G (kS V z n) (capS V z n) (V.lam n) (z n 2) j

/-- Another date can follow the node. -/
def InnerS (n : Nd) : Prop := ∃ k, V.tr.par k = some n

/-- The first call on split-dependent rent: keeping capacity at its floor. -/
noncomputable def baseS (n : Nd) : ℝ :=
  V.bc * max 0 (V.cl n - (1 - V.dc) * capS V z n)

/-- The most useful investment at the voted split: at most its rent, and
never beyond next-node demand at the capital carried out. -/
noncomputable def topS (n : Nd) : ℝ :=
  min (rnS V z n)
    (V.bc * max 0 ((prodAt V.toSData (V.lam n) (z n 2)).D (z n 0)
      - (1 - V.dc) * capS V z n))

open Classical in
/-- Investment at a node when the voted share is `θ`. Nothing is invested
at a last date. -/
noncomputable def spS (n : Nd) (θ : ℝ) : ℝ :=
  if InnerS V n then baseS V z n + θ * (topS V z n - baseS V z n) else 0

/-- Investment in force, through the split-dependent floor rule. -/
noncomputable def investS (n : Nd) : ℝ := spS V z n (z n 3)

open Classical in
/-- Capacity carried out under the split-dependent investment rule. -/
noncomputable def capOutS (n : Nd) : ℝ :=
  if InnerS V n then (1 - V.dc) * capS V z n + investS V z n / V.bc else V.cl n

/-- Capital income at a node: capital's share less its part of the levy,
rent paid out after investment, and undepreciated capital. -/

noncomputable def capIS (n : Nd) : ℝ :=
  (V.G.P.α - z n 2 * V.lam n) * yS V z n + (rnS V z n - investS V z n)
    + (1 - V.G.P.δ) * kS V z n

/-- Net wages: labour's share of the output the split induces, less the
cost of work, divided by labour shares through `ell`. The wage levy is
already inside the market, so there is no head charge. -/
noncomputable def wgS (n : Nd) : ℝ :=
  ((1 - V.G.P.α - V.G.P.γ - tau (V.lam n) (z n 2)) / (1 + V.G.ψ)) * yS V z n

/-- The returns and incomes households face, split-dependent. -/
noncomputable def numsS : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => capIS V z n / kS V z n, fun j n => ell V.G j * wgS V z n)

end Node

section Counterfactual

variable [Fintype Nd] (V : STree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Claim share brought into a node. -/
noncomputable def xS (n : Nd) (j : I) : ℝ :=
  (match V.tr.par n with
    | none => V.x0 j * V.G.P.K0
    | some m => a j m) / kS V z n

open Classical in
/-- **Incomes when the split at node `n` becomes `s`, recomputed.**
Output, rent, hours and work cost at `n` are those of the labour market
at wage levy rate `tau (lam n) s`. Household resources there are
`nodeRes` at the new split; the income change is the exact finite
difference `nodeRes_sub`, including output and rent corrections. -/
noncomputable def ySplitS (n : Nd) (s : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsS V z).2 j k
    + if k = n then
        nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s (xS V z a n j)
            (ell V.G j) (investS V z n)
          - nodeRes V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)
            (xS V z a n j) (ell V.G j) (investS V z n)
      else 0

/-- Household income at node `k` if capacity there were `C`, with output,
rent and hours recomputed at that node's own split. -/
noncomputable def incS (j : I) (k : Nd) (C : ℝ) : ℝ :=
  xS V z a k j * ((V.G.P.α - z k 2 * V.lam k)
      * out V.G (kS V z k) C (V.lam k) (z k 2)
    + rentAt V.G (kS V z k) C (V.lam k) (z k 2))
  + ell V.G j * ((1 - V.G.P.α - V.G.P.γ - tau (V.lam k) (z k 2))
      * out V.G (kS V z k) C (V.lam k) (z k 2) / (1 + V.G.ψ))

/-- Capacity carried out of `n` at investment share `θ`. -/
noncomputable def capThS (n : Nd) (θ : ℝ) : ℝ :=
  (1 - V.dc) * capS V z n + spS V z n θ / V.bc

open Classical in
/-- **Incomes when the investment share at `n` becomes `θ`, recomputed.**
Owners pay the change at `n`; child incomes move through capacity, with
their own output, rent and hours recomputed at their splits. -/
noncomputable def yInvS (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsS V z).2 j k
    + ((if k = n then xS V z a n j * (investS V z n - spS V z n θ) else 0)
      + if V.tr.par k = some n then
          incS V z a j k (capThS V z n θ) - incS V z a j k (capThS V z n (z n 3))
        else 0)

/-- A coalition carries a change under the recomputed incomes. -/
def MovesS (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
    ∀ i ∈ G, ∃ b : Nd → ℝ, (∀ k, ¬ Below V.tr n k → b k = a i k) ∧
      (∀ k, 0 < (numsS V z).1 k *
          (match V.tr.par k with | none => V.x0 i * V.G.P.K0 | some m => b m)
        + y' i k - b k)

end Counterfactual


section EquilibriumTarget

variable [Fintype Nd] (V : STree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- The households' side of the split-dependent tree economy. -/
noncomputable def frameS (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := V.tr
  K0 := V.G.P.K0
  R := fun _ _ => 0
  y := fun _ _ _ => 0
  F0 := fun j => V.x0 j * V.G.P.K0
  π := fun j n => V.G.P.β j ^ V.tr.rank n * V.pr n
  u := ut
  κ := V.kap
  dep := V.G.P.δ

/-- Household `j` gains when its incomes become `y'`, under recomputed
split-dependent returns and incomes. -/
def GainsS (j : I) (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frameS V fun j => crraUtility (V.G.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frameS V fun j => crraUtility (V.G.σ j)) (numsS V z).1 y' j b k) ∧
    uN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j) (numsS V z).1
        (numsS V z).2 j (a j)
      < uN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j) (numsS V z).1 y' j b

/-- A decisive coalition carries a change when every member gains. -/
def MovesGainS (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
    ∀ i ∈ G, GainsS V z a i n y'

/-- **The finite-tree equilibrium target (OPEN: existence not proved).**
Best plans, clearing, split-dependent capacity build, ranges, and no
decisive coalition gains from another split or investment share, with
both counterfactuals recomputed. -/
structure VoteEqS : Prop where
  best : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
    (numsS V z).1 (numsS V z).2 j (a j)
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOutS V z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc V.tlo V.thi
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ s ∈ Set.Icc V.tlo V.thi,
    ¬ MovesGainS V z a n (ySplitS V z a n s)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesGainS V z a n (yInvS V z a n θ)

end EquilibriumTarget

/-- **Standing conditions**, including quota at least one half and
positive net wages at the worst split. -/
structure SHypS (V : STree Nd I κ J) (lbar : ℝ) : Prop where
  hreg : HReg V.G
  σ_gt_one : ∀ j, 1 < V.G.σ j
  lam_nonneg : ∀ n, 0 ≤ V.lam n
  lam_le : ∀ n, V.lam n ≤ lbar
  tlo_nonneg : 0 ≤ V.tlo
  tlo_le : V.tlo ≤ V.thi
  thi_le_one : V.thi ≤ 1
  cap_ok : V.thi * lbar < V.G.P.α
  /-- positive net wages even at the smallest capital share -/
  wage_ok : (1 - V.tlo) * lbar < 1 - V.G.P.α - V.G.P.γ
  quota : 1 / 2 ≤ V.rule.quota
  weights_cont : ∀ j, Continuous fun x => V.rule.weights x j

section NodeBounds

variable {G : HEcon I κ J} (H : HReg G) {K C lam s tlo thi lbar : ℝ}
include H

/-- Output, labour, rent and hours are bounded uniformly over the ballot
interval. The lower bounds are at the worst wage levy rate
`(1 - tlo) * lbar`; the upper bounds are at no wage levy. These are node
bounds, not yet equilibrium capital or capacity floors. -/
theorem node_uniform_bounds [DecidableEq J] (hK : 0 < K) (hC : 0 < C)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ lbar) (hs : s ∈ Set.Icc tlo thi)
    (hthi : thi ≤ 1) (htlo : tlo ≤ thi)
    (hwage : (1 - tlo) * lbar < 1 - G.P.α - G.P.γ) :
    YM G K C ((1 - tlo) * lbar) ≤ out G K C lam s ∧
      out G K C lam s ≤ YM G K C 0 ∧
      NM G K C ((1 - tlo) * lbar) ≤ labour G K C lam s ∧
      labour G K C lam s ≤ NM G K C 0 ∧
      rentM G K C ((1 - tlo) * lbar) ≤ rentAt G K C lam s ∧
      rentAt G K C lam s ≤ rentM G K C 0 ∧
      ∀ j, 0 < G.e j →
        hM G K C ((1 - tlo) * lbar) j ≤ hoursAt G K C lam s j ∧
          hoursAt G K C lam s j ≤ hM G K C 0 j := by
  have htau0 : 0 ≤ tau lam s := mul_nonneg (by linarith [hs.2]) hlam0
  have htau_le : tau lam s ≤ (1 - tlo) * lbar := by
    unfold tau
    exact mul_le_mul (by linarith [hs.1]) hlam hlam0 (by linarith [htlo, hthi])
  have htau_room : tau lam s < 1 - G.P.α - G.P.γ := lt_of_le_of_lt htau_le hwage
  have hworst0 : 0 ≤ (1 - tlo) * lbar := htau0.trans htau_le
  -- compare the actual rate with the worst rate
  have hlow : YM G K C ((1 - tlo) * lbar) ≤ YM G K C (tau lam s) ∧
      NM G K C ((1 - tlo) * lbar) ≤ NM G K C (tau lam s) ∧
      rentM G K C ((1 - tlo) * lbar) ≤ rentM G K C (tau lam s) ∧
      ∀ j, 0 < G.e j → hM G K C ((1 - tlo) * lbar) j ≤ hM G K C (tau lam s) j := by
    rcases htau_le.eq_or_lt with he | hlt
    · rw [← he]; exact ⟨le_rfl, le_rfl, le_rfl, fun j _ => le_rfl⟩
    · obtain ⟨hN, hY, hh, hr⟩ := levy_moves_hours H hK hC htau0 hlt hwage
      exact ⟨hY.le, hN.le, hr, fun j hj => (hh j hj).le⟩
  have hhigh : YM G K C (tau lam s) ≤ YM G K C 0 ∧
      NM G K C (tau lam s) ≤ NM G K C 0 ∧
      rentM G K C (tau lam s) ≤ rentM G K C 0 ∧
      ∀ j, 0 < G.e j → hM G K C (tau lam s) j ≤ hM G K C 0 j := by
    rcases htau0.eq_or_lt with he | hlt
    · rw [← he]; exact ⟨le_rfl, le_rfl, le_rfl, fun j _ => le_rfl⟩
    · obtain ⟨hN, hY, hh, hr⟩ := levy_moves_hours H hK hC le_rfl hlt htau_room
      exact ⟨hY.le, hN.le, hr, fun j hj => (hh j hj).le⟩
  exact ⟨hlow.1, hhigh.1, hlow.2.1, hhigh.2.1, hlow.2.2.1, hhigh.2.2.1,
    fun j hj => ⟨hlow.2.2.2 j hj, hhigh.2.2.2 j hj⟩⟩

/-- **Hours are optimal at the split-dependent wage (PROVED).** Each
household's hours maximise net pay less work cost at the wage induced by
the split, with no head charge. -/
theorem node_hours_best [DecidableEq J] (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ) (j : I) :
    ∀ n, 0 ≤ n →
      wM G K C (tau lam s) * G.e j * n - cost G.ψ (G.χ j) n
        ≤ wM G K C (tau lam s) * G.e j * hoursAt G K C lam s j
            - cost G.ψ (G.χ j) (hoursAt G K C lam s j) ∧
      (wM G K C (tau lam s) * G.e j * n - cost G.ψ (G.χ j) n
        = wM G K C (tau lam s) * G.e j * hoursAt G K C lam s j
            - cost G.ψ (G.χ j) (hoursAt G K C lam s j) →
        n = hoursAt G K C lam s j) :=
  (market_clears H hK hC h0 hroom).1 j

end NodeBounds

section Slopes

variable {G : HEcon I κ J} (H : HReg G) {K C lam s s' x ell invest : ℝ}
include H

/-- **The exact ballot slope (PROVED).** It is the fixed-output slope plus
output and rent corrections divided by the split change. -/
theorem nodeRes_slope (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (h0' : 0 ≤ tau lam s') (hroom' : tau lam s' < 1 - G.P.α - G.P.γ)
    (hs : s < s') :
    (nodeRes G K C lam s' x ell invest - nodeRes G K C lam s x ell invest) / (s' - s)
      = lam * (ell / (1 + G.ψ) - x) * out G K C lam s'
        + (x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
            - lam * (x * s + ell * (1 - s) / (1 + G.ψ)))
          * ((out G K C lam s' - out G K C lam s) / (s' - s))
        + x * ((rentAt G K C lam s' - rentAt G K C lam s) / (s' - s)) := by
  rw [nodeRes_sub H hK hC h0 hroom h0' hroom']
  field_simp

/-- **A sufficient sign condition for the corrected slope (PROVED).** If
labour's share beats the claim share, the output-correction coefficient is
nonnegative and the claim share is nonnegative, moving the split toward
capital raises node resources. This is not claimed as necessary. -/
theorem nodeRes_mono_of_slope [DecidableEq J] (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 < lam) (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (hx : 0 ≤ x) (hell : x < ell / (1 + G.ψ))
    (hcoef : 0 ≤ x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
      - lam * (x * s + ell * (1 - s) / (1 + G.ψ))) :
    nodeRes G K C lam s x ell invest < nodeRes G K C lam s' x ell invest := by
  have h0 : 0 ≤ tau lam s := mul_nonneg (by linarith) hlam.le
  have h0' : 0 ≤ tau lam s' := mul_nonneg (by linarith) hlam.le
  have hroom' : tau lam s' < 1 - G.P.α - G.P.γ := by
    refine lt_of_le_of_lt ?_ hroom
    unfold tau
    exact mul_le_mul_of_nonneg_right (by linarith) hlam.le
  obtain ⟨-, hY, -, hr⟩ := split_market_moves H hK hC hlam hs hs' hroom
  have hout : 0 < out G K C lam s' :=
    YH_pos (mkt_reg H hC h0' hroom') hK
  have hdiff := nodeRes_sub (x := x) (ell := ell) (invest := invest) H hK hC h0 hroom h0' hroom'
  have h1 : 0 < (s' - s) * lam * (ell / (1 + G.ψ) - x) * out G K C lam s' :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hs) hlam) (sub_pos.mpr hell)) hout
  have h2 : 0 ≤ (x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
        - lam * (x * s + ell * (1 - s) / (1 + G.ψ)))
      * (out G K C lam s' - out G K C lam s) :=
    mul_nonneg hcoef (sub_nonneg.mpr hY.le)
  have h3 : 0 ≤ x * (rentAt G K C lam s' - rentAt G K C lam s) :=
    mul_nonneg hx (sub_nonneg.mpr hr)
  linarith

end Slopes

section InvestmentBounds

variable {V : STree Nd I κ J} {z : Plan Nd} (n : Nd) {θ : ℝ}

/-- Split-dependent investment bounds, under the floor-rent condition that
the rent at the voted split covers the capacity floor. -/
theorem spS_bounds (hbase : baseS V z n ≤ topS V z n)
    (hrent : 0 ≤ rnS V z n)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    spS V z n θ ≤ rnS V z n ∧
      (InnerS V n → baseS V z n ≤ spS V z n θ ∧ spS V z n θ ≤ topS V z n) := by
  have htop : topS V z n ≤ rnS V z n := min_le_left _ _
  by_cases hi : InnerS V n
  · have e : spS V z n θ = baseS V z n + θ * (topS V z n - baseS V z n) := by
      unfold spS; exact ite_eq_left hi
    rw [e]
    constructor
    · have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr hbase)
      linarith
    · intro _
      constructor
      · have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr hbase)
        linarith
      · have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr hbase)
        linarith
  · have e : spS V z n θ = 0 := by unfold spS; exact ite_eq_right hi
    rw [e]
    exact ⟨hrent, fun hh => absurd hh hi⟩

end InvestmentBounds


end CompleteLoopVoteLevyTree

#print axioms CompleteLoopVoteLevyTree.mktAt_reg
#print axioms CompleteLoopVoteLevyTree.mktAt_out
#print axioms CompleteLoopVoteLevyTree.mktAt_rent
#print axioms CompleteLoopVoteLevyTree.node_uniform_bounds
#print axioms CompleteLoopVoteLevyTree.node_hours_best
#print axioms CompleteLoopVoteLevyTree.nodeRes_slope
#print axioms CompleteLoopVoteLevyTree.nodeRes_mono_of_slope
#print axioms CompleteLoopVoteLevyTree.spS_bounds
