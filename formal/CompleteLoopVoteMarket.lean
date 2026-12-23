/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteEconomy

/-!
# Production as an input: output, rent and wages at given capital and capacity

The votes need only a few facts about production. This file names them, so
the vote theorems hold for any production side that has them.

- `Mkt`: output, compute rent, demand for compute, and the shares of capital,
  compute and labour, as functions of capital and capacity.
- `MktReg`: what the votes ask. Output rises in both inputs and falls per unit
  of capital. Below demand it is `bs K * C ^ g` with `g < 1`. The rent is what
  compute's share leaves after running cost, and is positive exactly when
  capacity binds. Labour's share `ω` may be less than `1 - α - γ`, the rest
  being the cost of work.
- `fixedL_reg` (**PROVED**): the core's production, with labour fixed and
  compute rationed, meets all of it.

**Limit.** Output does not depend on who pays the levy. With chosen hours this
needs labour's part of the levy to be a head charge.
-/

namespace CompleteLoopVoteMarket

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopVoteEconomy

/-- **The production side of one date.** `Y C K` is output, `rn C K` the rent
of compute, `D K` the demand for compute at unit cost, `top K` the most that
capital `K` can produce, and `bs K * C ^ g` output when capacity binds.
Capital is paid the share `α` of output, compute the share `γ`, and labour is
left with the share `ω` after the cost of its work. -/
structure Mkt where
  (Y rn : ℝ → ℝ → ℝ)
  (D top bs : ℝ → ℝ)
  (α γ ω g uc : ℝ)

/-- **What the votes ask of production.** -/
structure MktReg (m : Mkt) : Prop where
  α_pos : 0 < m.α
  γ_pos : 0 < m.γ
  ω_pos : 0 < m.ω
  -- work may cost something, so labour keeps at most its share
  shares : m.α + m.γ + m.ω ≤ 1
  g_lt_one : m.g < 1
  γ_le_g : m.γ ≤ m.g
  uc_pos : 0 < m.uc
  D_pos : ∀ {K}, 0 < K → 0 < m.D K
  D_mono : ∀ {K K'}, 0 < K → K ≤ K' → m.D K ≤ m.D K'
  D_cont : ContinuousOn m.D (Set.Ioi 0)
  bs_pos : ∀ {K}, 0 < K → 0 < m.bs K
  bs_mono : ∀ {K K'}, 0 < K → K ≤ K' → m.bs K ≤ m.bs K'
  bs_cont : ContinuousOn m.bs (Set.Ioi 0)
  Y_pos : ∀ {C K}, 0 < C → 0 < K → 0 < m.Y C K
  Y_mono : ∀ {C C' K K'}, 0 < C → C ≤ C' → 0 < K → K ≤ K' → m.Y C K ≤ m.Y C' K'
  Y_div_anti : ∀ {C K K'}, 0 < C → 0 < K → K ≤ K' → m.Y C K' / K' ≤ m.Y C K / K
  Y_cont : ContinuousOn (fun p : ℝ × ℝ => m.Y p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)
  Y_binding : ∀ {C K}, 0 < C → 0 < K → C ≤ m.D K → m.Y C K = m.bs K * C ^ m.g
  Y_le_top : ∀ {C K}, 0 < C → 0 < K → m.Y C K ≤ m.top K
  top_mono : ∀ {K K'}, 0 < K → K ≤ K' → m.top K ≤ m.top K'
  top_div_anti : ∀ {K K'}, 0 < K → K ≤ K' → m.top K' / K' ≤ m.top K / K
  -- compute is paid its share: running cost of what is used, and rent
  rn_eq : ∀ {C K}, 0 < C → 0 < K → m.rn C K = m.γ * m.Y C K - m.uc * min (m.D K) C
  rn_nonneg : ∀ {C K}, 0 < C → 0 < K → 0 ≤ m.rn C K
  rn_pos_iff : ∀ {C K}, 0 < C → 0 < K → (0 < m.rn C K ↔ C < m.D K)
  -- at demand the last unit of compute earns its running cost
  at_demand : ∀ {K}, 0 < K → m.γ * (m.bs K * m.D K ^ (m.g - 1)) = m.uc

section Facts

variable {m : Mkt} (H : MktReg m)
include H

theorem αγ_lt_one : m.α + m.γ < 1 := by linarith [H.shares, H.ω_pos]

theorem rn_le {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : m.rn C K ≤ m.γ * m.Y C K := by
  rw [H.rn_eq hC hK]
  linarith [mul_pos H.uc_pos (lt_min (H.D_pos hK) hC)]

/-- Rent moves continuously with capacity and capital. -/
theorem rn_cont : ContinuousOn (fun p : ℝ × ℝ => m.rn p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ => m.γ * m.Y p.1 p.2 - m.uc * min (m.D p.2) p.1)
    ?_ fun p hp => H.rn_eq hp.1 hp.2
  exact (continuousOn_const.mul H.Y_cont).sub (continuousOn_const.mul
    ((H.D_cont.comp continuousOn_snd fun p hp => hp.2).inf continuousOn_fst))

/-- Below demand another unit of compute adds at least `g / γ` times its
running cost to output. With labour fixed that is its running cost. -/
theorem uc_le_marginal {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (hD : C ≤ m.D K) :
    m.g / m.γ * m.uc ≤ m.g * (m.bs K * C ^ (m.g - 1)) := by
  have h1 := H.at_demand hK
  have hp := Real.rpow_pos_of_pos hC (m.g - 1)
  have h2 : m.D K ^ (m.g - 1) ≤ C ^ (m.g - 1) :=
    Real.rpow_le_rpow_of_nonpos hC hD (by linarith [H.g_lt_one])
  have h3 := mul_le_mul_of_nonneg_left h2 (H.bs_pos hK).le
  have h4 := H.γ_pos.ne'
  rw [← h1, show m.g / m.γ * (m.γ * (m.bs K * m.D K ^ (m.g - 1)))
    = m.g * (m.bs K * m.D K ^ (m.g - 1)) by field_simp]
  exact mul_le_mul_of_nonneg_left h3 (H.γ_pos.le.trans H.γ_le_g)

end Facts

/-! ## Fixed labour is one case -/

section Fixed

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Production of the core, with labour fixed and compute rationed. -/
noncomputable def fixedL (P : CanonicalPrimitives I κ J) : Mkt where
  Y := outC P
  rn := rentC P
  D := computeAt P
  top := outY P
  bs := bse P
  α := P.α
  γ := P.γ
  ω := 1 - P.α - P.γ
  g := P.γ
  uc := uc P

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

omit [DecidableEq I] in
theorem outC_mono {C C' K K' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hK : 0 < K) (hKK : K ≤ K') :
    outC P C K ≤ outC P C' K' :=
  min_le_min (outY_mono hP hK hKK) (mul_le_mul (bse_mono hP hK hKK)
    (Real.rpow_le_rpow hC.le hCC hP.γ_pos.le) (Real.rpow_nonneg hC.le _)
    (bse_pos hP (hK.trans_le hKK)).le)

omit [DecidableEq I] in
/-- Output over capital falls in capital. -/
theorem outC_div_anti (hαγ : P.α + P.γ < 1) {C K K' : ℝ} (hC : 0 < C) (hK : 0 < K) (hKK : K ≤ K') :
    outC P C K' / K' ≤ outC P C K / K := by
  have h := resR_ratio_anti (atCap_regular hP hC) hαγ hK hKK
  have hK' := hK.trans_le hKK
  have e : ∀ {y : ℝ}, 0 < y → resR (atCap P C) y / y = (1 - P.δ) + P.α * (outC P C y / y) := by
    intro y hy
    unfold resR
    rw [← outC_eq hP]
    show ((1 - P.δ) * y + P.α * outC P C y) / y = _
    field_simp
  rw [e hK, e hK'] at h
  exact le_of_mul_le_mul_left (by linarith) hP.α_pos

omit [DecidableEq I] in
theorem outY_div_anti (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    outY P K' / K' ≤ outY P K / K := by
  have hθ : theta P - 1 ≤ 0 := by
    have : theta P < 1 := by
      unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith
    linarith
  rw [outY_div hP hK, outY_div hP (hK.trans_le hKK)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK hKK hθ) (Atil_pos hP).le

omit [DecidableEq I] in
/-- Demand for compute rises with capital. -/
theorem computeAt_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : computeAt P K ≤ computeAt P K' := by
  unfold computeAt FirmOptimalComputeDemand.Cstar
  have hb : FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
      ≤ FirmOptimalComputeDemand.base P.A P.α P.γ K' P.Lbar := bse_mono hP hK hKK
  have hb0 : 0 < FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar := bse_pos hP hK
  have hu := hP.unitCost_pos
  have hg := hP.γ_pos
  have hq : 0 ≤ P.γ * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
      / JointComputeFactorChoice.unitCost P.q P.a := (div_pos (mul_pos hg hb0) hu).le
  have hg1 : 0 ≤ 1 / (1 - P.γ) := (one_div_pos.mpr (by linarith [hP.γ_lt_one])).le
  refine Real.rpow_le_rpow hq ?_ hg1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hg.le) hu.le

omit [DecidableEq I] hP [Fintype I] [Fintype κ] [Fintype J] in
theorem bse_contOn : ContinuousOn (bse P) (Set.Ioi 0) := by
  unfold bse FirmOptimalComputeDemand.base
  exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))).mul
    continuousOn_const

omit [DecidableEq I] in
theorem demand_contOn : ContinuousOn (computeAt P) (Set.Ioi 0) := by
  unfold computeAt FirmOptimalComputeDemand.Cstar
  refine ContinuousOn.rpow_const ?_ fun x hx => Or.inl ?_
  · exact (continuousOn_const.mul bse_contOn).div continuousOn_const
      fun _ _ => hP.unitCost_pos.ne'
  · exact (div_pos (mul_pos hP.γ_pos (bse_pos hP hx)) hP.unitCost_pos).ne'

omit [DecidableEq I] in
/-- **The core's production meets every condition (PROVED)** when labour's
share is positive. -/
theorem fixedL_reg [DecidableEq J] (hαγ : P.α + P.γ < 1) : MktReg (fixedL P) where
  α_pos := hP.α_pos
  γ_pos := hP.γ_pos
  ω_pos := by show 0 < 1 - P.α - P.γ; linarith
  shares := by show P.α + P.γ + (1 - P.α - P.γ) ≤ 1; linarith
  g_lt_one := hP.γ_lt_one
  γ_le_g := le_rfl
  uc_pos := hP.unitCost_pos
  D_pos := fun hK => computeAt_pos hP hK
  D_mono := fun hK hKK => computeAt_mono hP hK hKK
  D_cont := demand_contOn hP
  bs_pos := fun hK => bse_pos hP hK
  bs_mono := fun hK hKK => bse_mono hP hK hKK
  bs_cont := bse_contOn
  Y_pos := fun hC hK => outC_pos hP hC hK
  Y_mono := fun hC hCC hK hKK => outC_mono hP hC hCC hK hKK
  Y_div_anti := fun hC hK hKK => outC_div_anti hP hαγ hC hK hKK
  Y_cont := ((outY_contOn hP).comp continuousOn_snd fun p hp => hp.2).inf
    ((bse_contOn.comp continuousOn_snd fun p hp => hp.2).mul
      (continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1)))
  Y_binding := fun hC hK hD => outC_binding hP hC hK hD
  Y_le_top := fun _ _ => min_le_left _ _
  top_mono := fun hK hKK => outY_mono hP hK hKK
  top_div_anti := fun hK hKK => outY_div_anti hP hαγ hK hKK
  rn_eq := fun _ _ => rfl
  rn_nonneg := fun hC hK => rentC_nonneg hP hαγ hC hK
  rn_pos_iff := fun hC hK => rentC_pos_iff hP hαγ hC hK
  at_demand := fun {K} hK => by
    have h1 : computeAt P K ^ (1 - P.γ) = P.γ * bse P K / uc P :=
      FirmOptimalComputeDemand.cstar_pow _ _ _ _ _ _ hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one
        hP.unitCost_pos
    have hu : uc P ≠ 0 := (show 0 < uc P from hP.unitCost_pos).ne'
    have hD := computeAt_pos hP hK
    have hb := (bse_pos hP hK).ne'
    have hg := hP.γ_pos.ne'
    show P.γ * (bse P K * computeAt P K ^ (P.γ - 1)) = uc P
    rw [show P.γ - 1 = -(1 - P.γ) by ring, Real.rpow_neg hD.le, h1]
    field_simp

end Fixed

end CompleteLoopVoteMarket

#print axioms CompleteLoopVoteMarket.αγ_lt_one
#print axioms CompleteLoopVoteMarket.rn_le
#print axioms CompleteLoopVoteMarket.rn_cont
#print axioms CompleteLoopVoteMarket.uc_le_marginal
#print axioms CompleteLoopVoteMarket.outC_mono
#print axioms CompleteLoopVoteMarket.outC_div_anti
#print axioms CompleteLoopVoteMarket.outY_div_anti
#print axioms CompleteLoopVoteMarket.computeAt_mono
#print axioms CompleteLoopVoteMarket.bse_contOn
#print axioms CompleteLoopVoteMarket.demand_contOn
#print axioms CompleteLoopVoteMarket.fixedL_reg
