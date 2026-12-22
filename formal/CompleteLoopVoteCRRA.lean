/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteHouseholds
import CompleteLoopVoteBallot

/-!
# Votes in an economy with CRRA households and any depreciation

The log votes (`CompleteLoopVoteEconomy`) need full depreciation. Here the
same two votes, who pays the levy and how much rent is invested in
compute, sit on the CRRA household side of `CompleteLoopVoteHouseholds`,
at any depreciation rate. Output, the compute market and capacity are
those of the log version (`outC`, `rentC`).

A path (`Path5`) holds capital, capacity, the levy split, the voted
investment share, and capital income over total wealth.

**The capacity floor is a rule of the economy, not a bound on the
equilibrium.** The first call on the rent (`baseC`) keeps capacity at the
floor `cl`. Households vote on the rest. One inequality on primitives
(`floor_rent`) makes the rent enough for it at every capital level in the
range (`base_le_rent`).

- `ret_mem`, `blk_hyp` (**PROVED**): on the whole box the return stays in its
  range, and the household side meets its hypotheses.
- `nextK_mem`, `nextC_mem`, `nextU_mem` (**PROVED**): the map stays in the box.
- `claims_nonneg` (**PROVED**): claim shares, the vote weights' input, are
  never negative anywhere in the box.

**Named assumptions** (`CBase`). The capital range (`top`, `bot`), the return
range (`ret_lo`, `ret_hi`) and the bounds on discounted factors (`hk`,
`hρ`, `hr`) are assumed, as in `CompleteLoopOneChain`. Labour sits with the
most patient, everyone shares one curvature, and each household starts
with claims of at least `ℓ_j (1 - ulo)`.
-/

namespace CompleteLoopVoteCRRA

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopCRRADated CompleteLoopVoteEconomy CompleteLoopVoteHouseholds

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The voting economy with a curvature for each household and a capacity
floor `cl`. -/
structure CEcon (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    extends VoteEcon I κ J where
  σ : I → ℝ
  cl : ℝ

/-- A path: capital, compute capacity, levy split, voted investment share,
and capital income over total wealth. -/
abbrev Path5 := ℕ → Fin 5 → ℝ

section Defs

variable (E : CEcon I κ J) (x : Path5)

/-- Output. -/
noncomputable def YC (t : ℕ) : ℝ := outC E.P (x t 1) (x t 0)
/-- Compute rent. -/
noncomputable def rnC (t : ℕ) : ℝ := rentC E.P (x t 1) (x t 0)
/-- **The first call on the rent:** what keeps capacity at the floor. -/
noncomputable def baseC (t : ℕ) : ℝ := E.bc * max 0 (E.cl - (1 - E.dc) * x t 1)
/-- **The most useful investment**: at most the rent, and never beyond next
date's demand for compute at unit cost. -/
noncomputable def topC (t : ℕ) : ℝ :=
  min (rnC E x t) (E.bc * max 0 (computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1))
/-- Investment when the voted share is `θ`. -/
noncomputable def spend (t : ℕ) (θ : ℝ) : ℝ := baseC E x t + θ * (topC E x t - baseC E x t)
/-- Investment in capacity. -/
noncomputable def IC (t : ℕ) : ℝ := spend E x t (x t 3)
/-- Capital income after its part of the levy, with the rent paid out and
undepreciated capital. -/
noncomputable def capC (t : ℕ) : ℝ :=
  (E.P.α - x t 2 * E.lam t) * YC E x t + (rnC E x t - IC E x t) + (1 - E.P.δ) * x t 0
/-- Wages after their part of the levy. -/
noncomputable def wgC (t : ℕ) : ℝ :=
  (1 - E.P.α - E.P.γ - (1 - x t 2) * E.lam t) * YC E x t
/-- Resources left to households. -/
noncomputable def fC (t : ℕ) : ℝ := capC E x t + wgC E x t

/-- **The household side of the economy** (`CompleteLoopVoteHouseholds`),
at the returns and income shares that this path gives. -/
noncomputable def blk : HBlock I where
  σ := E.σ
  β := E.P.β
  x0 := E.P.x0
  ℓ := E.ℓ
  K0 := E.P.K0
  R := fun t => capC E x t / x t 0
  a := fun t => capC E x t / fC E x t

/-- The path of capital income over total wealth. -/
def uP : ℕ → ℝ := fun t => x t 4

/-- The wealth-weighted saved fraction. -/
noncomputable def BC (t : ℕ) : ℝ := Bt (blk E x) (x 0 4) t

/-- The saving rate out of resources. -/
noncomputable def sC (t : ℕ) : ℝ :=
  BC E x t * x (t + 1) 4 / (1 - BC E x t + BC E x t * x (t + 1) 4)

/-- Capital that households supply. -/
noncomputable def nextK : ℕ → ℝ
  | 0 => E.P.K0
  | t + 1 => sC E x t * fC E x t

/-- Capacity that investment builds. -/
noncomputable def nextC : ℕ → ℝ
  | 0 => capTot E.P
  | t + 1 => (1 - E.dc) * x t 1 + IC E x t / E.bc

end Defs

/-- The bounds of the box: capital in `[m, M]`, capacity up to `ch`, the
return in `[Rlo, Rhi]`, the bound `k` on the discounted factors, the least
factor `ρlo`, the highest saved fraction `r`, and the least capital share. -/
structure Bds where
  (m M ch Rlo Rhi k ρlo r alo : ℝ)

/-- The least value of capital income over total wealth. -/
def Bds.ulo (b : Bds) : ℝ := b.alo * (1 - b.r)
/-- The least saving rate. -/
noncomputable def Bds.slo (b : Bds) : ℝ := b.ρlo / (1 + b.ρlo) * b.ulo

/-- The standing conditions but one. -/
structure CBase (E : CEcon I κ J) (b : Bds) : Prop where
  reg : Regular E.P
  σ_pos : ∀ j, 0 < E.σ j
  σ_ne_one : ∀ j, E.σ j ≠ 1
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  dc_nonneg : 0 ≤ E.dc
  dc_lt_one : E.dc < 1
  bc_pos : 0 < E.bc
  tlo_nonneg : 0 ≤ E.tlo
  tlo_le : E.tlo ≤ E.thi
  thi_le_one : E.thi ≤ 1
  -- both sides can pay every split on the menu
  cap_ok : ∀ t, E.thi * E.lam t < E.P.α
  wage_ok : ∀ t, (1 - E.tlo) * E.lam t < 1 - E.P.α - E.P.γ
  alo_pos : 0 < b.alo
  alo_le_one : b.alo ≤ 1
  share_lo : ∀ t, b.alo * (1 - E.P.γ - E.lam t) ≤ E.P.α - E.thi * E.lam t
  -- the capital range
  m_pos : 0 < b.m
  m_le : b.m ≤ E.P.K0
  le_M : E.P.K0 ≤ b.M
  top : b.r * (outY E.P b.M + (1 - E.P.δ) * b.M) ≤ b.M
  bot : ∀ t, b.m ≤ b.slo * ((1 - E.P.γ - E.lam t) * outC E.P E.cl b.m + (1 - E.P.δ) * b.m)
  -- the capacity floor, and the rent that keeps it
  cl_pos : 0 < E.cl
  cl_le : E.cl ≤ capTot E.P
  le_ch : capTot E.P ≤ b.ch
  demand_ch : computeAt E.P b.M ≤ b.ch
  cl_demand : E.cl ≤ (1 - E.dc) * computeAt E.P b.m
  floor_rent : (uc E.P / (1 - E.dc) + E.bc * E.dc) * E.cl ≤ E.P.γ * (bse E.P b.m * E.cl ^ E.P.γ)
  -- the return range and the discounted factors on it
  Rlo_pos : 0 < b.Rlo
  ret_lo : ∀ t, b.Rlo ≤ (E.P.α - E.thi * E.lam t) * (outC E.P E.cl b.M / b.M) + (1 - E.P.δ)
  ret_hi : (E.P.α + E.P.γ) * (outY E.P b.m / b.m) + (1 - E.P.δ) ≤ b.Rhi
  k_lt_one : b.k < 1
  hk : ∀ j R, b.Rlo ≤ R → R ≤ b.Rhi → E.P.β j * R ^ (1 - E.σ j) ≤ b.k
  ρlo_pos : 0 < b.ρlo
  hρ : ∀ j R, b.Rlo ≤ R → R ≤ b.Rhi → b.ρlo ≤ (E.P.β j * R ^ (1 - E.σ j)) ^ (1 / E.σ j)
  r_lt_one : b.r < 1
  hr : ∀ j, b.k ^ (1 / E.σ j) ≤ b.r
  -- who works, and what they start with
  one_curvature : ∀ i j, E.σ i = E.σ j
  patient_labour : ∀ j, 0 < E.ℓ j → ∀ i, E.P.β i ≤ E.P.β j
  start_claims : ∀ j, E.ℓ j * (1 - b.ulo) ≤ E.P.x0 j

/-- **The standing conditions:** the last one asks for at least half of the
votes. -/
structure CHyp (E : CEcon I κ J) (b : Bds) : Prop extends CBase E b where
  quota : 1 / 2 ≤ E.rule.quota

/-- The box of paths. -/
def Box5 (E : CEcon I κ J) (b : Bds) : Set Path5 :=
  {x | ∀ t, x t 0 ∈ Set.Icc b.m b.M ∧ x t 1 ∈ Set.Icc E.cl b.ch ∧ x t 2 ∈ Set.Icc E.tlo E.thi ∧
    x t 3 ∈ Set.Icc (0 : ℝ) 1 ∧ x t 4 ∈ Set.Icc b.ulo 1}

/-! ## Output over the box -/

section Market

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

end Market

/-! ## Facts on the box -/

section Facts

variable [DecidableEq J] {E : CEcon I κ J} {b : Bds} (h : CHyp E b)
include h

omit [DecidableEq J] in
theorem αγ : E.P.α + E.P.γ < 1 := by
  have h1 := mul_nonneg (sub_nonneg.mpr (h.tlo_le.trans h.thi_le_one)) (h.lam_nonneg 0)
  linarith [h.wage_ok 0]

omit [DecidableEq J] in
theorem ulo_pos : 0 < b.ulo := mul_pos h.alo_pos (by linarith [h.r_lt_one])

variable {x : Path5} (hx : x ∈ Box5 E b)
include hx

omit [DecidableEq J] in
theorem K_pos (t : ℕ) : 0 < x t 0 := h.m_pos.trans_le (hx t).1.1
omit [DecidableEq J] in
theorem C_pos (t : ℕ) : 0 < x t 1 := h.cl_pos.trans_le (hx t).2.1.1
omit [DecidableEq J] in
theorem u_pos (t : ℕ) : 0 < x t 4 := (ulo_pos h).trans_le (hx t).2.2.2.2.1
omit [DecidableEq J] in
theorem Y_pos (t : ℕ) : 0 < YC E x t := outC_pos h.reg (C_pos h hx t) (K_pos h hx t)

omit [DecidableEq J] in
theorem split_pos (t : ℕ) : 0 < E.P.α - x t 2 * E.lam t ∧
    0 < 1 - E.P.α - E.P.γ - (1 - x t 2) * E.lam t := by
  have hτ := (hx t).2.2.1
  have hl := h.lam_nonneg t
  constructor
  · linarith [mul_le_mul_of_nonneg_right hτ.2 hl, h.cap_ok t]
  · have := mul_le_mul_of_nonneg_right hτ.1 hl
    nlinarith [h.wage_ok t]

theorem rn_bounds (t : ℕ) : 0 ≤ rnC E x t ∧ rnC E x t ≤ E.P.γ * YC E x t :=
  ⟨rentC_nonneg h.reg (αγ h) (C_pos h hx t) (K_pos h hx t),
    rentC_le h.reg (C_pos h hx t) (K_pos h hx t)⟩

omit [DecidableEq J] hx in
theorem base_nonneg (x : Path5) (t : ℕ) : 0 ≤ baseC E x t :=
  mul_nonneg h.bc_pos.le (le_max_left _ _)

/-- **The rent covers the floor.** -/
theorem base_le_rent (t : ℕ) : baseC E x t ≤ rnC E x t := by
  have hd : 0 < 1 - E.dc := by linarith [h.dc_lt_one]
  have hC := C_pos h hx t
  have hK := K_pos h hx t
  unfold baseC
  rcases le_total (E.cl - (1 - E.dc) * x t 1) 0 with hs | hs
  · rw [max_eq_left hs, mul_zero]; exact (rn_bounds h hx t).1
  · rw [max_eq_right hs]
    have hCle : x t 1 ≤ E.cl / (1 - E.dc) := by rw [le_div_iff₀ hd]; linarith
    have hdem : x t 1 ≤ computeAt E.P (x t 0) := by
      refine hCle.trans (le_trans ?_ (computeAt_mono h.reg h.m_pos (hx t).1.1))
      rw [div_le_iff₀ hd]; linarith [h.cl_demand]
    have e : rnC E x t = E.P.γ * (bse E.P (x t 0) * x t 1 ^ E.P.γ) - uc E.P * x t 1 := by
      unfold rnC rentC
      rw [outC_binding h.reg hC hK hdem, min_eq_right hdem]
    have h1 : bse E.P b.m * E.cl ^ E.P.γ ≤ bse E.P (x t 0) * x t 1 ^ E.P.γ :=
      mul_le_mul (bse_mono h.reg h.m_pos (hx t).1.1)
        (Real.rpow_le_rpow h.cl_pos.le (hx t).2.1.1 h.reg.γ_pos.le)
        (Real.rpow_nonneg h.cl_pos.le _) (bse_pos h.reg hK).le
    have h2 := mul_le_mul_of_nonneg_left h1 h.reg.γ_pos.le
    have hu : 0 < uc E.P := h.reg.unitCost_pos
    have h3 := mul_le_mul_of_nonneg_left hCle hu.le
    have h4 : uc E.P * (E.cl / (1 - E.dc)) = uc E.P / (1 - E.dc) * E.cl := by ring
    have h5 : E.bc * (E.cl - (1 - E.dc) * x t 1) ≤ E.bc * E.dc * E.cl := by
      have := mul_le_mul_of_nonneg_left (hx t).2.1.1 hd.le
      have := mul_le_mul_of_nonneg_left (show E.cl - (1 - E.dc) * x t 1 ≤ E.dc * E.cl by linarith)
        h.bc_pos.le
      linarith
    rw [e]
    linarith [h.floor_rent]

theorem base_le_top (t : ℕ) : baseC E x t ≤ topC E x t := by
  refine le_min (base_le_rent h hx t) (mul_le_mul_of_nonneg_left ?_ h.bc_pos.le)
  refine max_le_max le_rfl (sub_le_sub_right ?_ _)
  refine le_trans ?_ (computeAt_mono h.reg h.m_pos (hx (t + 1)).1.1)
  have h1 := (computeAt_pos h.reg h.m_pos).le
  nlinarith [h.cl_demand, mul_nonneg h.dc_nonneg h1]

theorem I_bounds (t : ℕ) : baseC E x t ≤ IC E x t ∧ IC E x t ≤ topC E x t ∧
    0 ≤ IC E x t ∧ IC E x t ≤ rnC E x t := by
  have hθ := (hx t).2.2.2.1
  have h1 := base_le_top h hx t
  have h2 := base_nonneg h x t
  have h3 : topC E x t ≤ rnC E x t := min_le_left _ _
  have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
  unfold IC spend
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem cap_pos (t : ℕ) : 0 < capC E x t := by
  have h1 := mul_pos (split_pos h hx t).1 (Y_pos h hx t)
  have h2 := (I_bounds h hx t).2.2.2
  have h3 := mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) (K_pos h hx t).le
  unfold capC; linarith

omit [DecidableEq J] in
theorem wg_pos (t : ℕ) : 0 < wgC E x t := mul_pos (split_pos h hx t).2 (Y_pos h hx t)

theorem f_pos (t : ℕ) : 0 < fC E x t := add_pos (cap_pos h hx t) (wg_pos h hx t)

omit [DecidableEq J] h hx in
theorem f_eq (t : ℕ) : fC E x t = (1 - E.P.γ - E.lam t) * YC E x t + (rnC E x t - IC E x t)
    + (1 - E.P.δ) * x t 0 := by unfold fC capC wgC; ring

/-- The return stays in its range. -/
theorem ret_mem (t : ℕ) : b.Rlo ≤ (blk E x).R t ∧ (blk E x).R t ≤ b.Rhi := by
  have hK := K_pos h hx t
  have hC := C_pos h hx t
  have hM := hK.trans_le (hx t).1.2
  have hI := I_bounds h hx t
  have hrn := rn_bounds h hx t
  have hs := split_pos h hx t
  have hα := h.reg.α_pos
  have hγ := h.reg.γ_pos
  have hl := h.lam_nonneg t
  have hτ := (hx t).2.2.1
  have e : (blk E x).R t = (E.P.α - x t 2 * E.lam t) * (YC E x t / x t 0)
      + (rnC E x t - IC E x t) / x t 0 + (1 - E.P.δ) := by
    show capC E x t / x t 0 = _
    unfold capC; field_simp
  have hYK : 0 < YC E x t / x t 0 := div_pos (Y_pos h hx t) hK
  rw [e]
  constructor
  · have h1 : outC E.P E.cl b.M / b.M ≤ YC E x t / x t 0 :=
      (outC_div_anti h.reg (αγ h) h.cl_pos hK (hx t).1.2).trans
        (div_le_div_of_nonneg_right (outC_mono h.reg h.cl_pos (hx t).2.1.1 hK le_rfl) hK.le)
    have h2 : 0 ≤ (rnC E x t - IC E x t) / x t 0 := div_nonneg (by linarith [hI.2.2.2]) hK.le
    have h3 : (E.P.α - E.thi * E.lam t) * (outC E.P E.cl b.M / b.M)
        ≤ (E.P.α - x t 2 * E.lam t) * (YC E x t / x t 0) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_right hτ.2 hl]) h1
        (div_pos (outC_pos h.reg h.cl_pos hM) hM).le hs.1.le
    linarith [h.ret_lo t]
  · have h1 : YC E x t / x t 0 ≤ outY E.P b.m / b.m :=
      (div_le_div_of_nonneg_right (min_le_left _ _) hK.le).trans
        (outY_div_anti h.reg (αγ h) h.m_pos (hx t).1.1)
    have h2 : (rnC E x t - IC E x t) / x t 0 ≤ E.P.γ * (YC E x t / x t 0) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith [hI.2.2.1]) hK.le
    have h3 : (E.P.α - x t 2 * E.lam t) * (YC E x t / x t 0) ≤ E.P.α * (YC E x t / x t 0) :=
      mul_le_mul_of_nonneg_right
        (by linarith [mul_nonneg (h.tlo_nonneg.trans hτ.1) hl]) hYK.le
    have h4 := mul_le_mul_of_nonneg_left h1 (add_pos hα hγ).le
    linarith [h.ret_hi]

/-- **The household side meets its hypotheses on the whole box.** -/
theorem blk_hyp : BHyp (blk E x) b.k where
  path := fun j =>
    ⟨h.σ_pos j, h.σ_ne_one j, h.reg.β_pos j,
      fun t => h.Rlo_pos.trans_le (ret_mem h hx t).1, h.k_lt_one,
      fun t => h.hk j _ (ret_mem h hx (t + 1)).1 (ret_mem h hx (t + 1)).2⟩
  a_pos := fun t => div_pos (cap_pos h hx t) (f_pos h hx t)
  a_lt := fun t => by
    show capC E x t / fC E x t < 1
    rw [div_lt_one (f_pos h hx t)]; unfold fC; linarith [wg_pos h hx t]
  x0_nonneg := fun j => (h.reg.x0_pos j).le
  ℓ_nonneg := h.ℓ_nonneg
  own_or_work := fun j => add_pos_of_pos_of_nonneg (h.reg.x0_pos j) (h.ℓ_nonneg j)
  x0_sum := h.reg.x0_sum
  ℓ_sum := h.ℓ_sum
  K0_pos := h.reg.K0_pos

theorem phi_le (j : I) (t : ℕ) : phi (blk E x) j t ≤ b.r :=
  (CompleteLoopOneChain.sOpt_le_r ((blk_hyp h hx).path j) t).trans (h.hr j)

theorem phi_ge (j : I) (t : ℕ) : b.ρlo / (1 + b.ρlo) ≤ phi (blk E x) j t := by
  have H : PathHyp (E.σ j) (E.P.β j) (blk E x).R b.k := (blk_hyp h hx).path j
  have hρ : b.ρlo ≤ rho (E.σ j) (E.P.β j) (blk E x).R t := by
    unfold rho; rw [kapT_eq]
    exact h.hρ j _ (ret_mem h hx (t + 1)).1 (ret_mem h hx (t + 1)).2
  have hz1 := (z_bounds H (t + 1)).1
  have hz := z_rec H t
  have hzp := z_pos H t
  have hp := h.ρlo_pos
  show _ ≤ rho (E.σ j) (E.P.β j) (blk E x).R t * z (E.σ j) (E.P.β j) (blk E x).R (t + 1)
    / z (E.σ j) (E.P.β j) (blk E x).R t
  have hy := mul_le_mul hρ hz1 zero_le_one (hp.le.trans hρ)
  rw [div_le_div_iff₀ (by linarith) hzp, hz]
  nlinarith

omit [DecidableEq J] in
theorem u0_in : x 0 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨(u_pos h hx 0).le, (hx 0).2.2.2.2.2⟩

theorem B_bounds (t : ℕ) : b.ρlo / (1 + b.ρlo) ≤ BC E x t ∧ 0 < BC E x t ∧ BC E x t ≤ b.r ∧
    BC E x t < 1 := by
  have H := blk_hyp h hx
  have hv := u0_in h hx
  have h2 := Bt_le H hv (phi_le h hx) t
  refine ⟨?_, Bt_pos H hv t, h2, h2.trans_lt h.r_lt_one⟩
  show _ ≤ Bt (blk E x) (x 0 4) t
  rw [Bt_eq H hv]
  calc b.ρlo / (1 + b.ρlo) = ∑ j, th (blk E x) (x 0 4) j t * (b.ρlo / (1 + b.ρlo)) := by
        rw [← sum_mul, th_sum H hv, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (phi_ge h hx j t) (th_nonneg H hv j t)

theorem den_bounds (t : ℕ) : 0 < 1 - BC E x t + BC E x t * x (t + 1) 4 ∧
    1 - BC E x t + BC E x t * x (t + 1) 4 ≤ 1 := by
  obtain ⟨-, h1, -, h2⟩ := B_bounds h hx t
  have h3 := mul_pos h1 (u_pos h hx (t + 1))
  have h4 := mul_le_mul_of_nonneg_left (hx (t + 1)).2.2.2.2.2 h1.le
  constructor <;> linarith

/-- The saving rate stays between `slo` and `r`. -/
theorem s_bounds (t : ℕ) : b.slo ≤ sC E x t ∧ sC E x t ≤ b.r := by
  obtain ⟨h0, h1, h2, h3⟩ := B_bounds h hx t
  obtain ⟨d0, d1⟩ := den_bounds h hx t
  have hu := u_pos h hx (t + 1)
  have hu1 := (hx (t + 1)).2.2.2.2
  unfold sC
  constructor
  · have hn : b.slo ≤ BC E x t * x (t + 1) 4 :=
      mul_le_mul h0 hu1.1 (ulo_pos h).le h1.le
    refine hn.trans ?_
    rw [le_div_iff₀ d0]
    exact mul_le_of_le_one_right (mul_pos h1 hu).le d1
  · refine le_trans ?_ h2
    rw [div_le_iff₀ d0]
    have := mul_le_mul_of_nonneg_left hu1.2 (sub_pos.mpr h3).le
    nlinarith

omit [DecidableEq J] hx in
theorem slo_pos : 0 < b.slo :=
  mul_pos (div_pos h.ρlo_pos (by linarith [h.ρlo_pos])) (ulo_pos h)

/-- **Capital stays in its range.** -/
theorem nextK_mem (t : ℕ) : nextK E x t ∈ Set.Icc b.m b.M := by
  cases t with
  | zero => exact ⟨h.m_le, h.le_M⟩
  | succ t =>
    show sC E x t * fC E x t ∈ _
    obtain ⟨s0, s1⟩ := s_bounds h hx t
    have hsp := slo_pos h
    have hf := f_pos h hx t
    have hK := K_pos h hx t
    have hI := I_bounds h hx t
    have hrn := rn_bounds h hx t
    have hY := Y_pos h hx t
    have hl := h.lam_nonneg t
    have hδ := sub_nonneg.mpr h.reg.δ_le_one
    have hX : 0 < 1 - E.P.γ - E.lam t := by
      have := split_pos h hx t; linarith
    constructor
    · have h1 := outC_mono h.reg h.cl_pos (hx t).2.1.1 h.m_pos (hx t).1.1
      have h2 := mul_le_mul_of_nonneg_left h1 hX.le
      have h3 := mul_le_mul_of_nonneg_left (hx t).1.1 hδ
      have h4 : (1 - E.P.γ - E.lam t) * outC E.P E.cl b.m + (1 - E.P.δ) * b.m ≤ fC E x t := by
        rw [f_eq]; unfold YC; linarith [hI.2.2.2]
      have h5 : 0 ≤ (1 - E.P.γ - E.lam t) * outC E.P E.cl b.m + (1 - E.P.δ) * b.m :=
        add_nonneg (mul_pos hX (outC_pos h.reg h.cl_pos h.m_pos)).le (mul_nonneg hδ h.m_pos.le)
      exact (h.bot t).trans (mul_le_mul s0 h4 h5 (hsp.le.trans s0))
    · have h1 : YC E x t ≤ outY E.P b.M := (min_le_left _ _).trans (outY_mono h.reg hK (hx t).1.2)
      have h3 := mul_le_mul_of_nonneg_left (hx t).1.2 hδ
      have h4 : fC E x t ≤ outY E.P b.M + (1 - E.P.δ) * b.M := by
        rw [f_eq]
        nlinarith [mul_nonneg hl hY.le, hI.2.2.1]
      exact (mul_le_mul s1 h4 hf.le ((hsp.le.trans s0).trans s1)).trans h.top

/-- **Capacity stays between its floor and its ceiling.** -/
theorem nextC_mem (t : ℕ) : nextC E x t ∈ Set.Icc E.cl b.ch := by
  cases t with
  | zero => exact ⟨h.cl_le, h.le_ch⟩
  | succ t =>
    show (1 - E.dc) * x t 1 + IC E x t / E.bc ∈ _
    have hI := I_bounds h hx t
    have hb := h.bc_pos
    have hC := C_pos h hx t
    constructor
    · have h1 : max 0 (E.cl - (1 - E.dc) * x t 1) ≤ IC E x t / E.bc := by
        rw [le_div_iff₀ hb, mul_comm]; exact hI.1
      linarith [le_max_right 0 (E.cl - (1 - E.dc) * x t 1)]
    · have h1 : IC E x t / E.bc ≤ max 0 (computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1) := by
        rw [div_le_iff₀ hb, mul_comm]; exact hI.2.1.trans (min_le_right _ _)
      have h2 := computeAt_mono h.reg (K_pos h hx (t + 1)) (hx (t + 1)).1.2
      have h3 := h.demand_ch
      have h4 : (1 - E.dc) * x t 1 ≤ b.ch := by
        nlinarith [(hx t).2.1.2, mul_nonneg h.dc_nonneg hC.le]
      rcases le_total (computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1) 0 with hs | hs
      · rw [max_eq_left hs] at h1; linarith
      · rw [max_eq_right hs] at h1; linarith

/-- The map for `u` stays in its range. -/
theorem nextU_mem (t : ℕ) : (blk E x).a t * (1 - BC E x t + BC E x t * x (t + 1) 4)
    ∈ Set.Icc b.ulo 1 := by
  have H := blk_hyp h hx
  obtain ⟨-, h1, h2, h3⟩ := B_bounds h hx t
  obtain ⟨d0, d1⟩ := den_bounds h hx t
  have hu := u_pos h hx (t + 1)
  have ha := H.a_pos t
  have ha1 := (H.a_lt t).le
  have halo : b.alo ≤ (blk E x).a t := by
    show b.alo ≤ capC E x t / fC E x t
    rw [le_div_iff₀ (f_pos h hx t), f_eq]
    have hI := (I_bounds h hx t).2.2.2
    have hY := (Y_pos h hx t).le
    have hτ := mul_le_mul_of_nonneg_right (hx t).2.2.1.2 (h.lam_nonneg t)
    have h5 := mul_le_mul_of_nonneg_right ((h.share_lo t).trans
      (by linarith : E.P.α - E.thi * E.lam t ≤ E.P.α - x t 2 * E.lam t)) hY
    have h6 := mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) (K_pos h hx t).le
    have h7 := mul_nonneg (sub_nonneg.mpr h.alo_le_one)
      (add_nonneg (sub_nonneg.mpr hI) h6)
    unfold capC
    nlinarith
  constructor
  · refine mul_le_mul halo ?_ (by linarith [h.r_lt_one]) ha.le
    linarith [mul_pos h1 hu]
  · nlinarith

/-- **Claim shares** at date `t`, the vote weights' input. -/
theorem claims_nonneg [Nonempty I] (j : I) (t : ℕ) :
    0 ≤ (th (blk E x) (x 0 4) j t - E.ℓ j * (1 - x t 4)) / x t 4 := by
  have H := blk_hyp h hx
  have hv := u0_in h hx
  refine div_nonneg (sub_nonneg.mpr ?_) (u_pos h hx t).le
  rcases (h.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact th_nonneg H hv j t
  · have hphi : ∀ t i, phi (blk E x) i t ≤ phi (blk E x) j t := fun t i => by
      have Hi := H.path i
      have hc : (blk E x).σ i = (blk E x).σ j := h.one_curvature i j
      unfold phi
      rw [hc] at Hi ⊢
      exact CompleteLoopOneChain.sOpt_mono Hi (H.path j) (h.patient_labour j hpos i) t
    have hmono : ∀ t, th (blk E x) (x 0 4) j 0 ≤ th (blk E x) (x 0 4) j t := by
      intro t
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        refine ih.trans ?_
        have hB := Bt_pos H hv t
        have hle : Bt (blk E x) (x 0 4) t ≤ phi (blk E x) j t := by
          rw [Bt_eq H hv]
          calc _ ≤ ∑ i, th (blk E x) (x 0 4) i t * phi (blk E x) j t :=
                sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hphi t i) (th_nonneg H hv i t)
            _ = _ := by rw [← sum_mul, th_sum H hv, one_mul]
        refine le_of_mul_le_mul_right ?_ hB
        rw [th_succ H hv j t]
        exact mul_le_mul_of_nonneg_left hle (th_nonneg H hv j t)
    refine le_trans ?_ (hmono t)
    rw [th_zero H]
    show E.ℓ j * (1 - x t 4) ≤ E.P.x0 j * x 0 4 + E.ℓ j * (1 - x 0 4)
    have hu0 := u_pos h hx 0
    have hu01 := (hx 0).2.2.2.2.2
    have h1 := mul_le_mul_of_nonneg_right (h.start_claims j) hu0.le
    have h2 := mul_le_mul_of_nonneg_left (hx t).2.2.2.2.1 hpos.le
    have h3 : b.ulo * x 0 4 ≤ b.ulo := mul_le_of_le_one_right (ulo_pos h).le hu01
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    nlinarith

end Facts

end CompleteLoopVoteCRRA

#print axioms CompleteLoopVoteCRRA.outC_mono
#print axioms CompleteLoopVoteCRRA.outC_div_anti
#print axioms CompleteLoopVoteCRRA.outY_div_anti
#print axioms CompleteLoopVoteCRRA.computeAt_mono
#print axioms CompleteLoopVoteCRRA.αγ
#print axioms CompleteLoopVoteCRRA.ulo_pos
#print axioms CompleteLoopVoteCRRA.K_pos
#print axioms CompleteLoopVoteCRRA.C_pos
#print axioms CompleteLoopVoteCRRA.u_pos
#print axioms CompleteLoopVoteCRRA.Y_pos
#print axioms CompleteLoopVoteCRRA.split_pos
#print axioms CompleteLoopVoteCRRA.rn_bounds
#print axioms CompleteLoopVoteCRRA.base_nonneg
#print axioms CompleteLoopVoteCRRA.base_le_rent
#print axioms CompleteLoopVoteCRRA.base_le_top
#print axioms CompleteLoopVoteCRRA.I_bounds
#print axioms CompleteLoopVoteCRRA.cap_pos
#print axioms CompleteLoopVoteCRRA.wg_pos
#print axioms CompleteLoopVoteCRRA.f_pos
#print axioms CompleteLoopVoteCRRA.f_eq
#print axioms CompleteLoopVoteCRRA.ret_mem
#print axioms CompleteLoopVoteCRRA.blk_hyp
#print axioms CompleteLoopVoteCRRA.phi_le
#print axioms CompleteLoopVoteCRRA.phi_ge
#print axioms CompleteLoopVoteCRRA.u0_in
#print axioms CompleteLoopVoteCRRA.B_bounds
#print axioms CompleteLoopVoteCRRA.den_bounds
#print axioms CompleteLoopVoteCRRA.s_bounds
#print axioms CompleteLoopVoteCRRA.slo_pos
#print axioms CompleteLoopVoteCRRA.nextK_mem
#print axioms CompleteLoopVoteCRRA.nextC_mem
#print axioms CompleteLoopVoteCRRA.nextU_mem
#print axioms CompleteLoopVoteCRRA.claims_nonneg
