/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCRRA

/-!
# The complete core with the price leg's own production (reversal 7, PROVED)

**Status: PROVED.**

Reversed choice: **output as the reduced form `A K`.** In the 1771 core,
in `CompleteLoopCore` and in `CompleteLoopCRRA`, dividends, wages and
the capital law use output `A K`, while the compute price leg uses the
production function `Y = A K^α L^(1-α-γ) C^γ` of Stage 1247
(`FirmOptimalComputeDemand`, `ComputeAugmentedProduction`). So one
economy carried two production functions.

**Why it blocked a complete core.** Capital income in the loop was not
the marginal product of the production function that sets the compute
price, so the loop's factor payments and its price leg did not describe
one firm. At the witness the reduced form pays capital 512 while the
marginal product pays 128 (`ak_income_not_marginal_product_NEGATIVE`).

## The core

Output is the price leg's production at firm-optimal compute:
`outY K = A K^α L^(1-α-γ) C*(K)^γ` with `C*` the Stage 1247 demand at
unit cost. Factor payments are the marginal products (`factor_payments`,
from `ComputeAugmentedProduction.rentC`, `wageC`): capital `α Y`,
labour `(1-α-γ) Y`, compute `γ Y`, which is exactly the compute bill at
unit cost. Owners' gross wealth is `x_i ((1-δ) K + α Y)`. Log owners save
`β_i` of it whatever the return, so capital moves by
`K' = x̄β ((1-δ) K + α Y(K))` (`prodK`), shares by the optimal step
(`CompleteLoopCore.compX`, reused). The return
`R_t = ((1-δ) K_t + α Y_t)/K_t` now changes over time.

## Results

- `capital_band`: under the primitive condition `Band m M` (each type's
  saving at `M` stays below `M`, at `m` above `m`), capital stays in
  `[m, M]` at every date. No concavity is used, only monotone output.
- `dated_value`: the dated constants `a_t = ∑ β^k c_{t+k}` of the log
  saver's value `a_t + log W/(1-β)` exist (the return is bounded on the
  band) and satisfy `a_t = c_t + β a_{t+1}`.
- `loop_closes_production` (**PROVED**): one path satisfies every link
  (income, wage, price, capital from saving, ownership by optimal
  saving, ballot, dated pinned kappa, levy, institutions); the price
  clears; new saving equals investment exactly; goods balance with the
  compute bill; workers' net consumption is nonnegative; every owner
  consumes `(1-β_i) W`, moves to `R_{t+1} β_i W`, and meets the dated
  Bellman equation and inequality; issuance at book value is the
  optimal share step; ownership concentrates on a uniquely most patient
  type.
- `prod_joint_fixed_point` (**PROVED**, Gate D on this core): the joint
  map has exactly one fixed point and it satisfies the conclusion.

**Witness.** `production_witness`: patience `1/8, 1/2`, `A = 16`,
`α = 1/2`, `γ = 1/4`, full depreciation, unit cost 4, capacity 16,
`K0 = 64`. Output is `16 K^(2/3)`, the band is `[1, 64]`, capital falls
to 40 at date 1, and the return changes from 2 at date 0.

**NEGATIVEs.**
- `production_fails_without_demand_bound` (drops `DemandAtBand`):
  capacity 15; the price fails at date 0.
- `production_fails_without_levy_bound` (drops the levy bound): budget
  unit at all of output; workers' net consumption is negative.
- `ak_income_not_marginal_product_NEGATIVE` (the old choice).

Kept: log owners on this core. With CRRA curvature and a changing
return the saving fraction changes date by date (an Euler path), which
is not built here; `CompleteLoopCRRA` covers CRRA at a constant return.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close this leak: `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every
use of the levy. `CompleteLoopTreeRange` pays the compute rent to the owners of capital.
-/

namespace CompleteLoopProduction

open Finset Filter Topology Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Production -/

/-- Unit cost of compute. -/
noncomputable def uc (P : CanonicalPrimitives I κ J) : ℝ :=
  JointComputeFactorChoice.unitCost P.q P.a

/-- Firm-optimal compute at capital `K` (Stage 1247). -/
noncomputable def computeAt (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar (uc P)

/-- **Output from the price leg's production function.** -/
noncomputable def outY (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar * computeAt P K ^ P.γ

/-- Owners' gross wealth pool: undepreciated capital plus capital income. -/
noncomputable def res (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  (1 - P.δ) * K + P.α * outY P K

theorem computeAt_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    0 < computeAt P K :=
  FirmOptimalComputeDemand.cstar_pos _ _ _ _ _ _ hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.unitCost_pos

theorem outY_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    0 < outY P K :=
  mul_pos (FirmOptimalComputeDemand.base_pos _ _ _ _ _ hP.A_pos hK hP.Lbar_pos)
    (Real.rpow_pos_of_pos (computeAt_pos hP hK) _)

theorem outY_mono {P : CanonicalPrimitives I κ J} (hP : Regular P) {K K' : ℝ} (hK : 0 < K)
    (hKK : K ≤ K') : outY P K ≤ outY P K' := by
  have hK' : 0 < K' := lt_of_lt_of_le hK hKK
  have hb : FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
      ≤ FirmOptimalComputeDemand.base P.A P.α P.γ K' P.Lbar := by
    unfold FirmOptimalComputeDemand.base
    have := Real.rpow_le_rpow hK.le hKK hP.α_pos.le
    have hL := Real.rpow_nonneg hP.Lbar_pos.le (1 - P.α - P.γ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hP.A_pos.le) hL
  have hc : computeAt P K ^ P.γ ≤ computeAt P K' ^ P.γ :=
    Real.rpow_le_rpow (computeAt_pos hP hK).le
      (cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one hP.Lbar_pos.le
        hP.unitCost_pos hK.le hKK) hP.γ_pos.le
  exact mul_le_mul hb hc (Real.rpow_pos_of_pos (computeAt_pos hP hK) _).le
    (FirmOptimalComputeDemand.base_pos _ _ _ _ _ hP.A_pos hK' hP.Lbar_pos).le

theorem res_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    0 < res P K := by
  unfold res
  have := mul_pos hP.α_pos (outY_pos hP hK)
  have : 0 ≤ (1 - P.δ) * K := mul_nonneg (by linarith [hP.δ_le_one]) hK.le
  linarith

theorem res_mono {P : CanonicalPrimitives I κ J} (hP : Regular P) {K K' : ℝ} (hK : 0 < K)
    (hKK : K ≤ K') : res P K ≤ res P K' := by
  unfold res
  have h1 := mul_le_mul_of_nonneg_left hKK (by linarith [hP.δ_le_one] : (0 : ℝ) ≤ 1 - P.δ)
  have h2 := mul_le_mul_of_nonneg_left (outY_mono hP hK hKK) hP.α_pos.le
  linarith

/-- **Factor payments are the marginal products.** Capital is paid
`rentC K = α Y`, labour `wageC L = (1-α-γ) Y`, and the compute bill at
unit cost is `γ Y`. -/
theorem factor_payments {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    ComputeAugmentedProduction.rentC P.A P.α P.γ K P.Lbar (computeAt P K) * K
        = P.α * outY P K ∧
    ComputeAugmentedProduction.wageC P.A P.α P.γ K P.Lbar (computeAt P K) * P.Lbar
        = (1 - P.α - P.γ) * outY P K ∧
    uc P * computeAt P K = P.γ * outY P K := by
  have hL := hP.Lbar_pos
  have hC := computeAt_pos hP hK
  refine ⟨?_, ?_, ?_⟩
  · unfold ComputeAugmentedProduction.rentC outY FirmOptimalComputeDemand.base
    have e : K ^ (P.α - 1) * K = K ^ P.α := by
      rw [Real.rpow_sub_one hK.ne', div_mul_cancel₀ _ hK.ne']
    calc P.α * P.A * K ^ (P.α - 1) * P.Lbar ^ (1 - P.α - P.γ) * computeAt P K ^ P.γ * K
        = P.α * P.A * (K ^ (P.α - 1) * K) * P.Lbar ^ (1 - P.α - P.γ) * computeAt P K ^ P.γ := by
          ring
      _ = _ := by rw [e]; ring
  · unfold ComputeAugmentedProduction.wageC outY FirmOptimalComputeDemand.base
    have e : P.Lbar ^ (-P.α - P.γ) * P.Lbar = P.Lbar ^ (1 - P.α - P.γ) := by
      rw [show (1 - P.α - P.γ) = (-P.α - P.γ) + 1 by ring, Real.rpow_add_one hL.ne']
    calc (1 - P.α - P.γ) * P.A * K ^ P.α * P.Lbar ^ (-P.α - P.γ) * computeAt P K ^ P.γ * P.Lbar
        = (1 - P.α - P.γ) * P.A * K ^ P.α * (P.Lbar ^ (-P.α - P.γ) * P.Lbar)
          * computeAt P K ^ P.γ := by ring
      _ = _ := by rw [e]; ring
  · have hb := FirmOptimalComputeDemand.base_pos P.A P.α P.γ K P.Lbar hP.A_pos hK hL
    have h1γ : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
    have hu := hP.unitCost_pos
    have hx : 0 < P.γ * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar / uc P :=
      div_pos (mul_pos hP.γ_pos hb) hu
    have hpow : computeAt P K ^ (1 - P.γ)
        = P.γ * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar / uc P := by
      unfold computeAt FirmOptimalComputeDemand.Cstar
      rw [← Real.rpow_mul hx.le, one_div_mul_cancel h1γ.ne', Real.rpow_one]
    have hsplit : computeAt P K = computeAt P K ^ (1 - P.γ) * computeAt P K ^ P.γ := by
      rw [← Real.rpow_add hC]; simp
    rw [hsplit, hpow]
    unfold outY
    have hu' : uc P ≠ 0 := hu.ne'
    field_simp

/-! ## The path -/

variable [Nonempty I]

/-- Capital on the production core: `K' = x̄β ((1-δ) K + α Y(K))`. -/
noncomputable def prodK (P : CanonicalPrimitives I κ J) : ℕ → ℝ
  | 0 => P.K0
  | t + 1 => aggPatience P (compX P t) * res P (prodK P t)

/-- **The capital band.** A condition on primitives only. -/
structure Band (P : CanonicalPrimitives I κ J) (m M : ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ P.K0
  le_M : P.K0 ≤ M
  top : ∀ i, P.β i * res P M ≤ M
  bot : ∀ i, m ≤ P.β i * res P m

/-- Compute demand at the top of the band fits capacity. -/
def DemandAtBand (P : CanonicalPrimitives I κ J) (M : ℝ) : Prop :=
  FirmOptimalComputeDemand.Cstar P.A P.α P.γ M P.Lbar (uc P) ≤ ∑ j, P.cap j

omit [Fintype κ] [Fintype J] [Nonempty I] in
theorem agg_res_eq (P : CanonicalPrimitives I κ J) (x : I → ℝ) (R : ℝ) :
    aggPatience P x * R = ∑ i, x i * (P.β i * R) := by
  unfold aggPatience
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Capital stays in the band.** -/
theorem capital_band (P : CanonicalPrimitives I κ J) (hP : Regular P) {m M : ℝ}
    (hB : Band P m M) (t : ℕ) : m ≤ prodK P t ∧ prodK P t ≤ M := by
  obtain ⟨hxpos, hxsum, -⟩ := compX_spec P hP
  induction t with
  | zero => exact ⟨hB.m_le, hB.le_M⟩
  | succ t ih =>
    have hK : 0 < prodK P t := lt_of_lt_of_le hB.m_pos ih.1
    show m ≤ aggPatience P (compX P t) * res P (prodK P t) ∧
      aggPatience P (compX P t) * res P (prodK P t) ≤ M
    rw [agg_res_eq]
    constructor
    · calc m = ∑ i, compX P t i * m := by rw [← Finset.sum_mul, hxsum t, one_mul]
        _ ≤ ∑ i, compX P t i * (P.β i * res P (prodK P t)) := by
          refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hxpos t i).le)
          exact le_trans (hB.bot i) (mul_le_mul_of_nonneg_left
            (res_mono hP hB.m_pos ih.1) (hP.β_pos i).le)
    · calc ∑ i, compX P t i * (P.β i * res P (prodK P t))
          ≤ ∑ i, compX P t i * M := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hxpos t i).le)
            exact le_trans (mul_le_mul_of_nonneg_left (res_mono hP hK ih.2) (hP.β_pos i).le)
              (hB.top i)
        _ = M := by rw [← Finset.sum_mul, hxsum t, one_mul]

theorem prodK_pos (P : CanonicalPrimitives I κ J) (hP : Regular P) {m M : ℝ} (hB : Band P m M)
    (t : ℕ) : 0 < prodK P t :=
  lt_of_lt_of_le hB.m_pos (capital_band P hP hB t).1

/-! ## The dated return and the log saver's dated value -/

/-- The gross return on claims at date `t`. -/
noncomputable def Rt (P : CanonicalPrimitives I κ J) (t : ℕ) : ℝ := res P (prodK P t) / prodK P t

/-- The dated constant of owner `i`'s Bellman recursion. -/
noncomputable def cst (P : CanonicalPrimitives I κ J) (i : I) (t : ℕ) : ℝ :=
  Real.log (1 - P.β i) + P.β i / (1 - P.β i) * (Real.log (P.β i) + Real.log (Rt P (t + 1)))

/-- Owner `i`'s dated value constant `a_t = ∑ β^k c_{t+k}`. -/
noncomputable def aVal (P : CanonicalPrimitives I κ J) (i : I) (t : ℕ) : ℝ :=
  ∑' k, P.β i ^ k * cst P i (t + k)

/-- The return stays between two positive bounds on the band. -/
theorem Rt_bounds (P : CanonicalPrimitives I κ J) (hP : Regular P) {m M : ℝ} (hB : Band P m M)
    (t : ℕ) : P.α * outY P m / M ≤ Rt P t ∧ Rt P t ≤ res P M / m := by
  obtain ⟨hlo, hhi⟩ := capital_band P hP hB t
  have hK : 0 < prodK P t := lt_of_lt_of_le hB.m_pos hlo
  have hM : 0 < M := lt_of_lt_of_le hK hhi
  unfold Rt
  constructor
  · have h1 : P.α * outY P m ≤ res P (prodK P t) := by
      unfold res
      have := mul_le_mul_of_nonneg_left (outY_mono hP hB.m_pos hlo) hP.α_pos.le
      have : 0 ≤ (1 - P.δ) * prodK P t := mul_nonneg (by linarith [hP.δ_le_one]) hK.le
      linarith
    have h0 : 0 ≤ P.α * outY P m := (mul_pos hP.α_pos (outY_pos hP hB.m_pos)).le
    calc P.α * outY P m / M ≤ P.α * outY P m / prodK P t :=
          div_le_div_of_nonneg_left h0 hK hhi
      _ ≤ res P (prodK P t) / prodK P t := div_le_div_of_nonneg_right h1 hK.le
  · calc res P (prodK P t) / prodK P t ≤ res P M / prodK P t :=
          div_le_div_of_nonneg_right (res_mono hP hK hhi) hK.le
      _ ≤ res P M / m := div_le_div_of_nonneg_left (res_pos hP hM).le hB.m_pos hlo

/-- **The dated value constants exist and satisfy the recursion.** -/
theorem dated_value (P : CanonicalPrimitives I κ J) (hP : Regular P) (hβ1 : ∀ i, P.β i < 1)
    {m M : ℝ} (hB : Band P m M) (i : I) (t : ℕ) :
    Summable (fun k => P.β i ^ k * cst P i (t + k)) ∧
      aVal P i t = cst P i t + P.β i * aVal P i (t + 1) := by
  have hβ0 := (hP.β_pos i).le
  have hβ := hP.β_pos i
  set lo := P.α * outY P m / M
  set hi := res P M / m
  have hM : 0 < M := lt_of_lt_of_le hB.m_pos (le_trans hB.m_le hB.le_M)
  have hlo : 0 < lo := div_pos (mul_pos hP.α_pos (outY_pos hP hB.m_pos)) hM
  set B := |Real.log lo| + |Real.log hi|
  have hlogR : ∀ s, |Real.log (Rt P s)| ≤ B := by
    intro s
    obtain ⟨h1, h2⟩ := Rt_bounds P hP hB s
    have hR : 0 < Rt P s := lt_of_lt_of_le hlo h1
    have l1 := Real.log_le_log hlo h1
    have l2 := Real.log_le_log hR h2
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.log lo); have := abs_nonneg (Real.log hi); linarith
    · have := le_abs_self (Real.log hi); have := abs_nonneg (Real.log lo); linarith
  set C := |Real.log (1 - P.β i)| + P.β i / (1 - P.β i) * (|Real.log (P.β i)| + B)
  have hk : 0 ≤ P.β i / (1 - P.β i) := div_nonneg hβ0 (by linarith [hβ1 i])
  have hc : ∀ s, |cst P i s| ≤ C := by
    intro s
    unfold cst
    calc |Real.log (1 - P.β i) + P.β i / (1 - P.β i) * (Real.log (P.β i) + Real.log (Rt P (s + 1)))|
        ≤ |Real.log (1 - P.β i)| + |P.β i / (1 - P.β i) * (Real.log (P.β i)
            + Real.log (Rt P (s + 1)))| := abs_add_le _ _
      _ ≤ C := by
          rw [abs_mul, abs_of_nonneg hk]
          have h1 := abs_add_le (Real.log (P.β i)) (Real.log (Rt P (s + 1)))
          have h2 := hlogR (s + 1)
          have h3 : |Real.log (P.β i) + Real.log (Rt P (s + 1))| ≤ |Real.log (P.β i)| + B := by
            linarith
          have := mul_le_mul_of_nonneg_left h3 hk
          linarith
  have hsum : ∀ s, Summable (fun k => P.β i ^ k * cst P i (s + k)) := by
    intro s
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 (hβ1 i)).mul_right C)
      (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
    exact mul_le_mul_of_nonneg_left (hc (s + k)) (pow_nonneg hβ0 k)
  refine ⟨hsum t, ?_⟩
  unfold aVal
  rw [(hsum t).tsum_eq_zero_add, ← (hsum (t + 1)).tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  refine tsum_congr (fun k => ?_)
  rw [pow_succ, show t + (k + 1) = t + 1 + k by ring]
  ring

/-- **The dated Bellman step of a log saver.** Against the next date's
log value `a' + log W'/(1-β)` at return `R`, consuming `(1-β) W` attains
`a + log W/(1-β)` and no other consumption does better. -/
theorem dated_bellman {β R a a' W : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R) (hW : 0 < W)
    (ha : a = Real.log (1 - β) + β / (1 - β) * (Real.log β + Real.log R) + β * a') :
    Real.log ((1 - β) * W) + β * (a' + Real.log (R * (β * W)) / (1 - β))
        = a + Real.log W / (1 - β) ∧
    ∀ c, 0 < c → c < W →
      Real.log c + β * (a' + Real.log (R * (W - c)) / (1 - β)) ≤ a + Real.log W / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have hsplit := BellmanContraction.log_split β
  constructor
  · rw [ha, Real.log_mul h1β.ne' hW.ne', Real.log_mul hR.ne' (mul_pos hβ hW).ne',
      Real.log_mul hβ.ne' hW.ne']
    field_simp
    ring
  · intro c hc hcW
    have hs := hsplit c W hβ hβ1 hc hcW
    rw [ha, Real.log_mul hR.ne' (by linarith : (0 : ℝ) < W - c).ne']
    rw [Real.log_mul h1β.ne' hW.ne', Real.log_mul hβ.ne' hW.ne'] at hs
    have e : β * (a' + (Real.log R + Real.log (W - c)) / (1 - β))
        = β * a' + β / (1 - β) * Real.log R + β / (1 - β) * Real.log (W - c) := by
      field_simp
      ring
    have e2 : Real.log (1 - β) + β / (1 - β) * (Real.log β + Real.log R) + β * a'
          + Real.log W / (1 - β)
        = (Real.log (1 - β) + Real.log W + β / (1 - β) * (Real.log β + Real.log W))
          + β * a' + β / (1 - β) * Real.log R := by
      field_simp
      ring
    rw [e, e2]
    linarith

/-! ## The state and the path -/

/-- The dated pinned saving rate out of dividends. -/
noncomputable def kapT (P : CanonicalPrimitives I κ J) (K : ℝ) (i : I) : ℝ :=
  (P.β i * res P K - (1 - P.δ) * K) / (P.α * outY P K)

/-- **The production state.** -/
noncomputable def prodState (P : CanonicalPrimitives I κ J) (u K : ℝ) (x : I → ℝ)
    (s : InstitutionalState) : JointState I κ J where
  K := K
  Kc := ∑ j, P.cap j
  x := x
  s := (aggPatience P x * res P K - (1 - P.δ) * K) / outY P K
  kappa := kapT P K
  m := fun i => x i * (P.α * outY P K)
  p := fun _ => uc P
  w := (1 - P.α - P.γ) * outY P K / P.Lbar
  ph := P.α * outY P K
  retained := u * outY P K * ((maintenanceAction s).funding : ℝ)
  floor := P.floorRate
  ballot := x
  esc := fun _ => 0
  sector := P.cap

/-- **The production loop path.** -/
noncomputable def prodPath (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : LoopState I κ J :=
  ⟨prodState P u (prodK P t) (compX P t) (instPath x0 d t), instPath x0 d t⟩

/-- Owner `i`'s gross wealth at a state. -/
noncomputable def ownW (P : CanonicalPrimitives I κ J) (z : JointState I κ J) (i : I) : ℝ :=
  z.x i * res P z.K

/-- Workers' consumption: the wage bill less the levy. -/
def workerNetY (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  z.w * P.Lbar - z.retained

/-- The links of the production loop. -/
structure ProdLinks (P : CanonicalPrimitives I κ J) (u : ℝ) (dt : Disturbance)
    (v v' : LoopState I κ J) : Prop where
  income : ∀ i, v.econ.m i = v.econ.x i * (P.α * outY P v.econ.K)
  wage : v.econ.w = (1 - P.α - P.γ) * outY P v.econ.K / P.Lbar
  price : ∀ k, v.econ.p k = uc P
  capital : v'.econ.K = (1 - P.δ) * v.econ.K + settledSaving v.econ
  ownership : v'.econ.x = ConstrainedShares.saveStep P.β v.econ.x
  governance : v.econ.ballot = v.econ.x
  kappa : v.econ.kappa = kapT P v.econ.K
  levy : v.econ.retained = u * outY P v.econ.K * ((maintenanceAction v.inst).funding : ℝ)
  institutions : v'.inst = successorState v.inst (maintenanceAction v.inst) dt

/-- **Everything the production loop delivers on one path.** -/
def ProdProperties (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (m M : ℝ) (path : ℕ → LoopState I κ J) : Prop :=
  (path 0).econ.K = P.K0 ∧ (path 0).econ.x = P.x0 ∧ (path 0).inst = x0 ∧
  (∀ t, ProdLinks P u (d t) (path t) (path (t + 1))) ∧
  (∀ t, InstitutionalViability (path t).inst ∧
    (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  (∀ t, DatedPriceClears P (path t).econ) ∧
  (∀ t, m ≤ (path t).econ.K ∧ (path t).econ.K ≤ M) ∧
  (∀ t, settledSaving (path t).econ = (path (t + 1)).econ.K - (1 - P.δ) * (path t).econ.K) ∧
  (∀ t, (∑ i, ownerCons (path t).econ i) + workerNetY P (path t).econ
      + ((path (t + 1)).econ.K - (1 - P.δ) * (path t).econ.K) + (path t).econ.retained
      + uc P * computeAt P (path t).econ.K = outY P (path t).econ.K) ∧
  (∀ t, 0 ≤ workerNetY P (path t).econ) ∧
  (∀ t i, ownerCons (path t).econ i = (1 - P.β i) * ownW P (path t).econ i) ∧
  (∀ t i, ownW P (path (t + 1)).econ i = Rt P (t + 1) * (P.β i * ownW P (path t).econ i)) ∧
  (∀ t i, Real.log ((1 - P.β i) * ownW P (path t).econ i)
      + P.β i * (aVal P i (t + 1)
        + Real.log (Rt P (t + 1) * (P.β i * ownW P (path t).econ i)) / (1 - P.β i))
    = aVal P i t + Real.log (ownW P (path t).econ i) / (1 - P.β i)) ∧
  (∀ t i c, 0 < c → c < ownW P (path t).econ i →
    Real.log c + P.β i * (aVal P i (t + 1)
        + Real.log (Rt P (t + 1) * (ownW P (path t).econ i - c)) / (1 - P.β i))
      ≤ aVal P i t + Real.log (ownW P (path t).econ i) / (1 - P.β i)) ∧
  (∀ t, (path (t + 1)).econ.x = CanonicalJointTuple.postIssuanceShares
    ((1 - P.δ) * (path t).econ.K) 1
    (fun i => (path t).econ.kappa i * (path t).econ.m i) (path t).econ.x) ∧
  (∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
    Tendsto (fun t => (path t).econ.x i) atTop (𝓝 1) ∧
    ∀ j, j ≠ i → Tendsto (fun t => (path t).econ.x j) atTop (𝓝 0))

omit [Nonempty I] in
/-- Saving at the dated pinned rate, owner by owner. -/
theorem kap_mul (P : CanonicalPrimitives I κ J) (hP : Regular P) {K : ℝ} (hK : 0 < K) (x : I → ℝ)
    (i : I) : kapT P K i * (x i * (P.α * outY P K)) = x i * (P.β i * res P K - (1 - P.δ) * K) := by
  have hY : 0 < P.α * outY P K := mul_pos hP.α_pos (outY_pos hP hK)
  unfold kapT
  rw [div_mul_eq_mul_div, div_eq_iff hY.ne']
  ring

omit [Nonempty I] in
theorem settled_eq (P : CanonicalPrimitives I κ J) (hP : Regular P) {K : ℝ} (hK : 0 < K)
    {x : I → ℝ} (hxsum : (∑ i, x i) = 1) :
    (∑ i, kapT P K i * (x i * (P.α * outY P K)))
      = aggPatience P x * res P K - (1 - P.δ) * K := by
  rw [Finset.sum_congr rfl (fun i _ => kap_mul P hP hK x i), agg_res_eq]
  have e : ∀ i, x i * (P.β i * res P K - (1 - P.δ) * K)
      = x i * (P.β i * res P K) - (1 - P.δ) * K * x i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum]
  ring

/-- **The production loop closes (PROVED).** -/
theorem loop_closes_production (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) {m M : ℝ} (hB : Band P m M) (hD : DemandAtBand P M) (u : ℝ)
    (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    ProdProperties P u x0 d m M (prodPath P u x0 d) := by
  obtain ⟨hxpos, hxsum, hxstep⟩ := compX_spec P hP
  have hKpos := prodK_pos P hP hB
  have hband := capital_band P hP hB
  have hset : ∀ t, settledSaving (prodPath P u x0 d t).econ
      = prodK P (t + 1) - (1 - P.δ) * prodK P t := fun t =>
    settled_eq P hP (hKpos t) (hxsum t)
  have hW : ∀ t i, ownW P (prodPath P u x0 d t).econ i = compX P t i * res P (prodK P t) :=
    fun t i => rfl
  have hWpos : ∀ t i, 0 < ownW P (prodPath P u x0 d t).econ i := fun t i =>
    mul_pos (hxpos t i) (res_pos hP (hKpos t))
  have hRpos : ∀ t, 0 < Rt P t := fun t => div_pos (res_pos hP (hKpos t)) (hKpos t)
  have hnext : ∀ t i, ownW P (prodPath P u x0 d (t + 1)).econ i
      = Rt P (t + 1) * (P.β i * ownW P (prodPath P u x0 d t).econ i) := by
    intro t i
    rw [hW, hW]
    show compX P (t + 1) i * res P (prodK P (t + 1))
      = res P (prodK P (t + 1)) / prodK P (t + 1) * (P.β i * (compX P t i * res P (prodK P t)))
    have hK1 := hKpos (t + 1)
    have hagg : 0 < aggPatience P (compX P t) := aggPatience_pos P hP.β_pos (hxpos t)
    have hK1e : prodK P (t + 1) = aggPatience P (compX P t) * res P (prodK P t) := rfl
    rw [hxstep t]
    unfold ConstrainedShares.saveStep
    have hden : (∑ j, P.β j * compX P t j) = aggPatience P (compX P t) := by
      unfold aggPatience; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hden]
    field_simp
    rw [hK1e]
    ring
  have hcons : ∀ t i, ownerCons (prodPath P u x0 d t).econ i
      = (1 - P.β i) * ownW P (prodPath P u x0 d t).econ i := by
    intro t i
    show (1 - kapT P (prodK P t) i) * (compX P t i * (P.α * outY P (prodK P t)))
      = (1 - P.β i) * (compX P t i * res P (prodK P t))
    have := kap_mul P hP (hKpos t) (compX P t) i
    unfold res at this ⊢
    linear_combination (-1 : ℝ) * this
  refine ⟨rfl, rfl, rfl, fun t => ?_, fun t => ?_, fun t => ?_, hband, hset, fun t => ?_,
    fun t => ?_, hcons, hnext, fun t i => ?_, fun t i c hc hcW => ?_, fun t => ?_,
    fun i hmax => ?_⟩
  · refine ⟨fun i => rfl, rfl, fun k => rfl, ?_, hxstep t, rfl, rfl, rfl, rfl⟩
    rw [hset t]; show prodK P (t + 1) = (1 - P.δ) * prodK P t + _; ring
  · exact ⟨instPath_viable x0 hx0 d t, viable_subset_kernel (instPath_viable x0 hx0 d t)⟩
  · have hfit : FirmOptimalComputeDemand.Cstar P.A P.α P.γ (prodK P t) P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j :=
      le_trans (cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one hP.Lbar_pos.le
        hP.unitCost_pos (hKpos t).le (hband t).2) hD
    obtain ⟨w, r, C, cons, invG, Mh, alloc, h⟩ := (unitCost_clears_iff P hP (hKpos t)).mpr hfit
    exact ⟨w, r, _, C, cons, invG, Mh, alloc, h, fun k => rfl⟩
  · -- goods balance
    have hc := (factor_payments hP (hKpos t)).2.2
    have hs := hset t
    unfold settledSaving at hs
    unfold workerNetY
    show (∑ i, ownerCons (prodPath P u x0 d t).econ i)
      + ((1 - P.α - P.γ) * outY P (prodK P t) / P.Lbar * P.Lbar
        - u * outY P (prodK P t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ))
      + (prodK P (t + 1) - (1 - P.δ) * prodK P t)
      + u * outY P (prodK P t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)
      + uc P * computeAt P (prodK P t) = outY P (prodK P t)
    rw [div_mul_cancel₀ _ hP.Lbar_pos.ne', hc, ← hs]
    unfold ownerCons
    have e : (∑ i, (1 - (prodPath P u x0 d t).econ.kappa i) * (prodPath P u x0 d t).econ.m i)
        + (∑ i, (prodPath P u x0 d t).econ.kappa i * (prodPath P u x0 d t).econ.m i)
        = P.α * outY P (prodK P t) := by
      rw [← Finset.sum_add_distrib]
      show (∑ i, ((1 - kapT P (prodK P t) i) * (compX P t i * (P.α * outY P (prodK P t)))
        + kapT P (prodK P t) i * (compX P t i * (P.α * outY P (prodK P t))))) = _
      rw [Finset.sum_congr rfl (fun i _ => by ring :
        ∀ i ∈ Finset.univ, (1 - kapT P (prodK P t) i) * (compX P t i * (P.α * outY P (prodK P t)))
          + kapT P (prodK P t) i * (compX P t i * (P.α * outY P (prodK P t)))
          = P.α * outY P (prodK P t) * compX P t i)]
      rw [← Finset.mul_sum, hxsum t, mul_one]
    linarith
  · unfold workerNetY
    show 0 ≤ (1 - P.α - P.γ) * outY P (prodK P t) / P.Lbar * P.Lbar
      - u * outY P (prodK P t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)
    rw [div_mul_cancel₀ _ hP.Lbar_pos.ne']
    have hY := outY_pos hP (hKpos t)
    have := hLevy t
    nlinarith
  · exact (dated_bellman (hP.β_pos i) (hβ1 i) (hRpos (t + 1)) (hWpos t i)
      ((dated_value P hP hβ1 hB i t).2.trans (by unfold cst; ring))).1
  · exact (dated_bellman (hP.β_pos i) (hβ1 i) (hRpos (t + 1)) (hWpos t i)
      ((dated_value P hP hβ1 hB i t).2.trans (by unfold cst; ring))).2 c hc hcW
  · -- issuance at book value
    show compX P (t + 1) = CanonicalJointTuple.postIssuanceShares ((1 - P.δ) * prodK P t) 1
      (fun i => kapT P (prodK P t) i * (compX P t i * (P.α * outY P (prodK P t)))) (compX P t)
    rw [hxstep t]
    have hagg : 0 < ∑ j, P.β j * compX P t j :=
      Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hxpos t j)) Finset.univ_nonempty
    have hR := res_pos hP (hKpos t)
    have hsum := settled_eq P hP (hKpos t) (hxsum t)
    have hden : aggPatience P (compX P t) = ∑ j, P.β j * compX P t j := by
      unfold aggPatience; exact Finset.sum_congr rfl (fun j _ => by ring)
    funext i
    unfold CanonicalJointTuple.postIssuanceShares ConstrainedShares.saveStep
    dsimp only
    rw [hsum, kap_mul P hP (hKpos t), hden]
    rw [show (1 - P.δ) * prodK P t * compX P t i
        + 1 * (compX P t i * (P.β i * res P (prodK P t) - (1 - P.δ) * prodK P t))
        + (1 - 1) * ((∑ j, P.β j * compX P t j) * res P (prodK P t) - (1 - P.δ) * prodK P t)
          / (Fintype.card I : ℝ)
        = P.β i * compX P t i * res P (prodK P t) by ring]
    rw [show (1 - P.δ) * prodK P t + ((∑ j, P.β j * compX P t j) * res P (prodK P t)
        - (1 - P.δ) * prodK P t) = (∑ j, P.β j * compX P t j) * res P (prodK P t) by ring]
    field_simp
  · have hsimp : VotedOwnership.Simplex P.x0 := ⟨fun i => (hP.x0_pos i).le, hP.x0_sum⟩
    obtain ⟨-, hvan, hone⟩ := UnequalPatienceComputeGE.patient_concentration
      (γ := 0) (β := P.β) (x0 := P.x0) (i := i) le_rfl hP.β_pos hsimp (hP.x0_pos i) hmax
    exact ⟨hone, hvan⟩

/-! ## The joint fixed point -/

/-- One date of the production joint map. -/
noncomputable def nextProd (P : CanonicalPrimitives I κ J) (u : ℝ) (dt : Disturbance)
    (v : LoopState I κ J) : LoopState I κ J :=
  ⟨prodState P u (aggPatience P v.econ.x * res P v.econ.K)
      (ConstrainedShares.saveStep P.β v.econ.x)
      (successorState v.inst (maintenanceAction v.inst) dt),
    successorState v.inst (maintenanceAction v.inst) dt⟩

/-- **The production joint map.** -/
noncomputable def prodMap (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (path : ℕ → LoopState I κ J) : ℕ → LoopState I κ J
  | 0 => ⟨prodState P u P.K0 P.x0 x0, x0⟩
  | t + 1 => nextProd P u (d t) (path t)

theorem prodPath_fixed (P : CanonicalPrimitives I κ J) (hP : Regular P) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    prodMap P u x0 d (prodPath P u x0 d) = prodPath P u x0 d := by
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    show nextProd P u (d t) (prodPath P u x0 d t) = prodPath P u x0 d (t + 1)
    unfold nextProd prodPath
    rw [(compX_spec P hP).2.2 t]
    rfl

/-- **Gate D on the production core (PROVED).** -/
theorem prod_joint_fixed_point (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) {m M : ℝ} (hB : Band P m M) (hD : DemandAtBand P M) (u : ℝ)
    (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    (∃! path, prodMap P u x0 d path = path) ∧
      ∀ path, prodMap P u x0 d path = path → ProdProperties P u x0 d m M path := by
  have huniq : ∀ path, prodMap P u x0 d path = path → path = prodPath P u x0 d := by
    intro path hfix
    funext t
    induction t with
    | zero => rw [← hfix]; rfl
    | succ t ih =>
      rw [← hfix, ← prodPath_fixed P hP u x0 d]
      show nextProd P u (d t) (path t) = nextProd P u (d t) (prodPath P u x0 d t)
      rw [ih]
  refine ⟨⟨prodPath P u x0 d, prodPath_fixed P hP u x0 d, huniq⟩, fun path hfix => ?_⟩
  rw [huniq path hfix]
  exact loop_closes_production P hP hβ1 hB hD u x0 hx0 d hLevy

/-! ## Witness -/

/-- The witness economy: patience `1/8, 1/2`, `A = 16`, `α = 1/2`,
`γ = 1/4`, full depreciation, unit labour, `K0 = 64`, equal start
shares, unit cost 4, capacity 16. -/
noncomputable def witY : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := ![1 / 8, 1 / 2]
  A := 16
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 64
  x0 := ![1 / 2, 1 / 2]
  q := fun _ => 4
  a := fun _ => 1
  cap := fun _ => 16
  retainedRate := 0
  floorRate := 0

theorem witY_regular : Regular witY where
  β_pos := fun i => by fin_cases i <;> norm_num [witY]
  A_pos := by norm_num [witY]
  α_pos := by norm_num [witY]
  α_lt_one := by norm_num [witY]
  δ_le_one := by norm_num [witY]
  K0_pos := by norm_num [witY]
  x0_pos := fun i => by fin_cases i <;> norm_num [witY]
  x0_sum := by norm_num [witY, Fin.sum_univ_two]
  Lbar_pos := by norm_num [witY]
  γ_pos := by norm_num [witY]
  γ_lt_one := by norm_num [witY]
  unitCost_pos := by norm_num [witY, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [witY]
  cap_pos := by norm_num [witY]

theorem witY_uc : uc witY = 4 := by
  simp [uc, witY, JointComputeFactorChoice.unitCost]

theorem witY_compute {K : ℝ} (hK : 0 < K) : computeAt witY K = K ^ (2 / 3 : ℝ) := by
  unfold computeAt FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
  rw [show uc witY = 4 from witY_uc]
  simp only [witY, Real.one_rpow, mul_one]
  rw [show (1 / 4 : ℝ) * (16 * K ^ (1 / 2 : ℝ)) / 4 = K ^ (1 / 2 : ℝ) by ring,
    ← Real.rpow_mul hK.le]
  norm_num

theorem witY_out {K : ℝ} (hK : 0 < K) : outY witY K = 16 * K ^ (2 / 3 : ℝ) := by
  unfold outY
  rw [witY_compute hK]
  unfold FirmOptimalComputeDemand.base
  simp only [witY, Real.one_rpow, mul_one]
  rw [← Real.rpow_mul hK.le, mul_assoc, ← Real.rpow_add hK]
  norm_num

theorem witY_res {K : ℝ} (hK : 0 < K) : res witY K = 8 * K ^ (2 / 3 : ℝ) := by
  unfold res
  rw [witY_out hK]
  simp only [witY]
  ring

theorem cube_rpow {b r : ℝ} (hb : 0 < b) (n : ℕ) : ((b ^ n : ℝ)) ^ r = b ^ ((n : ℝ) * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]

theorem rpow64 : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
  rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, cube_rpow (by norm_num)]
  norm_num

theorem witY_band : Band witY 1 64 where
  m_pos := by norm_num
  m_le := by norm_num [witY]
  le_M := by norm_num [witY]
  top := fun i => by
    rw [witY_res (by norm_num), rpow64]; fin_cases i <;> norm_num [witY]
  bot := fun i => by
    rw [witY_res (by norm_num), Real.one_rpow]; fin_cases i <;> norm_num [witY]

theorem witY_demand : DemandAtBand witY 64 := by
  have h : FirmOptimalComputeDemand.Cstar witY.A witY.α witY.γ 64 witY.Lbar (uc witY) = 16 := by
    have := witY_compute (K := 64) (by norm_num)
    rw [rpow64] at this
    exact this
  unfold DemandAtBand
  rw [h]
  simp [witY]

theorem witY_levy (t : ℕ) :
    (1 / 2000 : ℝ) * ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - witY.α - witY.γ := by
  have h : ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) = 400 := by
    have := fundingPath_none canonicalInstitutionalState t
    unfold fundingPath at this
    rw [this]
    norm_num [canonicalInstitutionalState, adminCost]
  rw [h]
  norm_num [witY]

theorem witY_beta_lt_one : ∀ i, witY.β i < 1 := by
  intro i; fin_cases i <;> norm_num [witY]

theorem witY_K1 : prodK witY 1 = 40 := by
  show aggPatience witY (compX witY 0) * res witY witY.K0 = 40
  rw [show witY.K0 = 64 from rfl, witY_res (by norm_num), rpow64]
  show aggPatience witY witY.x0 * (8 * 16) = 40
  unfold aggPatience
  simp [witY, Fin.sum_univ_two]
  norm_num

/-- **Witness.** Output is `16 K^(2/3)`, capital stays in `[1, 64]`,
falls from 64 to 40 at date 1, the return changes from 2 at date 0,
the joint map has exactly one fixed point, and the loop closes. -/
theorem production_witness :
    (∀ K, 0 < K → outY witY K = 16 * K ^ (2 / 3 : ℝ)) ∧
    prodK witY 0 = 64 ∧ prodK witY 1 = 40 ∧ Rt witY 0 = 2 ∧ Rt witY 1 ≠ 2 ∧
    (∃! path, prodMap witY (1 / 2000) canonicalInstitutionalState
      (fun _ => Disturbance.none) path = path) ∧
    ProdProperties witY (1 / 2000) canonicalInstitutionalState (fun _ => Disturbance.none) 1 64
      (prodPath witY (1 / 2000) canonicalInstitutionalState (fun _ => Disturbance.none)) := by
  have hfp := prod_joint_fixed_point witY witY_regular witY_beta_lt_one witY_band witY_demand
    (1 / 2000) canonicalInstitutionalState canonical_institutional_viability _ witY_levy
  refine ⟨fun K hK => witY_out hK, rfl, witY_K1, ?_, ?_, hfp.1,
    loop_closes_production witY witY_regular witY_beta_lt_one witY_band witY_demand _ _
      canonical_institutional_viability _ witY_levy⟩
  · show res witY 64 / 64 = 2
    rw [witY_res (by norm_num), rpow64]; norm_num
  · show res witY (prodK witY 1) / prodK witY 1 ≠ 2
    rw [witY_K1, witY_res (by norm_num)]
    intro h
    have h10 : (40 : ℝ) ^ (2 / 3 : ℝ) = 10 := by linarith
    have hc : ((40 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 1600 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h10] at hc
    norm_num at hc

/-! ## NEGATIVEs -/

/-- **NEGATIVE for the old choice (output `A K`).** At the witness the
reduced form pays capital `α A K = 512`, while the marginal product of
the price leg's production pays `rentC K = α Y = 128`. -/
theorem ak_income_not_marginal_product_NEGATIVE :
    witY.α * (witY.A * witY.K0) = 512 ∧
    ComputeAugmentedProduction.rentC witY.A witY.α witY.γ 64 witY.Lbar (computeAt witY 64) * 64
      = 128 ∧
    witY.α * (witY.A * witY.K0)
      ≠ ComputeAugmentedProduction.rentC witY.A witY.α witY.γ 64 witY.Lbar
        (computeAt witY 64) * 64 := by
  have h := (factor_payments witY_regular (K := 64) (by norm_num)).1
  rw [witY_out (by norm_num), rpow64] at h
  have h128 : ComputeAugmentedProduction.rentC witY.A witY.α witY.γ 64 witY.Lbar
      (computeAt witY 64) * 64 = 128 := by
    rw [h]; norm_num [witY]
  refine ⟨by norm_num [witY], h128, ?_⟩
  rw [h128]; norm_num [witY]

/-- The witness with capacity 15. -/
noncomputable def witY15 : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with cap := fun _ => 15 }

theorem witY15_regular : Regular witY15 :=
  { witY_regular with
    cap_nonneg := fun _ => by norm_num [witY15]
    cap_pos := by norm_num [witY15] }

/-- **NEGATIVE (drops `DemandAtBand`, keeps every other hypothesis).**
With capacity 15, demand at the start capital is 16 and no path has
the production conclusion: the price fails at date 0. -/
theorem production_fails_without_demand_bound :
    Regular witY15 ∧ (∀ i, witY15.β i < 1) ∧ Band witY15 1 64 ∧
    InstitutionalViability canonicalInstitutionalState ∧
    (∀ t, (1 / 2000 : ℝ) * ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - witY15.α - witY15.γ) ∧
    ¬ DemandAtBand witY15 64 ∧
    ¬ ∃ path, ProdProperties witY15 (1 / 2000) canonicalInstitutionalState
      (fun _ => Disturbance.none) 1 64 path := by
  have hC : FirmOptimalComputeDemand.Cstar witY15.A witY15.α witY15.γ 64 witY15.Lbar
      (uc witY15) = 16 := by
    have := witY_compute (K := 64) (by norm_num)
    rw [rpow64] at this
    exact this
  refine ⟨witY15_regular, witY_beta_lt_one, ?_, canonical_institutional_viability, witY_levy,
    ?_, ?_⟩
  · exact ⟨witY_band.m_pos, witY_band.m_le, witY_band.le_M, witY_band.top, witY_band.bot⟩
  · unfold DemandAtBand; rw [hC]; norm_num [witY15]
  · rintro ⟨path, hK0, -, -, hlink, -, hprice, -⟩
    obtain ⟨w, r, p, C, cons, invG, Mh, alloc, h, hp⟩ := hprice 0
    have hpe : p = JointComputeFactorChoice.unitCost witY15.q witY15.a := by
      rw [← hp 0, (hlink 0).price 0]; rfl
    subst hpe
    have hfit := (unitCost_clears_iff witY15 witY15_regular
      (by rw [hK0]; exact witY15_regular.K0_pos)).mp ⟨w, r, C, cons, invG, Mh, alloc, h⟩
    rw [hK0] at hfit
    have : witY15.K0 = 64 := rfl
    rw [this] at hfit
    have hC' : FirmOptimalComputeDemand.Cstar witY15.A witY15.α witY15.γ 64 witY15.Lbar
        (JointComputeFactorChoice.unitCost witY15.q witY15.a) = 16 := hC
    rw [hC'] at hfit
    norm_num [witY15] at hfit

/-- **NEGATIVE (drops the levy bound, keeps every other hypothesis).**
With the budget unit at all of output the levy exceeds the wage bill and
workers' net consumption is negative at date 0. -/
theorem production_fails_without_levy_bound :
    Regular witY ∧ (∀ i, witY.β i < 1) ∧ Band witY 1 64 ∧ DemandAtBand witY 64 ∧
    InstitutionalViability canonicalInstitutionalState ∧
    ¬ ∃ path, ProdProperties witY 1 canonicalInstitutionalState
      (fun _ => Disturbance.none) 1 64 path := by
  refine ⟨witY_regular, witY_beta_lt_one, witY_band, witY_demand,
    canonical_institutional_viability, ?_⟩
  rintro ⟨path, hK0, -, hinst0, hlink, -, -, -, -, -, hw, -⟩
  have hl := hlink 0
  have hnet := hw 0
  unfold workerNetY at hnet
  rw [hl.wage, hl.levy, hinst0, hK0, show witY.K0 = 64 from rfl, witY_out (by norm_num),
    rpow64] at hnet
  norm_num [witY, maintenanceAction, canonicalInstitutionalState, adminCost] at hnet

end CompleteLoopProduction

#print axioms CompleteLoopProduction.computeAt_pos
#print axioms CompleteLoopProduction.outY_pos
#print axioms CompleteLoopProduction.outY_mono
#print axioms CompleteLoopProduction.res_pos
#print axioms CompleteLoopProduction.res_mono
#print axioms CompleteLoopProduction.factor_payments
#print axioms CompleteLoopProduction.agg_res_eq
#print axioms CompleteLoopProduction.capital_band
#print axioms CompleteLoopProduction.prodK_pos
#print axioms CompleteLoopProduction.Rt_bounds
#print axioms CompleteLoopProduction.dated_value
#print axioms CompleteLoopProduction.dated_bellman
#print axioms CompleteLoopProduction.kap_mul
#print axioms CompleteLoopProduction.settled_eq
#print axioms CompleteLoopProduction.loop_closes_production
#print axioms CompleteLoopProduction.prodPath_fixed
#print axioms CompleteLoopProduction.prod_joint_fixed_point
#print axioms CompleteLoopProduction.witY_regular
#print axioms CompleteLoopProduction.witY_uc
#print axioms CompleteLoopProduction.witY_compute
#print axioms CompleteLoopProduction.witY_out
#print axioms CompleteLoopProduction.witY_res
#print axioms CompleteLoopProduction.cube_rpow
#print axioms CompleteLoopProduction.rpow64
#print axioms CompleteLoopProduction.witY_band
#print axioms CompleteLoopProduction.witY_demand
#print axioms CompleteLoopProduction.witY_levy
#print axioms CompleteLoopProduction.witY_beta_lt_one
#print axioms CompleteLoopProduction.witY_K1
#print axioms CompleteLoopProduction.production_witness
#print axioms CompleteLoopProduction.ak_income_not_marginal_product_NEGATIVE
#print axioms CompleteLoopProduction.witY15_regular
#print axioms CompleteLoopProduction.production_fails_without_demand_bound
#print axioms CompleteLoopProduction.production_fails_without_levy_bound
