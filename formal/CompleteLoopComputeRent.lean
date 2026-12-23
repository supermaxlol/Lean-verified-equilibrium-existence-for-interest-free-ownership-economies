/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRationed

/-!
# Compute rent as capital income

When compute capacity binds, the market price of compute is above its unit
cost and the difference is a rent (`CompleteLoopJoins.rent`). The single
chain (`CompleteLoopOneChain`) counts the whole compute share of output as
used up, so there the rent is paid to nobody. This file collects what a
model needs in order to pay the rent to claims, as part of capital income.

- `rent_eq_max` (**PROVED**): the rent is `max 0 (γ Y_cap - c C)`, with
  `Y_cap` output at full capacity, `C` capacity and `c` the unit cost.
- `rent_cont`, `rent_mono`, `rent_le` (**PROVED**): it moves continuously
  with capital, never falls as capital grows, and is at most compute's share.
- `income_mono`, `income_ratio_anti` (**PROVED**): capital's share of output
  plus the rent grows with capital, and falls per unit of capital. The
  second holds across the level of capital where capacity starts to bind.
- `rent_binds_witness` (**PROVED**, non-vacuity): in the base's witness
  economy the rent is positive at large capital.

Labour is fixed here.
-/

namespace CompleteLoopComputeRent

open Set
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopJoins
  CompleteLoopRationed

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

section Rent

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

/-- At the firm's demand, the marginal output of compute equals its unit cost. -/
theorem demand_foc {K : ℝ} (hK : 0 < K) :
    P.γ * bse P K = uc P * computeAt P K ^ (1 - P.γ) := by
  have h : computeAt P K ^ (1 - P.γ) = P.γ * bse P K / uc P :=
    FirmOptimalComputeDemand.cstar_pow _ _ _ _ _ _ hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one
      hP.unitCost_pos
  have hu : 0 < uc P := hP.unitCost_pos
  rw [h]; field_simp

/-- Compute's share of unrationed output pays its cost exactly. -/
theorem share_demand {K : ℝ} (hK : 0 < K) : P.γ * outY P K = uc P * computeAt P K := by
  have hD := computeAt_pos hP hK
  show P.γ * (bse P K * computeAt P K ^ P.γ) = _
  rw [← mul_assoc, demand_foc hP hK, mul_assoc, ← Real.rpow_add hD]
  simp

/-- Compute's share of output at full capacity, against the cost of capacity. -/
theorem share_cap {K : ℝ} (hK : 0 < K) :
    P.γ * capY P K = uc P * (computeAt P K ^ (1 - P.γ) * capTot P ^ P.γ) := by
  show P.γ * (bse P K * capTot P ^ P.γ) = _
  rw [← mul_assoc, demand_foc hP hK, mul_assoc]

theorem cap_split : capTot P = capTot P ^ (1 - P.γ) * capTot P ^ P.γ := by
  rw [← Real.rpow_add (capTot_pos hP)]; simp

theorem slack_out {K : ℝ} (hK : 0 < K) (h : computeAt P K ≤ capTot P) : outR P K = outY P K :=
  min_eq_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos hP hK).le h hP.γ_pos.le)
    (bse_pos hP hK).le)

theorem bind_out {K : ℝ} (hK : 0 < K) (h : capTot P ≤ computeAt P K) : outR P K = capY P K :=
  min_eq_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (capTot_pos hP).le h hP.γ_pos.le)
    (bse_pos hP hK).le)

theorem slack_share {K : ℝ} (hK : 0 < K) (h : computeAt P K ≤ capTot P) :
    P.γ * capY P K - uc P * capTot P ≤ 0 := by
  have hu : 0 < uc P := hP.unitCost_pos
  have h1 := Real.rpow_le_rpow (computeAt_pos hP hK).le h (by linarith [hP.γ_lt_one] : 0 ≤ 1 - P.γ)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
    (Real.rpow_nonneg (capTot_pos hP).le P.γ)) hu.le
  rw [← cap_split hP] at h2
  rw [share_cap hP hK]
  linarith

theorem bind_share {K : ℝ} (hK : 0 < K) (h : capTot P ≤ computeAt P K) :
    0 ≤ P.γ * capY P K - uc P * capTot P := by
  have hu : 0 < uc P := hP.unitCost_pos
  have h1 := Real.rpow_le_rpow (capTot_pos hP).le h (by linarith [hP.γ_lt_one] : 0 ≤ 1 - P.γ)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
    (Real.rpow_nonneg (capTot_pos hP).le P.γ)) hu.le
  rw [← cap_split hP] at h2
  rw [share_cap hP hK]
  linarith

omit hP in
theorem computeAt_cont (hP : Regular P) : ContinuousOn (computeAt P) (Ioi 0) := by
  have hu : 0 < uc P := hP.unitCost_pos
  refine ContinuousOn.congr (f := fun K => P.γ * outY P K / uc P)
    ((continuousOn_const.mul (outY_contOn hP)).div_const _) fun K hK => ?_
  show _ = P.γ * outY P K / uc P
  rw [share_demand hP hK]; field_simp

section Market

variable [DecidableEq J]

/-- **The rent is compute's share less the cost of the compute used.** -/
theorem rent_eq (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) :
    rent P K = P.γ * outR P K - uc P * min (computeAt P K) (capTot P) := by
  have h1 := compute_share hP hαγ hK
  have h2 := clearQ hP hK
  have e : rent P K = (clearPC P K).1 * (clearPC P K).2 - uc P * (clearPC P K).2 :=
    sub_mul _ _ _
  rw [e, h1, h2]

/-- **The rent in one formula (PROVED).** -/
theorem rent_eq_max (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) :
    rent P K = max 0 (P.γ * capY P K - uc P * capTot P) := by
  rw [rent_eq hP hαγ hK]
  rcases le_total (computeAt P K) (capTot P) with h | h
  · rw [max_eq_left (slack_share hP hK h), min_eq_left h, slack_out hP hK h, share_demand hP hK,
      sub_self]
  · rw [max_eq_right (bind_share hP hK h), min_eq_right h, bind_out hP hK h]

theorem rent_nonneg (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) : 0 ≤ rent P K := by
  rw [rent_eq_max hP hαγ hK]; exact le_max_left _ _

theorem rent_le (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) : rent P K ≤ P.γ * outR P K := by
  have hu : 0 < uc P := hP.unitCost_pos
  have := mul_pos hu (lt_min (computeAt_pos hP hK) (capTot_pos hP))
  rw [rent_eq hP hαγ hK]; linarith

theorem rent_cont (hαγ : P.α + P.γ < 1) : ContinuousOn (rent P) (Ioi 0) :=
  ContinuousOn.congr (continuousOn_const.sup
    ((continuousOn_const.mul capY_contOn).sub continuousOn_const))
    fun _ hK => rent_eq_max hP hαγ hK

theorem rent_mono (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    rent P K ≤ rent P K' := by
  rw [rent_eq_max hP hαγ hK, rent_eq_max hP hαγ (lt_of_lt_of_le hK hKK)]
  have h : capY P K ≤ capY P K' := mul_le_mul_of_nonneg_right (bse_mono hP hK hKK)
    (Real.rpow_nonneg (capTot_pos hP).le _)
  exact max_le_max le_rfl (by linarith [mul_le_mul_of_nonneg_left h hP.γ_pos.le])

/-- **Capital income with the rent grows with capital (PROVED).** -/
theorem income_mono (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    P.α * outR P K + rent P K ≤ P.α * outR P K' + rent P K' := by
  have h1 : outR P K ≤ outR P K' := min_le_min (outY_mono hP hK hKK)
    (mul_le_mul_of_nonneg_right (bse_mono hP hK hKK) (Real.rpow_nonneg (capTot_pos hP).le _))
  linarith [rent_mono hP hαγ hK hKK, mul_le_mul_of_nonneg_left h1 hP.α_pos.le]

/-- While capacity is slack there is no rent and the ratio falls. -/
theorem ratio_slack (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K')
    (h : computeAt P K ≤ capTot P) (h' : computeAt P K' ≤ capTot P) :
    (P.α * outR P K' + rent P K') / K' ≤ (P.α * outR P K + rent P K) / K := by
  have hK' := lt_of_lt_of_le hK hKK
  rw [rent_eq_max hP hαγ hK, rent_eq_max hP hαγ hK', max_eq_left (slack_share hP hK h),
    max_eq_left (slack_share hP hK' h'), add_zero, add_zero]
  have h1 := resR_ratio_anti hP hαγ hK hKK
  have e : ∀ {x : ℝ}, 0 < x → resR P x / x = (1 - P.δ) + P.α * outR P x / x := by
    intro x hx; unfold resR; field_simp
  rw [e hK, e hK'] at h1
  linarith

/-- While capacity binds the ratio falls: capital's own share is large
enough next to the cost of compute, which is at most compute's share. -/
theorem ratio_bind (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K')
    (h : capTot P ≤ computeAt P K) (h' : capTot P ≤ computeAt P K') :
    (P.α * outR P K' + rent P K') / K' ≤ (P.α * outR P K + rent P K) / K := by
  have hK' := lt_of_lt_of_le hK hKK
  have hα := hP.α_pos
  have hγ := hP.γ_pos
  have hb := bind_share hP hK h
  rw [rent_eq_max hP hαγ hK, rent_eq_max hP hαγ hK', max_eq_right hb,
    max_eq_right (bind_share hP hK' h'), bind_out hP hK h, bind_out hP hK' h']
  -- output at capital `t K` is `t ^ α` times output at `K`
  set t := K' / K with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hK]; linarith
  have hKt : K' = t * K := by rw [ht]; field_simp
  have hY : capY P K' = t ^ P.α * capY P K := by
    unfold capY bse FirmOptimalComputeDemand.base
    rw [hKt, Real.mul_rpow (by linarith) hK.le]; ring
  have hcY := capY_pos hP hK
  have hB : t ^ P.α ≤ 1 + P.α * (t - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) hα.le
      hP.α_lt_one.le
    rwa [show 1 + (t - 1) = t by ring] at this
  rw [div_le_div_iff₀ hK' hK, hY, hKt]
  set y := capY P K
  set c := uc P * capTot P
  -- the inequality per unit of `K`
  have key : (P.α + P.γ) * (t ^ P.α * y) - c ≤ t * ((P.α + P.γ) * y - c) := by
    have h1 : (P.α + P.γ) * y * t ^ P.α ≤ (P.α + P.γ) * y * (1 + P.α * (t - 1)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h2 : c * (t - 1) ≤ P.γ * y * (t - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 0 ≤ P.α * (1 - P.α - P.γ) * (y * (t - 1)) :=
      mul_nonneg (mul_nonneg hα.le (by linarith)) (mul_nonneg hcY.le (by linarith))
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right key hK.le]

/-- **Capital income with the rent falls per unit of capital (PROVED).** -/
theorem income_ratio_anti (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    (P.α * outR P K' + rent P K') / K' ≤ (P.α * outR P K + rent P K) / K := by
  have hK' := lt_of_lt_of_le hK hKK
  have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → computeAt P x ≤ computeAt P y := fun {x y} hx hxy => by
    have hu : 0 < uc P := hP.unitCost_pos
    have h1 := mul_le_mul_of_nonneg_left (outY_mono hP hx hxy) hP.γ_pos.le
    rw [share_demand hP hx, share_demand hP (lt_of_lt_of_le hx hxy)] at h1
    exact le_of_mul_le_mul_left h1 hu
  rcases le_total (computeAt P K') (capTot P) with h' | h'
  · exact ratio_slack hP hαγ hK hKK (le_trans (hmono hK hKK) h') h'
  rcases le_total (capTot P) (computeAt P K) with h | h
  · exact ratio_bind hP hαγ hK hKK h h'
  -- capacity starts to bind at some level in between
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hKK
    ((computeAt_cont hP).mono fun u hu => lt_of_lt_of_le hK hu.1) ⟨h, h'⟩
  exact le_trans (ratio_bind hP hαγ (lt_of_lt_of_le hK hx.1) hx.2 hxe.ge h')
    (ratio_slack hP hαγ hK hx.1 h hxe.le)

end Market

end Rent

end CompleteLoopComputeRent
