/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneChain
import LabourAllTypes

/-!
# Hours chosen by households on the single chain (work in progress)

Nothing here is PROVED until the file compiles. Limit already known: a wage
levy that itself changes by date is not covered.
-/

namespace CompleteLoopHours

open Filter Topology Finset Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopJoins
  CompleteLoopRationed CompleteLoopCRRAGeneric CompleteLoopSavingWorkers CompleteLoopOneChain

/-! ## One household's hours -/

/-- The cost of working `n` hours, in goods. -/
noncomputable def cost (ψ χ n : ℝ) : ℝ := χ * n ^ (1 + 1 / ψ) / (1 + 1 / ψ)

/-- The hours chosen at the net pay per hour `y`. -/
noncomputable def hrs (ψ χ y : ℝ) : ℝ := (y / χ) ^ ψ

section Hours

variable {ψ χ y : ℝ} (hψ : 0 < ψ) (hχ : 0 < χ)
include hψ

omit hψ in
theorem hrs_nonneg (hχ : 0 < χ) (hy : 0 ≤ y) : 0 ≤ hrs ψ χ y :=
  Real.rpow_nonneg (div_nonneg hy hχ.le) _

theorem exp_gt_one : 1 < 1 + 1 / ψ := by have := one_div_pos.mpr hψ; linarith

include hχ

theorem cost_nonneg {n : ℝ} (hn : 0 ≤ n) : 0 ≤ cost ψ χ n := by
  have := exp_gt_one hψ
  exact div_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hn _)) (by linarith)

theorem hrs_zero : hrs ψ χ 0 = 0 := by simp [hrs, hψ.ne']

/-- At the chosen hours the marginal cost of an hour is its net pay. -/
theorem hrs_foc (hy : 0 ≤ y) : χ * hrs ψ χ y ^ (1 / ψ) = y := by
  unfold hrs
  rw [← Real.rpow_mul (div_nonneg hy hχ.le), mul_one_div_cancel hψ.ne', Real.rpow_one]
  field_simp

/-- At the chosen hours the cost of work is the share `ψ/(1+ψ)` of net pay. -/
theorem cost_hrs (hy : 0 ≤ y) : cost ψ χ (hrs ψ χ y) = ψ / (1 + ψ) * (y * hrs ψ χ y) := by
  have hf := hrs_foc hψ hχ hy
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, hrs_zero hψ hχ]
    have := exp_gt_one hψ
    simp [cost, Real.zero_rpow (show 1 + ψ⁻¹ ≠ 0 by rw [← one_div]; linarith)]
  · have hh : 0 < hrs ψ χ y := Real.rpow_pos_of_pos (div_pos hpos hχ) _
    unfold cost
    rw [Real.rpow_add hh, Real.rpow_one]
    calc χ * (hrs ψ χ y * hrs ψ χ y ^ (1 / ψ)) / (1 + 1 / ψ)
        = (χ * hrs ψ χ y ^ (1 / ψ)) * hrs ψ χ y / (1 + 1 / ψ) := by ring
      _ = _ := by rw [hf]; field_simp

/-- Net pay less the cost of work, at the chosen hours. -/
theorem net_hrs (hy : 0 ≤ y) :
    y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) = y * hrs ψ χ y / (1 + ψ) := by
  rw [cost_hrs hψ hχ hy]; field_simp; ring

/-- **The chosen hours are the unique best hours (PROVED).** -/
theorem hrs_best (hy : 0 ≤ y) {n : ℝ} (hn : 0 ≤ n) :
    y * n - cost ψ χ n ≤ y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) ∧
      (y * n - cost ψ χ n = y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) → n = hrs ψ χ y) := by
  have hq := exp_gt_one hψ
  have hq0 : 0 < 1 + 1 / ψ := by linarith
  suffices h : n ≠ hrs ψ χ y → y * n - cost ψ χ n < y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) by
    refine ⟨?_, fun he => by_contra fun hne => (h hne).ne he⟩
    by_cases he : n = hrs ψ χ y
    · rw [he]
    · exact (h he).le
  intro hne
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, hrs_zero hψ hχ] at hne ⊢
    have hn' : 0 < n := lt_of_le_of_ne hn (Ne.symm hne)
    have h1 : 0 < cost ψ χ n := div_pos (mul_pos hχ (Real.rpow_pos_of_pos hn' _)) hq0
    have h2 : cost ψ χ 0 = 0 := by
      simp [cost, Real.zero_rpow (show 1 + ψ⁻¹ ≠ 0 by rw [← one_div]; linarith)]
    rw [h2]; linarith
  · have hh : 0 < hrs ψ χ y := Real.rpow_pos_of_pos (div_pos hpos hχ) _
    have hf := hrs_foc hψ hχ hy
    set n0 := hrs ψ χ y with hn0
    have hx0 : 0 ≤ n / n0 := div_nonneg hn hh.le
    have hx1 : n / n0 - 1 ≠ 0 := by
      intro h; apply hne; rw [sub_eq_zero, div_eq_one_iff_eq hh.ne'] at h; exact h
    have hb := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ n / n0 - 1) hx1 hq
    rw [show 1 + (n / n0 - 1) = n / n0 by ring] at hb
    have e1 : cost ψ χ n = y * n0 * (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) := by
      unfold cost
      have : n ^ (1 + 1 / ψ) = n0 ^ (1 + 1 / ψ) * (n / n0) ^ (1 + 1 / ψ) := by
        rw [← Real.mul_rpow hh.le hx0, mul_div_cancel₀ _ hh.ne']
      rw [this, Real.rpow_add hh, Real.rpow_one]
      calc _ = (χ * n0 ^ (1 / ψ)) * n0 * (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) := by ring
        _ = _ := by rw [hf]
    have e2 : cost ψ χ n0 = y * n0 / (1 + 1 / ψ) := by
      rw [cost_hrs hψ hχ hy]; field_simp
    have e3 : y * n = y * n0 * (n / n0) := by field_simp
    rw [e1, e2, e3]
    have hyn : 0 < y * n0 := mul_pos hpos hh
    have key : n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) < 1 - 1 / (1 + 1 / ψ) := by
      rw [← sub_pos]
      have : 0 < ((n / n0) ^ (1 + 1 / ψ) - (1 + (1 + 1 / ψ) * (n / n0 - 1))) / (1 + 1 / ψ) :=
        div_pos (by linarith) hq0
      have e : ((n / n0) ^ (1 + 1 / ψ) - (1 + (1 + 1 / ψ) * (n / n0 - 1))) / (1 + 1 / ψ)
          = 1 - 1 / (1 + 1 / ψ) - (n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ)) := by
        generalize (n / n0) ^ (1 + 1 / ψ) = X
        generalize n / n0 = x
        field_simp
        ring
      linarith
    have := mul_lt_mul_of_pos_left key hyn
    calc _ = y * n0 * (n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ)) := by ring
      _ < y * n0 * (1 - 1 / (1 + 1 / ψ)) := this
      _ = _ := by ring

omit hχ in
theorem hrs_mono (hχ : 0 < χ) {y' : ℝ} (hy : 0 ≤ y) (h : y ≤ y') : hrs ψ χ y ≤ hrs ψ χ y' :=
  Real.rpow_le_rpow (div_nonneg hy hχ.le) (div_le_div_of_nonneg_right h hχ.le) hψ.le

end Hours

/-! ## Two power branches and one clearing level -/

section Branch

/-- With `q > r`, `N^q ≤ c N^r` exactly when `N ≤ c^{1/(q-r)}`. -/
theorem branch_le {q r c N : ℝ} (hqr : r < q) (hc : 0 < c) (hN : 0 < N) :
    N ^ q ≤ c * N ^ r ↔ N ≤ c ^ (1 / (q - r)) := by
  have hd : 0 < q - r := by linarith
  have hr := Real.rpow_pos_of_pos hN r
  have e : N ^ q = N ^ (q - r) * N ^ r := by rw [← Real.rpow_add hN]; congr 1; ring
  rw [e, mul_le_mul_iff_left₀ hr]
  have e2 : (c ^ (1 / (q - r))) ^ (q - r) = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  constructor
  · intro h
    rw [← e2] at h
    exact (Real.rpow_le_rpow_iff hN.le (Real.rpow_pos_of_pos hc _).le hd).mp h
  · intro h
    rw [← e2]
    exact Real.rpow_le_rpow hN.le h hd.le

theorem branch_eq {q r c N : ℝ} (hqr : r < q) (hc : 0 < c) (hN : 0 < N) :
    N ^ q = c * N ^ r ↔ N = c ^ (1 / (q - r)) := by
  have hd : 0 < q - r := by linarith
  have hr := Real.rpow_pos_of_pos hN r
  have e : N ^ q = N ^ (q - r) * N ^ r := by rw [← Real.rpow_add hN]; congr 1; ring
  have e2 : (c ^ (1 / (q - r))) ^ (q - r) = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  constructor
  · intro h
    rw [e] at h
    have h' := mul_right_cancel₀ hr.ne' h
    rw [← h', ← Real.rpow_mul hN.le, mul_one_div_cancel hd.ne', Real.rpow_one]
  · intro h
    rw [e, h, e2]

/-- **One clearing level.** `N^q = min (c₁ N^{r₁}) (c₂ N^{r₂})` has exactly
one positive solution, the smaller of the two branch solutions. -/
theorem branch_min {q r₁ r₂ c₁ c₂ N : ℝ} (h₁ : r₁ < q) (h₂ : r₂ < q) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hN : 0 < N) :
    N ^ q = min (c₁ * N ^ r₁) (c₂ * N ^ r₂) ↔
      N = min (c₁ ^ (1 / (q - r₁))) (c₂ ^ (1 / (q - r₂))) := by
  constructor
  · intro h
    have h1 := (branch_le h₁ hc₁ hN).mp (h.le.trans (min_le_left _ _))
    have h2 := (branch_le h₂ hc₂ hN).mp (h.le.trans (min_le_right _ _))
    rcases min_choice (c₁ * N ^ r₁) (c₂ * N ^ r₂) with hm | hm
    · rw [hm] at h
      have := (branch_eq h₁ hc₁ hN).mp h
      rw [← this, min_eq_left h2]
    · rw [hm] at h
      have := (branch_eq h₂ hc₂ hN).mp h
      rw [← this, min_eq_right h1]
  · intro h
    have h1 := (branch_le h₁ hc₁ hN).mpr (h.le.trans (min_le_left _ _))
    have h2 := (branch_le h₂ hc₂ hN).mpr (h.le.trans (min_le_right _ _))
    rcases min_choice (c₁ ^ (1 / (q - r₁))) (c₂ ^ (1 / (q - r₂))) with hm | hm
    · rw [hm] at h
      have := (branch_eq h₁ hc₁ hN).mpr h
      rw [← this, min_eq_left h2]
    · rw [hm] at h
      have := (branch_eq h₂ hc₂ hN).mpr h
      rw [← this, min_eq_right h1]

end Branch

/-! ## Output as a function of capital and labour -/

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The primitives with labour `N` in place of the fixed labour. -/
def atL (P : CanonicalPrimitives I κ J) (N : ℝ) : CanonicalPrimitives I κ J := { P with Lbar := N }

omit [Fintype κ] in
theorem atL_regular {P : CanonicalPrimitives I κ J} [Fintype κ] (hP : Regular P) {N : ℝ}
    (hN : 0 < N) : Regular (atL P N) := { hP with Lbar_pos := hN }

/-- The scale of output when compute fits capacity. -/
noncomputable def D1 (P : CanonicalPrimitives I κ J) : ℝ :=
  P.A ^ (1 / (1 - P.γ)) * (P.γ / uc P) ^ (P.γ / (1 - P.γ))

/-- The scale of output when capacity binds. -/
noncomputable def D2 (P : CanonicalPrimitives I κ J) : ℝ := P.A * capTot P ^ P.γ

/-- Labour's exponent when compute fits capacity. -/
noncomputable def r1 (P : CanonicalPrimitives I κ J) : ℝ := (1 - P.α - P.γ) / (1 - P.γ)

/-- Labour's exponent when capacity binds. -/
noncomputable def r2 (P : CanonicalPrimitives I κ J) : ℝ := 1 - P.α - P.γ

section Output

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

theorem D1_pos : 0 < D1 P :=
  mul_pos (Real.rpow_pos_of_pos hP.A_pos _)
    (Real.rpow_pos_of_pos (div_pos hP.γ_pos hP.unitCost_pos) _)

theorem D2_pos : 0 < D2 P := mul_pos hP.A_pos (Real.rpow_pos_of_pos (capTot_pos hP) _)

/-- **Rationed output in capital and labour (PROVED).** -/
theorem outR_atL {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    outR (atL P N) K
      = min (D1 P * K ^ theta P * N ^ r1 P) (D2 P * K ^ P.α * N ^ r2 P) := by
  have h1γ : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
  unfold outR
  congr 1
  · rw [outY_power (atL_regular hP hN) hK]
    have hA := hP.A_pos
    have : Atil (atL P N) = D1 P * N ^ r1 P := by
      show (P.A * N ^ (1 - P.α - P.γ)) ^ (1 / (1 - P.γ)) * (P.γ / uc P) ^ (P.γ / (1 - P.γ)) = _
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
      unfold D1 r1
      rw [mul_one_div]
      ring
    rw [this]
    show D1 P * N ^ r1 P * K ^ theta P = _
    ring
  · show P.A * K ^ P.α * N ^ (1 - P.α - P.γ) * capTot P ^ P.γ = _
    unfold D2 r2
    ring

end Output

end CompleteLoopHours
