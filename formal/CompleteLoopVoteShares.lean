/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopSavingWorkers

/-!
# Wealth and claim shares for any path of the capital income share

`CompleteLoopSavingWorkers` solves the saving-worker economy in closed
form. Its wealth shares depend on the levy only through the path `a_t`,
capital income as a share of the resources left to households. When
votes move the levy between wages and capital income, and compute rent
is partly invested, that path is no longer `α/(1-γ-λ_t)`. This file
states the same closed form for any path `a` between two bounds inside
`(0,1)`.

Nothing is derived again. The definitions are matched to those of
`CompleteLoopSavingWorkers` at a surrogate economy whose capital
exponent and levy path reproduce `a` exactly (`surrogate_aS`), and every
property is read off from that file.

- `sh_pos`, `sh_sum`, `sh_succ`, `ratio_rec` (**PROVED**): wealth shares
  are positive, add to one, move by patience, and the ratio of resources
  to wealth follows its recursion.
- `claimShare_sum`, `claimShare_zero` (**PROVED**): claim shares add to one and start
  at the given shares.
- `yT_bounds` (**PROVED**): bounds on capital income over wealth, from the
  bounds on `a` and on patience only.
- `claimShare_nonneg` (**PROVED**): when labour sits with the most patient
  households and they start with enough claims, no household ever
  borrows, whatever the path `a` between its bounds.
-/

namespace CompleteLoopVoteShares

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

section Defs

variable (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (a : ℕ → ℝ)

/-- Household `j`'s discounted factor on resources from date `t`. -/
noncomputable def qA (j : I) (t : ℕ) : ℝ :=
  (1 - P.β j) * ∑' k, P.β j ^ k * ∏ s ∈ range k, a (t + s + 1)

/-- The starting ratio of resources to wealth. -/
noncomputable def v0A : ℝ :=
  (∑ j, ℓ j * qA P a j 0) / (1 - a 0 * ((∑ j, P.x0 j * qA P a j 0) - ∑ j, ℓ j * qA P a j 0))

/-- Starting wealth shares. -/
noncomputable def sh0 (j : I) : ℝ :=
  a 0 * v0A P ℓ a * P.x0 j + ℓ j * (1 - a 0 * v0A P ℓ a)

/-- The normaliser. -/
noncomputable def MA (t : ℕ) : ℝ := ∑ j, sh0 P ℓ a j * P.β j ^ t

/-- Wealth shares. -/
noncomputable def sh (j : I) (t : ℕ) : ℝ := sh0 P ℓ a j * P.β j ^ t / MA P ℓ a t

/-- Patience weighted by wealth. -/
noncomputable def BA (t : ℕ) : ℝ := ∑ j, sh P ℓ a j t * P.β j

/-- The ratio of resources to total wealth. -/
noncomputable def ratio (t : ℕ) : ℝ := ∑ j, sh P ℓ a j t * qA P a j t

/-- The saving rate out of resources. -/
noncomputable def saveR (t : ℕ) : ℝ := 1 - (1 - BA P ℓ a t) / ratio P ℓ a t

/-- Capital income over total wealth. -/
noncomputable def yT (t : ℕ) : ℝ := a t * ratio P ℓ a t

/-- **Claim shares**: household `j`'s claims over total claims. -/
noncomputable def claimShare (j : I) (t : ℕ) : ℝ :=
  (sh P ℓ a j t - ℓ j * (1 - yT P ℓ a t)) / yT P ℓ a t

/-- The surrogate economy: capital exponent `alo (1-γ)`. -/
noncomputable def sur (alo : ℝ) : CanonicalPrimitives I κ J := { P with α := alo * (1 - P.γ) }

/-- The surrogate levy path. -/
noncomputable def surLam (alo : ℝ) (t : ℕ) : ℝ := 1 - P.γ - alo * (1 - P.γ) / a t

end Defs

/-- The standing conditions on households, and bounds on the path `a`. -/
structure AHyp (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (alo ahi : ℝ) (a : ℕ → ℝ) : Prop where
  reg : Regular P
  δ_one : P.δ = 1
  β_lt_one : ∀ j, P.β j < 1
  ℓ_nonneg : ∀ j, 0 ≤ ℓ j
  ℓ_sum : ∑ j, ℓ j = 1
  alo_pos : 0 < alo
  ahi_lt_one : ahi < 1
  mem : ∀ t, a t ∈ Set.Icc alo ahi

section Transfer

variable {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {alo ahi : ℝ} {a : ℕ → ℝ}
  (h : AHyp P ℓ alo ahi a)
include h

theorem a_pos (t : ℕ) : 0 < a t := lt_of_lt_of_le h.alo_pos (h.mem t).1

theorem a_lt_one (t : ℕ) : a t < 1 := lt_of_le_of_lt (h.mem t).2 h.ahi_lt_one

/-- The surrogate reproduces the path `a`. -/
theorem surrogate_aS (t : ℕ) : aS (sur P alo) (surLam P a alo) t = a t := by
  have h1 : 0 < 1 - P.γ := by linarith [h.reg.γ_lt_one]
  have ha := a_pos h t
  have hal := h.alo_pos
  unfold aS sur surLam
  simp only
  rw [show 1 - P.γ - (1 - P.γ - alo * (1 - P.γ) / a t) = alo * (1 - P.γ) / a t by ring]
  field_simp

/-- The surrogate meets the standing conditions of the saving-worker economy. -/
theorem surrogate_shyp : SHyp (sur P alo) ℓ (surLam P a alo) := by
  have h1 : 0 < 1 - P.γ := by linarith [h.reg.γ_lt_one]
  have hal := h.alo_pos
  have hal1 : alo < 1 := lt_of_le_of_lt (h.mem 0).1 (a_lt_one h 0)
  have hα : 0 < alo * (1 - P.γ) := mul_pos hal h1
  refine ⟨{ h.reg with α_pos := hα, α_lt_one := ?_ }, h.δ_one, h.β_lt_one, h.ℓ_nonneg, h.ℓ_sum,
    fun t => ?_, fun t => ?_⟩
  · show alo * (1 - P.γ) < 1
    nlinarith [h.reg.γ_pos]
  · unfold surLam
    rw [sub_nonneg, div_le_iff₀ (a_pos h t)]
    nlinarith [(h.mem t).1]
  · show alo * (1 - P.γ) + P.γ + (1 - P.γ - alo * (1 - P.γ) / a t) < 1
    have : alo * (1 - P.γ) < alo * (1 - P.γ) / a t := by
      rw [lt_div_iff₀ (a_pos h t)]
      nlinarith [a_lt_one h t]
    linarith

theorem qA_eq (j : I) (t : ℕ) : qA P a j t = q (sur P alo) (surLam P a alo) j t := by
  unfold qA q Dg term
  simp_rw [surrogate_aS h]
  rfl

theorem v0A_eq : v0A P ℓ a = v0 (sur P alo) ℓ (surLam P a alo) := by
  unfold v0A v0 Xq Lq
  simp_rw [surrogate_aS h, qA_eq h]
  rfl

theorem sh0_eq (j : I) : sh0 P ℓ a j = th0 (sur P alo) ℓ (surLam P a alo) j := by
  unfold sh0 th0
  rw [surrogate_aS h, v0A_eq h]
  rfl

theorem MA_eq (t : ℕ) : MA P ℓ a t = Mt (sur P alo) ℓ (surLam P a alo) t := by
  unfold MA Mt
  simp_rw [sh0_eq h]
  rfl

theorem sh_eq (j : I) (t : ℕ) : sh P ℓ a j t = th (sur P alo) ℓ (surLam P a alo) j t := by
  unfold sh th
  rw [sh0_eq h, MA_eq h]
  rfl

theorem BA_eq (t : ℕ) : BA P ℓ a t = Bt (sur P alo) ℓ (surLam P a alo) t := by
  unfold BA Bt
  simp_rw [sh_eq h]
  rfl

theorem ratio_eq (t : ℕ) : ratio P ℓ a t = vt (sur P alo) ℓ (surLam P a alo) t := by
  unfold ratio vt
  simp_rw [sh_eq h, qA_eq h]

variable [Nonempty I]

theorem sh_pos (j : I) (t : ℕ) : 0 < sh P ℓ a j t := by
  rw [sh_eq h]; exact th_pos (surrogate_shyp h) j t

theorem sh_sum (t : ℕ) : ∑ j, sh P ℓ a j t = 1 := by
  simp_rw [sh_eq h]; exact th_sum (surrogate_shyp h) t

theorem MA_pos (t : ℕ) : 0 < MA P ℓ a t := by
  rw [MA_eq h]; exact Mt_pos (surrogate_shyp h) t

theorem BA_pos (t : ℕ) : 0 < BA P ℓ a t := by rw [BA_eq h]; exact Bt_pos (surrogate_shyp h) t

theorem BA_lt_one (t : ℕ) : BA P ℓ a t < 1 := by
  rw [BA_eq h]; exact Bt_lt_one (surrogate_shyp h) t

/-- **Shares move by patience (PROVED).** -/
theorem sh_succ (j : I) (t : ℕ) :
    sh P ℓ a j (t + 1) * BA P ℓ a t = sh P ℓ a j t * P.β j := by
  simp_rw [sh_eq h, BA_eq h]; exact th_succ (surrogate_shyp h) j t

/-- **The ratio recursion (PROVED).** -/
theorem ratio_rec (t : ℕ) : ratio P ℓ a t
    = (1 - BA P ℓ a t) + a (t + 1) * BA P ℓ a t * ratio P ℓ a (t + 1) := by
  rw [ratio_eq h, ratio_eq h, BA_eq h]
  conv_rhs => rw [← surrogate_aS h (t + 1)]
  exact vt_rec (surrogate_shyp h) t

theorem ratio_pos (t : ℕ) : 0 < ratio P ℓ a t := by
  rw [ratio_eq h]; exact vt_pos (surrogate_shyp h) t

theorem yT_pos (t : ℕ) : 0 < yT P ℓ a t := mul_pos (a_pos h t) (ratio_pos h t)

theorem yT_le_one (t : ℕ) : yT P ℓ a t ≤ 1 := by
  unfold yT
  rw [ratio_eq h, ← surrogate_aS h t]; exact avt_le_one (surrogate_shyp h) t

theorem saveR_pos (t : ℕ) : 0 < saveR P ℓ a t := by
  unfold saveR; rw [ratio_eq h, BA_eq h]; exact saveRate_pos (surrogate_shyp h) t

/-- `s_t v_t = B_t y_{t+1}`: what is saved is next date's capital income share. -/
theorem saveR_ratio (t : ℕ) :
    saveR P ℓ a t * ratio P ℓ a t = BA P ℓ a t * yT P ℓ a (t + 1) := by
  unfold saveR yT
  have := (ratio_pos h t).ne'
  rw [sub_mul, div_mul_cancel₀ _ this, one_mul]
  linarith [ratio_rec h t]

omit [Nonempty I] in
theorem sh_zero (j : I) : sh P ℓ a j 0 = sh0 P ℓ a j := by
  rw [sh_eq h, sh0_eq h]; exact th_zero (surrogate_shyp h) j

omit [Nonempty I] in
theorem ratio_zero : ratio P ℓ a 0 = v0A P ℓ a := by
  rw [ratio_eq h, v0A_eq h]; exact vt_zero (surrogate_shyp h)

theorem claimShare_sum (t : ℕ) : ∑ j, claimShare P ℓ a j t = 1 := by
  unfold claimShare
  rw [← sum_div, sum_sub_distrib, sh_sum h, ← sum_mul, h.ℓ_sum]
  have := (yT_pos h t).ne'
  field_simp
  ring

theorem claimShare_zero (j : I) : claimShare P ℓ a j 0 = P.x0 j := by
  have hy := (yT_pos h 0).ne'
  unfold claimShare
  rw [div_eq_iff hy, sh_zero h]
  unfold sh0 yT
  rw [ratio_zero h]
  ring

/-- The gap between claims and labour is the gap between wealth and labour, scaled. -/
theorem claimShare_sub (j : I) (t : ℕ) :
    claimShare P ℓ a j t - ℓ j = (sh P ℓ a j t - ℓ j) / yT P ℓ a t := by
  have := (yT_pos h t).ne'
  unfold claimShare
  field_simp
  ring

/-- Wealth in terms of claims and labour. -/
theorem sh_of_claimShare (j : I) (t : ℕ) :
    sh P ℓ a j t = yT P ℓ a t * claimShare P ℓ a j t + ℓ j * (1 - yT P ℓ a t) := by
  have := (yT_pos h t).ne'
  unfold claimShare
  field_simp
  ring

end Transfer

/-! ## Bounds from primitives -/

/-- The least capital income over wealth, given `a ≥ alo` and patience at most `b`. -/
noncomputable def yLo (alo b : ℝ) : ℝ := alo * (1 - b) / (1 - b * alo)

section Bounds

variable {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {alo ahi : ℝ} {a : ℕ → ℝ}
  (h : AHyp P ℓ alo ahi a)
include h

theorem summable_qA (j : I) (t : ℕ) :
    Summable fun k => P.β j ^ k * ∏ s ∈ range k, a (t + s + 1) := by
  have := summable_term (surrogate_shyp h) j t
  unfold term at this
  simp_rw [surrogate_aS h] at this
  exact this

theorem qA_ge {b : ℝ} (hb : ∀ j, P.β j ≤ b) (hb1 : b < 1) (j : I) (t : ℕ) :
    (1 - b) / (1 - b * alo) ≤ qA P a j t := by
  have hβ := h.reg.β_pos j
  have hal := h.alo_pos
  have hal1 : alo < 1 := lt_of_le_of_lt (h.mem 0).1 (a_lt_one h 0)
  have hβa : P.β j * alo < 1 := by nlinarith [h.β_lt_one j]
  have hba : b * alo < 1 := by nlinarith [hb j]
  have hD : (1 - P.β j * alo)⁻¹ ≤ ∑' k, P.β j ^ k * ∏ s ∈ range k, a (t + s + 1) := by
    rw [← tsum_geometric_of_lt_one (by positivity) hβa]
    refine (summable_geometric_of_lt_one (by positivity) hβa).tsum_le_tsum (fun k => ?_)
      (summable_qA h j t)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hβ k).le
    calc alo ^ k = ∏ _s ∈ range k, alo := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hal.le) fun s _ => (h.mem _).1
  have h1β : 0 < 1 - P.β j := by linarith [h.β_lt_one j]
  calc (1 - b) / (1 - b * alo) ≤ (1 - P.β j) / (1 - P.β j * alo) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb j)) (sub_nonneg.mpr hal1.le)]
    _ = (1 - P.β j) * (1 - P.β j * alo)⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hD h1β.le

theorem qA_le {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ j, b ≤ P.β j) (j : I) (t : ℕ) :
    qA P a j t ≤ (1 - b) / (1 - b * ahi) := by
  have hβ := h.reg.β_pos j
  have hah0 : 0 < ahi := lt_of_lt_of_le (a_pos h 0) (h.mem 0).2
  have hah := h.ahi_lt_one
  have hβa : P.β j * ahi < 1 := by nlinarith [h.β_lt_one j]
  have hba : b * ahi < 1 := by nlinarith [hb j, h.β_lt_one j]
  have hD : ∑' k, P.β j ^ k * ∏ s ∈ range k, a (t + s + 1) ≤ (1 - P.β j * ahi)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by positivity) hβa]
    refine (summable_qA h j t).tsum_le_tsum (fun k => ?_)
      (summable_geometric_of_lt_one (by positivity) hβa)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hβ k).le
    calc _ ≤ ∏ _s ∈ range k, ahi := prod_le_prod₀ (fun s _ => (a_pos h _).le) fun s _ => (h.mem _).2
      _ = ahi ^ k := by simp
  have h1β : 0 < 1 - P.β j := by linarith [h.β_lt_one j]
  calc qA P a j t ≤ (1 - P.β j) * (1 - P.β j * ahi)⁻¹ := mul_le_mul_of_nonneg_left hD h1β.le
    _ = (1 - P.β j) / (1 - P.β j * ahi) := (div_eq_mul_inv _ _).symm
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb j)) (sub_nonneg.mpr hah.le)]

variable [Nonempty I]

/-- **Bounds on capital income over wealth (PROVED).** -/
theorem yT_bounds {blo bhi : ℝ} (hb0 : 0 ≤ blo) (hlo : ∀ j, blo ≤ P.β j) (hhi : ∀ j, P.β j ≤ bhi)
    (hb1 : bhi < 1) (t : ℕ) : yLo alo bhi ≤ yT P ℓ a t ∧ yT P ℓ a t ≤ yLo ahi blo := by
  have hs := sh_sum h t
  have hv1 : (1 - bhi) / (1 - bhi * alo) ≤ ratio P ℓ a t := by
    calc (1 - bhi) / (1 - bhi * alo)
        = ∑ j, sh P ℓ a j t * ((1 - bhi) / (1 - bhi * alo)) := by rw [← sum_mul, hs, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (qA_ge h hhi hb1 j t) (sh_pos h j t).le
  have hv2 : ratio P ℓ a t ≤ (1 - blo) / (1 - blo * ahi) := by
    calc ratio P ℓ a t ≤ ∑ j, sh P ℓ a j t * ((1 - blo) / (1 - blo * ahi)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (qA_le h hb0 hlo j t) (sh_pos h j t).le
      _ = _ := by rw [← sum_mul, hs, one_mul]
  have ha := h.mem t
  have hv := ratio_pos h t
  unfold yLo yT
  constructor
  · rw [mul_div_assoc]
    calc alo * ((1 - bhi) / (1 - bhi * alo)) ≤ alo * ratio P ℓ a t :=
          mul_le_mul_of_nonneg_left hv1 h.alo_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.1 hv.le
  · rw [mul_div_assoc]
    calc a t * ratio P ℓ a t ≤ ahi * ratio P ℓ a t := mul_le_mul_of_nonneg_right ha.2 hv.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (le_trans (a_pos h t).le ha.2)

/-- With labour at the most patient, a labouring household's wealth share never falls below its start. -/
theorem sh_ge_start (hPL : CompleteLoopHouseholds.PatientLabour P ℓ) {j : I} (hj : 0 < ℓ j) (t : ℕ) :
    sh P ℓ a j 0 ≤ sh P ℓ a j t := by
  have h0 : ∀ k, 0 < sh0 P ℓ a k := fun k => by rw [← sh_zero h]; exact sh_pos h k 0
  have hs0 : ∑ k, sh0 P ℓ a k = 1 := by
    rw [← sh_sum h 0]; exact sum_congr rfl fun k _ => (sh_zero h k).symm
  rw [sh_zero h]
  unfold sh
  rw [le_div_iff₀ (MA_pos h t)]
  refine mul_le_mul_of_nonneg_left ?_ (h0 j).le
  calc MA P ℓ a t ≤ ∑ k, sh0 P ℓ a k * P.β j ^ t :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (h.reg.β_pos k).le (hPL j hj k) t) (h0 k).le
    _ = P.β j ^ t := by rw [← sum_mul, hs0, one_mul]

/-- **No borrowing for any path `a` between its bounds (PROVED).** Labour
sits with the most patient, and labouring households start with at
least the share `1 - yLo alo bhi / yLo ahi blo` of claims per unit of
labour. -/
theorem claimShare_nonneg (hPL : CompleteLoopHouseholds.PatientLabour P ℓ) {blo bhi : ℝ}
    (hb0 : 0 ≤ blo) (hlo : ∀ j, blo ≤ P.β j) (hhi : ∀ j, P.β j ≤ bhi) (hb1 : bhi < 1)
    (hstart : ∀ j, ℓ j * (yLo ahi blo - yLo alo bhi) ≤ P.x0 j * yLo ahi blo) (j : I) (t : ℕ) :
    0 ≤ claimShare P ℓ a j t := by
  have hy := yT_pos h t
  refine div_nonneg ?_ hy.le
  rcases (h.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul, sub_zero]; exact (sh_pos h j t).le
  · have h1 := sh_ge_start h hPL hpos t
    have h2 := sh_of_claimShare h j 0
    rw [claimShare_zero h] at h2
    obtain ⟨-, hu⟩ := yT_bounds h hb0 hlo hhi hb1 0
    obtain ⟨hl, -⟩ := yT_bounds h hb0 hlo hhi hb1 t
    have hy0 := yT_pos h 0
    have hx := h.reg.x0_pos j
    have hY := lt_of_lt_of_le hy0 hu
    -- y0 x0 + ℓ (y_t - y0) ≥ 0
    have key : ℓ j * (yT P ℓ a 0 - yLo alo bhi) ≤ P.x0 j * yT P ℓ a 0 := by
      by_contra hc
      push Not at hc
      have hs := hstart j
      have hlo0 : 0 < yLo alo bhi := by
        have hbb : 0 < bhi := lt_of_lt_of_le (h.reg.β_pos j) (hhi j)
        have : alo < 1 := lt_of_le_of_lt (h.mem 0).1 (a_lt_one h 0)
        exact div_pos (mul_pos h.alo_pos (by linarith)) (by nlinarith [h.alo_pos])
      -- (ℓ - x0) y0 > ℓ ylo > 0, so ℓ > x0, so (ℓ - x0) yhi > ℓ ylo
      have h3 : 0 < (ℓ j - P.x0 j) * yT P ℓ a 0 := by nlinarith [mul_pos hpos hlo0]
      have h4 : 0 < ℓ j - P.x0 j := by
        by_contra h5; push Not at h5; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hu h4.le]
    nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]

end Bounds

end CompleteLoopVoteShares

#print axioms CompleteLoopVoteShares.a_pos
#print axioms CompleteLoopVoteShares.a_lt_one
#print axioms CompleteLoopVoteShares.surrogate_aS
#print axioms CompleteLoopVoteShares.surrogate_shyp
#print axioms CompleteLoopVoteShares.qA_eq
#print axioms CompleteLoopVoteShares.v0A_eq
#print axioms CompleteLoopVoteShares.sh0_eq
#print axioms CompleteLoopVoteShares.MA_eq
#print axioms CompleteLoopVoteShares.sh_eq
#print axioms CompleteLoopVoteShares.BA_eq
#print axioms CompleteLoopVoteShares.ratio_eq
#print axioms CompleteLoopVoteShares.sh_pos
#print axioms CompleteLoopVoteShares.sh_sum
#print axioms CompleteLoopVoteShares.MA_pos
#print axioms CompleteLoopVoteShares.BA_pos
#print axioms CompleteLoopVoteShares.BA_lt_one
#print axioms CompleteLoopVoteShares.sh_succ
#print axioms CompleteLoopVoteShares.ratio_rec
#print axioms CompleteLoopVoteShares.ratio_pos
#print axioms CompleteLoopVoteShares.yT_pos
#print axioms CompleteLoopVoteShares.yT_le_one
#print axioms CompleteLoopVoteShares.saveR_pos
#print axioms CompleteLoopVoteShares.saveR_ratio
#print axioms CompleteLoopVoteShares.sh_zero
#print axioms CompleteLoopVoteShares.ratio_zero
#print axioms CompleteLoopVoteShares.claimShare_sum
#print axioms CompleteLoopVoteShares.claimShare_zero
#print axioms CompleteLoopVoteShares.claimShare_sub
#print axioms CompleteLoopVoteShares.sh_of_claimShare
#print axioms CompleteLoopVoteShares.summable_qA
#print axioms CompleteLoopVoteShares.qA_ge
#print axioms CompleteLoopVoteShares.qA_le
#print axioms CompleteLoopVoteShares.yT_bounds
#print axioms CompleteLoopVoteShares.sh_ge_start
#print axioms CompleteLoopVoteShares.claimShare_nonneg
