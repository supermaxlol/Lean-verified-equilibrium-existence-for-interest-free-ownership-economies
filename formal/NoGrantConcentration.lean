/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!

**Status: NEGATIVE.**
# Without the grant, the less patient vanish (Stage 903)

This is the benchmark the equal grant is measured against. Set `λ = 1`, so all new units go pro
rata and there is no equal grant. Then the joint path is pure saving.

* `jointStep_noGrant`: with `λ = 1` a date is just the saving step.
* `ratio_identity`: `s_t(j) β_i^t s₀(i) = s_t(i) β_j^t s₀(j)`. The ratio of two shares grows by
  `β_j / β_i` every date.
* `less_patient_vanishes`: if `β_i < β_j` and `s₀(j) > 0`, household `i`'s share goes to zero,
  at least as fast as `(β_i/β_j)^t`.

Stage 904 shows the equal grant stops this.

**Not claimed.** That patience differences are fair or unfair; the model only shows the mechanics.
-/

noncomputable section

open scoped BigOperators
open Finset Filter Topology

namespace NoGrantConcentration

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem jointStep_noGrant (γ : ℝ) (hγ : 0 ≤ γ) (β s : I → ℝ) :
    jointStep γ 1 β s = patienceStep β s := by
  unfold jointStep
  exact issue_one γ _ hγ

theorem ratio_identity (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ) (i j : I) (t : ℕ) :
    jointPath γ 1 β s0 t j * (β i ^ t * s0 i) = jointPath γ 1 β s0 t i * (β j ^ t * s0 j) := by
  induction t with
  | zero => simp only [jointPath, pow_zero, one_mul]; ring
  | succ t ih =>
    show jointStep γ 1 β (jointPath γ 1 β s0 t) j * _ = jointStep γ 1 β (jointPath γ 1 β s0 t) i * _
    rw [jointStep_noGrant γ hγ]
    unfold patienceStep
    rw [pow_succ, pow_succ]
    linear_combination (β j * β i / (∑ k, β k * jointPath γ 1 β s0 t k)) * ih

theorem le_one_of_simplex {s : I → ℝ} (hs : Simplex s) (j : I) : s j ≤ 1 := by
  have := single_le_sum (f := s) (fun k _ => hs.1 k) (mem_univ j)
  rwa [hs.2] at this

theorem share_bound [Nonempty I] (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ) (hβ : ∀ k, 0 < β k)
    (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j) (t : ℕ) :
    jointPath γ 1 β s0 t i ≤ (β i / β j) ^ t * (s0 i / s0 j) := by
  have hpos : 0 < β j ^ t * s0 j := mul_pos (pow_pos (hβ j) t) hj
  have hs := jointPath_simplex γ 1 β s0 hγ zero_le_one le_rfl hβ hs0 t
  rw [div_pow, div_mul_div_comm, le_div_iff₀ hpos, ← ratio_identity γ hγ β s0 i j t]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg (hβ i).le t) (hs0.1 i))
    (le_one_of_simplex hs j)

/-- **Without the grant, a less patient household's share goes to zero.** -/
theorem less_patient_vanishes [Nonempty I] (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ)
    (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j) (hb : β i < β j) :
    Tendsto (fun t => jointPath γ 1 β s0 t i) atTop (𝓝 0) := by
  have hq0 : 0 ≤ β i / β j := div_nonneg (hβ i).le (hβ j).le
  have hq1 : β i / β j < 1 := (div_lt_one (hβ j)).2 hb
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (s0 i / s0 j)
  rw [zero_mul] at h
  exact squeeze_zero (fun t => (jointPath_simplex γ 1 β s0 hγ zero_le_one le_rfl hβ hs0 t).1 i)
    (fun t => share_bound γ hγ β s0 hβ hs0 i j hj t) h

/-- Concrete witness for `less_patient_vanishes`, applied by name at
two households (`Fin 2`), `γ = 1`, patience `1 / 2` for household `0`
and `1` for household `1`, and equal initial shares `1 / 2`: the less
patient household `0`'s share on the no-grant (`lam = 1`) joint path
tends to zero. -/
theorem less_patient_vanishes_witness :
    Tendsto (fun t : ℕ => jointPath 1 1
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 2 else 1)
        (fun _ : Fin 2 => (1 : ℝ) / 2) t 0) atTop (𝓝 0) := by
  have hs0 : Simplex (fun _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ => by norm_num, by
      rw [Fin.sum_univ_two]
      norm_num⟩
  have hβ : ∀ k : Fin 2,
      0 < (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 2 else 1) k := by
    exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hb : (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 2 else 1) 0 <
      (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 2 else 1) 1 := by
    show (if (0 : Fin 2) = 0 then (1 : ℝ) / 2 else 1) <
      if (1 : Fin 2) = 0 then (1 : ℝ) / 2 else 1
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    norm_num
  exact less_patient_vanishes 1 (by norm_num)
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 2 else 1)
    (fun _ : Fin 2 => (1 : ℝ) / 2) hβ hs0 0 1 (by norm_num) hb

/-- NEGATIVE for `less_patient_vanishes`, dropping the single named
hypothesis `hb` (`β i < β j`). The model is the witness model with
equal patience `1 / 2` for both households in place of patience `1`
for household `1`; every other parameter and hypothesis is unchanged,
including `hj`. The conclusion is false: by `ratio_identity` the two
shares stay equal, and since they sum to one household `0`'s share is
`1 / 2` at every date, so it does not tend to zero. -/
theorem less_patient_vanishes_NEGATIVE :
    ¬ Tendsto (fun t : ℕ => jointPath 1 1
        (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun _ : Fin 2 => (1 : ℝ) / 2) t 0) atTop (𝓝 0) := by
  have hs0 : Simplex (fun _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ => by norm_num, by
      rw [Fin.sum_univ_two]
      norm_num⟩
  have hshare : ∀ t : ℕ, jointPath 1 1 (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun _ : Fin 2 => (1 : ℝ) / 2) t 0 = 1 / 2 := by
    intro t
    have hsimplex := jointPath_simplex 1 1 (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun _ : Fin 2 => (1 : ℝ) / 2) (by norm_num) (by norm_num)
      (by norm_num) (fun _ => by norm_num) hs0 t
    have hsum := hsimplex.2
    rw [Fin.sum_univ_two] at hsum
    have hratio := ratio_identity 1 (by norm_num)
      (fun _ : Fin 2 => (1 : ℝ) / 2) (fun _ : Fin 2 => (1 : ℝ) / 2) 0 1 t
    have hpos : (0 : ℝ) < (1 / 2) ^ t * (1 / 2) :=
      mul_pos (pow_pos (by norm_num) t) (by norm_num)
    have hequal : jointPath 1 1 (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun _ : Fin 2 => (1 : ℝ) / 2) t 1 =
        jointPath 1 1 (fun _ : Fin 2 => (1 : ℝ) / 2)
          (fun _ : Fin 2 => (1 : ℝ) / 2) t 0 :=
      mul_right_cancel₀ hpos.ne' hratio
    linarith [hsum]
  intro htendsto
  obtain ⟨t, ht⟩ := (htendsto.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  have ht' : jointPath 1 1 (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun _ : Fin 2 => (1 : ℝ) / 2) t 0 < 1 / 4 := ht
  rw [hshare t] at ht'
  norm_num at ht'

end NoGrantConcentration

end

#print axioms NoGrantConcentration.jointStep_noGrant
#print axioms NoGrantConcentration.ratio_identity
#print axioms NoGrantConcentration.le_one_of_simplex
#print axioms NoGrantConcentration.share_bound
#print axioms NoGrantConcentration.less_patient_vanishes
#print axioms NoGrantConcentration.less_patient_vanishes_witness
#print axioms NoGrantConcentration.less_patient_vanishes_NEGATIVE
