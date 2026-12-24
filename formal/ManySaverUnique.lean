/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: the stationary split is unique (Stage 969)

**Status: PROVED.**

Setting of Stage 967.

* `F_anti`: where every `den_i(M)` is positive, `F` strictly falls as the saving mass rises.
* `F_one`: at a stationary split `s` with mass `M = ∑ κ_j s_j`, `F(M) = 1`.
* `unique`: two stationary splits on the simplex are equal.

With Stage 968 this gives exactly one stationary ownership split for any number of savers with
any positive saving fractions.

**Not claimed here.** That paths converge to it from every start (proved only for two savers,
Stage 964).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverUnique
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I] [Nonempty I]

theorem F_anti (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (M M' : ℝ) (hM : 0 < M) (hMM : M < M')
    (hd : ∀ i, 0 < den γ lam κ M i) : F γ lam κ M' < F γ lam κ M := by
  have hc := cc_pos (I := I) γ lam hγ hl1
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  unfold F
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  have hd' : den γ lam κ M i < den γ lam κ M' i := by
    unfold den
    have : (1 + lam * γ) * κ i / M' < (1 + lam * γ) * κ i / M := by
      rw [div_lt_div_iff₀ (hM.trans hMM) hM]
      exact mul_lt_mul_of_pos_left hMM (mul_pos ha (hκ i))
    linarith
  unfold share
  rw [div_lt_div_iff₀ ((hd i).trans hd') (hd i)]
  exact mul_lt_mul_of_pos_left hd' hc

theorem F_one (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (hs : Simplex s) (hfix : stepK γ lam κ s = s) :
    F γ lam κ (∑ j, κ j * s j) = 1 := by
  calc F γ lam κ (∑ j, κ j * s j) = ∑ i, s i :=
        sum_congr rfl (fun i _ => (fixed_form γ lam κ s hγ hl1 hκ hs hfix i).2.symm)
    _ = 1 := hs.2

theorem unique (γ lam : ℝ) (κ s s' : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hs' : Simplex s')
    (hf : stepK γ lam κ s = s) (hf' : stepK γ lam κ s' = s') : s = s' := by
  have hM := mass_pos κ s hκ hs
  have hM' := mass_pos κ s' hκ hs'
  have h1 := F_one γ lam κ s hγ hl1 hκ hs hf
  have h2 := F_one γ lam κ s' hγ hl1 hκ hs' hf'
  have heq : ∑ j, κ j * s j = ∑ j, κ j * s' j := by
    rcases lt_trichotomy (∑ j, κ j * s j) (∑ j, κ j * s' j) with h | h | h
    · have := F_anti γ lam κ hγ hl0 hl1 hκ _ _ hM h
        (fun i => (fixed_form γ lam κ s hγ hl1 hκ hs hf i).1)
      linarith
    · exact h
    · have := F_anti γ lam κ hγ hl0 hl1 hκ _ _ hM' h
        (fun i => (fixed_form γ lam κ s' hγ hl1 hκ hs' hf' i).1)
      linarith
  funext i
  rw [(fixed_form γ lam κ s hγ hl1 hκ hs hf i).2, (fixed_form γ lam κ s' hγ hl1 hκ hs' hf' i).2,
    heq]

/-- Concrete witness. Two savers with saving fractions `5 / 8` and `1 / 4`,
issuance growth `γ = 1` and equal-sharing weight `λ = 0`: the split
`![2 / 3, 1 / 3]` is stationary on the simplex, and by `unique` every
stationary split on the simplex equals it. -/
theorem unique_witness :
    ∀ s' : Fin 2 → ℝ, Simplex s' → stepK 1 0 ![5 / 8, 1 / 4] s' = s' →
      s' = ![2 / 3, 1 / 3] := by
  have hκ : ∀ i : Fin 2, (0 : ℝ) < ![(5 : ℝ) / 8, 1 / 4] i := fun i => by
    fin_cases i <;> norm_num
  have hs : Simplex ![2 / 3, 1 / 3] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : stepK 1 0 ![5 / 8, 1 / 4] ![2 / 3, 1 / 3] = ![2 / 3, 1 / 3] := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  intro s' hs' hf'
  exact unique 1 0 ![(5 : ℝ) / 8, 1 / 4] s' ![(2 : ℝ) / 3, 1 / 3] (by norm_num) (by norm_num)
    (by norm_num) hκ hs' hs hf' hfix

/-- NEGATIVE. Drop the named hypothesis `hl1` (`lam < 1`). At the same
saving fractions and issuance growth, but with `lam = 1` so no part of
issuance is shared equally, both `![1, 0]` and `![0, 1]` are stationary
splits on the simplex, so uniqueness fails. -/
theorem unique_NEGATIVE :
    ¬ ∀ s s' : Fin 2 → ℝ, Simplex s → Simplex s' →
      stepK 1 1 ![5 / 8, 1 / 4] s = s → stepK 1 1 ![5 / 8, 1 / 4] s' = s' →
      s = s' := by
  intro h
  have hs1 : Simplex ![1, 0] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hs2 : Simplex ![0, 1] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hf1 : stepK 1 1 ![5 / 8, 1 / 4] ![1, 0] = ![1, 0] := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  have hf2 : stepK 1 1 ![5 / 8, 1 / 4] ![0, 1] = ![0, 1] := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  have h01 := congrFun (h ![1, 0] ![0, 1] hs1 hs2 hf1 hf2) 0
  simp only [Matrix.cons_val_zero] at h01
  norm_num at h01

end ManySaverUnique

#print axioms ManySaverUnique.F_anti
#print axioms ManySaverUnique.F_one
#print axioms ManySaverUnique.unique
#print axioms ManySaverUnique.unique_witness
#print axioms ManySaverUnique.unique_NEGATIVE
