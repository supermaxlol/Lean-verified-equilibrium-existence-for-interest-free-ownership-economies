/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ClosedLoop
import LabourIssuance

/-!
# The closed loop with unequal labour (Stage 944)

**Status: PROVED.**

Stage 927 closed the loop with equal labour. This stage allows any positive labour weights `ℓ`
summing to one. Household `i` is paid the wage `ℓ i · (1 - α) A K^α`.

`closed_loop_labour` states, at the depreciation-adjusted stationary stock `K = K*_δ`:

* every household's plan is optimal under no borrowing, and the most patient holds the capital;
* the ownership path from those choices, under equal issuance and under labour-weighted issuance;
* under labour-weighted issuance a non-saver's share is `(1 - λ) γ ℓ i / (1 + γ)`, so it is
  proportional to its wage;
* consumption is output less replacement, `C = Y - δ K`;
* reinvestment rebuilds the stock, `(1 - δ) K + (Y - C) = K`.

Wages pay labour. Issuance only allocates ownership. The two stay separate: the labour weights
enter issuance only as weights.

**Not claimed here.** Labour is still given, not chosen. The statement is at the stationary state;
the date-by-date accounting off it is Stage 943.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ClosedLoopLabour
open ConstrainedEuler StationaryHolder ConstrainedShares VotedOwnership ConstrainedJointState
  ModifiedGoldenRule WageGrant DepreciationGolden LabourIssuance

theorem resources_labour {I : Type*} [Fintype I] [DecidableEq I] (α A δ K : ℝ) (ℓ : I → ℝ)
    (i0 : I) (hK : 0 < K) (hsum : ∑ i, ℓ i = 1) :
    ∑ i, ((if i = i0 then (rgross α A δ K - 1) * K else 0) + ℓ i * wage α A K) =
      A * K ^ α - δ * K := by
  rw [sum_add_distrib, sum_ite_eq' univ i0]
  simp only [mem_univ, ite_true]
  rw [← sum_mul, hsum, one_mul]
  have := euler_exhaust α A K hK
  unfold rgross
  linear_combination this

theorem closed_loop_labour {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (α A δ γ lam : ℝ) (β ℓ s0 : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hδ0 : 0 ≤ δ) (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0)
    (hℓ : ∀ i, 0 < ℓ i) (hsum : ∑ i, ℓ i = 1)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y : I → ℝ := fun i => ℓ i * wage α A K
    -- households: optimal plans that hold the capital
    ((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- ownership from those choices, equal issuance
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    -- ownership from those choices, labour-weighted issuance
    (∀ t, pathL γ lam ℓ (kappa R K y i0) s0 (t + 1) =
      issueL γ lam ℓ (fun i => if i = i0 then 1 else 0)) ∧
    (∀ i, i ≠ i0 → issueL γ lam ℓ (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ * ℓ i / (1 + γ)) ∧
    -- goods: consumption is output less replacement
    (∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K) ∧
    -- reinvestment: the stock is rebuilt
    (1 - δ) * K + (A * K ^ α - ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i)) = K := by
  intro K R y
  have hK : 0 < K := kstar_d_pos α A (β i0) δ hα hA (hβ i0) hβ1 hδ0
  have hw : 0 < wage α A K := wage_pos α A K hα1 hA hK
  have hy : ∀ i, 0 < y i := fun i => mul_pos (hℓ i) hw
  have h0 : β i0 * R = 1 := golden_rule_d α A (β i0) δ hα hα1 hA (hβ i0) hβ1 hδ0
  have hR1 : 1 < R := by
    have := hβ i0
    nlinarith
  have hc : 0 < (R - 1) * K + y i0 := by
    have := mul_pos (sub_pos.2 hR1) hK
    have := hy i0
    linarith
  have hW : 0 < R * K + y i0 := by
    have := hy i0
    have := mul_pos (by linarith : (0 : ℝ) < R) hK
    linarith
  have hres : ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K :=
    resources_labour α A δ K ℓ i0 hK hsum
  have hJ := constrained_joint_state β R y i0 K γ lam s0 hβ hβ1 h0
    (fun i => others_d α A (β i0) δ (β i) hα hα1 hA (hβ i0) hβ1 hδ0 (htop i)) hy hK hc hγ hl0
    hl1 hs0 hi0
  have hsave : 0 < kappa R K y i0 i0 := by
    unfold kappa
    simp only [ite_true]
    exact div_pos hK hW
  have hk0 : ∀ i, i ≠ i0 → kappa R K y i0 i = 0 := fun i h => by
    unfold kappa
    simp [h]
  refine ⟨hJ.1, hJ.2.1, fun t => labour_single_saver γ lam ℓ (kappa R K y i0) s0 i0 hγ hl0 hl1
    (fun i => (hℓ i).le) hsave hk0 hi0 t, (labour_shares γ lam ℓ i0).2, hres, ?_⟩
  rw [hres]
  ring

/-- Concrete witness for `closed_loop_labour`, applied by name at
`α = 1 / 2`, `A = 1`, `δ = 0`, `γ = 1`, `lam = 0`, two households with
`β = ℓ = s0 = fun _ => 1 / 2` and holder `i0 = 0`; the statement is the
goods-resources component of the headline conclusion. -/
theorem closed_loop_labour_witness :
    let K := kstar_d (1 / 2 : ℝ) 1 (1 / 2) 0
    let R := rgross (1 / 2 : ℝ) 1 0 K
    let y : Fin 2 → ℝ := fun _i => (1 / 2 : ℝ) * wage (1 / 2) 1 K
    ∑ i, ((if i = 0 then (R - 1) * K else 0) + y i) =
      1 * K ^ (1 / 2 : ℝ) - 0 * K :=
  (closed_loop_labour (I := Fin 2) (1 / 2) 1 0 1 0 (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 2 => by norm_num) (by norm_num)
    (fun _ : Fin 2 => le_refl (1 / 2 : ℝ))
    (fun _ : Fin 2 => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ : Fin 2 => by norm_num, by norm_num [Fin.sum_univ_two]⟩
    (by norm_num)).2.2.2.2.1

/-- NEGATIVE for `closed_loop_labour`, dropping the single named hypothesis
`hsum` (`∑ i, ℓ i = 1`) in the same model with `ℓ = fun _ => 1`, so the
labour weights sum to `2`; the other hypotheses still hold. The
goods-resources component then fails: total income exceeds output less
replacement by the positive wage, so the full headline conclusion fails. -/
theorem closed_loop_labour_NEGATIVE :
    ¬ (let K := kstar_d (1 / 2 : ℝ) 1 (1 / 2) 0
       let R := rgross (1 / 2 : ℝ) 1 0 K
       let y : Fin 2 → ℝ := fun _i => (1 : ℝ) * wage (1 / 2) 1 K
       ∑ i, ((if i = 0 then (R - 1) * K else 0) + y i) =
         1 * K ^ (1 / 2 : ℝ) - 0 * K) := by
  intro h
  have hK : 0 < kstar_d (1 / 2 : ℝ) 1 (1 / 2) 0 :=
    kstar_d_pos (1 / 2) 1 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hw : 0 < wage (1 / 2 : ℝ) 1 (kstar_d (1 / 2 : ℝ) 1 (1 / 2) 0) :=
    wage_pos (1 / 2) 1 _ (by norm_num) (by norm_num) hK
  have hhalf := resources_labour (I := Fin 2) (1 / 2) 1 0
    (kstar_d (1 / 2 : ℝ) 1 (1 / 2) 0) (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 hK
    (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at h hhalf
  linarith

end ClosedLoopLabour

#print axioms ClosedLoopLabour.resources_labour
#print axioms ClosedLoopLabour.closed_loop_labour
#print axioms ClosedLoopLabour.closed_loop_labour_witness
#print axioms ClosedLoopLabour.closed_loop_labour_NEGATIVE
