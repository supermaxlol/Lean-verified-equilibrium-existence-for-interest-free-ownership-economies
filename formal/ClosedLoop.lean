/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedJointState
import DepreciationWage

/-!
# Production, wages, saving, ownership and reinvestment in one stationary state (Stage 927)

**Status: PROVED.**

This stage puts the stationary pieces on one statement, with nothing about prices or incomes
supplied from outside. Fix technology `Y = A K^α`, wear `δ ≥ 0` (economically `δ ≤ 1`; see Stage 922), patience `β_i`, and an issuance
rule `(γ, λ)`. Let `i0` be the most patient household.

`closed_loop`: at `K = K*_δ` (Stage 922), with gross return `R = 1 - δ + α A K^(α - 1)` and every
grant equal to the wage share `w(K) / n` (Stage 921),

* every household's plan is optimal under the no-borrowing limit, and the plans hold `K`
  (Stage 908);
* the ownership path built from these saving choices is stationary from date one, from any
  starting distribution in which `i0` holds a positive share; `i0` holds
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` and every other household holds the floor
  `(1 - λ) γ / n / (1 + γ)` (Stages 909 and 910);
* total consumption is output less replacement, `A K^α - δ K` (Stage 923);
* what is not consumed replaces the worn capital exactly: next date's stock
  `(1 - δ) K + (Y - C)` equals `K`.

So production pays the wages, the wages are the grants, the grants and the return set saving,
saving sets ownership, and the output that is not consumed rebuilds the capital stock. Every
part of the loop is derived inside the model at the stationary state.

Wages and issuance are kept apart: wages are paid from output, issuance only allocates ownership
claims, and neither creates resources. The resource identities above hold at the stationary state.

**Not claimed here.** Resource accounting and convergence on paths that start away from this state, ties at the top patience (Stage 919
and Stage 930), and labour supply chosen by households.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ClosedLoop
open ConstrainedEuler StationaryHolder ConstrainedShares VotedOwnership ConstrainedJointState
  WageGrant DepreciationGolden DepreciationWage

theorem closed_loop {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ γ lam : ℝ)
    (β s0 : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ0 : 0 ≤ δ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y : I → ℝ := fun _ => wage α A K / (Fintype.card I : ℝ)
    -- households: optimal plans that hold the capital
    (((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- ownership from those choices
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) ∧
    (∀ i, i ≠ i0 → issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ))) ∧
    -- goods: consumption is output less replacement
    (∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K) ∧
    -- reinvestment: the stock is rebuilt
    (1 - δ) * K + (A * K ^ α - ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i)) = K := by
  intro K R y
  have hK : 0 < K := kstar_d_pos α A (β i0) δ hα hA (hβ i0) hβ1 hδ0
  have hy0 : 0 < wage α A K / (Fintype.card I : ℝ) := share_pos (I := I) α A K hα1 hA hK
  have h0 : β i0 * R = 1 := golden_rule_d α A (β i0) δ hα hα1 hA (hβ i0) hβ1 hδ0
  have hR1 : 1 < R := by
    have := hβ i0
    nlinarith
  have hc : 0 < (R - 1) * K + wage α A K / (Fintype.card I : ℝ) := by
    have := mul_pos (sub_pos.2 hR1) hK
    linarith
  have hres : ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K :=
    resources_d α A δ K i0 hK
  refine ⟨constrained_joint_state β R y i0 K γ lam s0 hβ hβ1 h0
    (fun i => others_d α A (β i0) δ (β i) hα hα1 hA (hβ i0) hβ1 hδ0 (htop i))
    (fun _ => hy0) hK hc hγ hl0 hl1 hs0 hi0, hres, ?_⟩
  rw [hres]
  ring


/-- Backfill witness (Stage 927): `closed_loop` at `α = 1 / 2`, `A = 1`,
`δ = 0`, `γ = 1`, `lam = 1 / 2`, two households both with patience
`1 / 2`, holder `0`, starting shares `![1, 0]`: the full stationary
statement (optimal plans, stationary ownership, goods, reinvestment). -/
theorem witness_closed_loop :
    let K := kstar_d (1 / 2) 1 ((fun _ : Fin 2 => (1 / 2 : ℝ)) 0) 0
    let R := rgross (1 / 2) 1 0 K
    let y : Fin 2 → ℝ := fun _ => wage (1 / 2) 1 K / (Fintype.card (Fin 2) : ℝ)
    (((∑ i : Fin 2, (if i = 0 then K else 0) = K) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), ((fun _ : Fin 2 => (1 / 2 : ℝ)) i) ^ t *
          Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), ((fun _ : Fin 2 => (1 / 2 : ℝ)) i) ^ t *
          Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y 0) (fun _ => y 0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        ((fun _ : Fin 2 => (1 / 2 : ℝ)) 0) ^ t *
          Real.log (cons R (R * K + y 0) (fun _ => y 0) a t)) atTop (𝓝 U) →
      U ≤ (1 - ((fun _ : Fin 2 => (1 / 2 : ℝ)) 0))⁻¹ *
        Real.log ((R - 1) * K + y 0))) ∧
    (∀ t, pathK 1 (1 / 2) (fun _ => kappa R K y 0) ![1, 0] (t + 1) =
      issue 1 (1 / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) ∧
    issue 1 (1 / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 0 =
      ((1 + (1 / 2) * 1) + (1 - (1 / 2)) * 1 / (Fintype.card (Fin 2) : ℝ)) / (1 + 1) ∧
    (∀ i : Fin 2, i ≠ 0 →
      issue 1 (1 / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) i =
        (1 - (1 / 2)) * 1 / (Fintype.card (Fin 2) : ℝ) / (1 + 1))) ∧
    (∑ i : Fin 2, ((if i = 0 then (R - 1) * K else 0) + y i) =
      1 * K ^ (1 / 2 : ℝ) - 0 * K) ∧
    (1 - 0) * K + (1 * K ^ (1 / 2 : ℝ) -
      ∑ i : Fin 2, ((if i = 0 then (R - 1) * K else 0) + y i)) = K := by
  refine closed_loop (1 / 2) 1 0 1 (1 / 2) (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 0] 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  · intro i
    show (0 : ℝ) < 1 / 2
    norm_num
  · intro i
    show (1 / 2 : ℝ) ≤ 1 / 2
    norm_num
  · refine ⟨fun i => ?_, by norm_num [Fin.sum_univ_two]⟩
    fin_cases i
    · norm_num
    · norm_num

/-- Backfill NEGATIVE (Stage 927): dropping the named hypothesis `hi0`
(`0 < s0 i0`) in the same model breaks the ownership part of
`closed_loop`: with starting shares `![0, 1]` the holder starts with
nothing, saving is concentrated on a zero share, and after one date the
holder has only the grant part `1 / 8`, not the stationary `7 / 8`. -/
theorem closed_loop_NEGATIVE :
    ¬ (pathK 1 (1 / 2)
        (fun _ : ℕ => kappa (rgross (1 / 2) 1 0 (kstar_d (1 / 2) 1 (1 / 2) 0))
          (kstar_d (1 / 2) 1 (1 / 2) 0)
          (fun _ : Fin 2 => wage (1 / 2) 1 (kstar_d (1 / 2) 1 (1 / 2) 0) /
            (Fintype.card (Fin 2) : ℝ)) 0)
        ![0, 1] (0 + 1) =
      issue 1 (1 / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) := by
  intro h
  have h0 := congrFun h 0
  rw [pathK_succ] at h0
  simp only [pathK, issue, saveStep, kappa, Fin.sum_univ_two, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

end ClosedLoop

#print axioms ClosedLoop.closed_loop
#print axioms ClosedLoop.witness_closed_loop
#print axioms ClosedLoop.closed_loop_NEGATIVE
