/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import WageGrant
import DepreciationGolden

/-!
# Wages, holdings and resources with depreciation (Stage 923)

**Status: PROVED.**

Stage 921 closed the no-borrowing stationary state with wage grants and no depreciation. Stage
922 found the capital stock `K*_δ` when a fraction `δ ≥ 0` (economically `δ ≤ 1`) wears out each date. This stage joins
them.

* `resources_d`: with the holder consuming `(R - 1) K` plus its wage share and every other
  household consuming its wage share, total consumption is `A K^α - δ K`. That is output less the
  capital needed to replace wear, so the stock stays at `K`.
* `stationary_d`: at `K*_δ` with `R = 1 - δ + α A K*_δ^(α - 1)` and each grant equal to the wage
  share, the most patient household holding `K*_δ` is optimal for it, every other household's
  best plan is to live on its wage, and capital clears.

So depreciation changes the size of the stock and what is left to consume. It does not change who
holds capital or how the others live.

**Not claimed here.** Paths away from the stationary state.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace DepreciationWage
open ConstrainedEuler StationaryHolder ModifiedGoldenRule WageGrant DepreciationGolden

/-- **Consumption is output less replacement of worn capital.** -/
theorem resources_d {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ K : ℝ)
    (i0 : I) (hK : 0 < K) :
    ∑ i, ((if i = i0 then (rgross α A δ K - 1) * K else 0) +
        wage α A K / (Fintype.card I : ℝ)) = A * K ^ α - δ * K := by
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_add_distrib, sum_ite_eq' univ i0]
  simp only [mem_univ, ite_true]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  have := euler_exhaust α A K hK
  unfold rgross
  linear_combination this

/-- **The stationary state with wage grants and depreciation.** -/
theorem stationary_d {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ : ℝ)
    (β : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ0 : 0 ≤ δ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y := wage α A K / (Fintype.card I : ℝ)
    (∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R y (fun _ => y) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R y (fun _ => y) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log y) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y) (fun _ => y) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y) (fun _ => y) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y)) := by
  intro K R y
  have hK : 0 < K := kstar_d_pos α A (β i0) δ hα hA (hβ i0) hβ1 hδ0
  have hy : 0 < y := share_pos (I := I) α A K hα1 hA hK
  have h0 : β i0 * R = 1 := golden_rule_d α A (β i0) δ hα hα1 hA (hβ i0) hβ1 hδ0
  have hR1 : 1 < R := by
    have := hβ i0
    nlinarith
  have hc : 0 < (R - 1) * K + y := by
    have := mul_pos (sub_pos.2 hR1) hK
    linarith
  exact stationary_ownership β R (fun _ => y) i0 K hβ hβ1 h0
    (fun i => others_d α A (β i0) δ (β i) hα hα1 hA (hβ i0) hβ1 hδ0 (htop i))
    (fun _ => hy) hK.le hc

/-- Concrete witness for `stationary_d`, applied by name at `I = Fin 2`,
`α = 1 / 2`, `A = 1`, `δ = 0`, `β = fun _ => 1 / 2`, `i0 = 0`. -/
theorem stationary_d_witness :
    let K := kstar_d (1 / 2) 1 ((fun _ : Fin 2 => (1 / 2 : ℝ)) 0) 0
    let R := rgross (1 / 2) 1 0 K
    let y := wage (1 / 2) 1 K / (Fintype.card (Fin 2) : ℝ)
    (∑ i : Fin 2, (if i = 0 then K else 0) = K) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R y (fun _ => y) a t) → ∀ T,
      ∑ t ∈ range (T + 1), (fun _ : Fin 2 => (1 / 2 : ℝ)) i ^ t *
          Real.log (cons R y (fun _ => y) a t) ≤
        ∑ t ∈ range (T + 1), (fun _ : Fin 2 => (1 / 2 : ℝ)) i ^ t *
          Real.log y) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y) (fun _ => y) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 ^ t *
          Real.log (cons R (R * K + y) (fun _ => y) a t)) atTop (𝓝 U) →
      U ≤ (1 - (fun _ : Fin 2 => (1 / 2 : ℝ)) 0)⁻¹ *
        Real.log ((R - 1) * K + y)) :=
  stationary_d (1 / 2) 1 0 (fun _ : Fin 2 => (1 / 2 : ℝ)) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (by norm_num) (fun _ => le_refl _)

/-- NEGATIVE for `stationary_d`, dropping the single named hypothesis
`htop` (`∀ i, β i ≤ β i0`) in the same model with
`β = fun i => if i = 0 then 1 / 2 else 1`, so household `1` has
`β 1 = 1 > 1 / 2 = β 0` while `hα`, `hα1`, `hA`, `hδ0`, `hβ` and `hβ1`
still hold. Here `R = 2` (from `golden_rule_d`) and the wage share `y`
is positive; household `1` saving `y / 4` at date `0` and nothing after
consumes `3 * y / 4` then `3 * y / 2`, whose log utility to date `1`
exceeds living on the wage, since `(3 * y / 4) * (3 * y / 2) =
9 * y ^ 2 / 8 > y ^ 2`. So the second conjunct of `stationary_d` fails
for `i = 1`. -/
theorem stationary_d_NEGATIVE :
    let R := rgross (1 / 2) 1 0 (kstar_d (1 / 2) 1 (1 / 2) 0)
    let y := wage (1 / 2) 1 (kstar_d (1 / 2) 1 (1 / 2) 0) /
      (Fintype.card (Fin 2) : ℝ)
    ¬ ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R y (fun _ => y) a t) → ∀ T,
      ∑ t ∈ range (T + 1), (1 : ℝ) ^ t *
          Real.log (cons R y (fun _ => y) a t) ≤
        ∑ t ∈ range (T + 1), (1 : ℝ) ^ t * Real.log y := by
  intro R y h
  have hK : 0 < kstar_d (1 / 2) 1 (1 / 2) 0 :=
    kstar_d_pos (1 / 2) 1 (1 / 2) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hy : 0 < y :=
    share_pos (I := Fin 2) (1 / 2) 1 _ (by norm_num) (by norm_num) hK
  have hg : (1 / 2 : ℝ) * R = 1 :=
    golden_rule_d (1 / 2) 1 (1 / 2) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : R = 2 := by linarith
  have ha : ∀ t : ℕ, 0 ≤ (fun t : ℕ => if t = 0 then y / 4 else 0) t := by
    intro t
    show 0 ≤ if t = 0 then y / 4 else 0
    split
    · linarith
    · norm_num
  have hca : ∀ t : ℕ, 0 < cons R y (fun _ => y)
      (fun t : ℕ => if t = 0 then y / 4 else 0) t := by
    intro t
    cases t with
    | zero =>
      rw [cons_zero]
      show 0 < y - y / 4
      linarith
    | succ s =>
      rw [cons_succ, hR]
      show 0 < 2 * (if s = 0 then y / 4 else 0) + y -
        (if s + 1 = 0 then y / 4 else 0)
      rw [ite_eq_right (Nat.succ_ne_zero s)]
      split
      · linarith
      · linarith
  have hle := h (fun t : ℕ => if t = 0 then y / 4 else 0) ha hca 1
  have hc0 : cons R y (fun _ => y)
      (fun t : ℕ => if t = 0 then y / 4 else 0) 0 = 3 * y / 4 := by
    rw [cons_zero]
    show y - y / 4 = 3 * y / 4
    ring
  have hc1 : cons R y (fun _ => y)
      (fun t : ℕ => if t = 0 then y / 4 else 0) 1 = 3 * y / 2 := by
    show cons R y (fun _ => y)
      (fun t : ℕ => if t = 0 then y / 4 else 0) (0 + 1) = 3 * y / 2
    rw [cons_succ, hR]
    show 2 * (y / 4) + y - 0 = 3 * y / 2
    ring
  have hL : (∑ t ∈ range (1 + 1), (1 : ℝ) ^ t *
        Real.log (cons R y (fun _ => y)
          (fun t : ℕ => if t = 0 then y / 4 else 0) t)) =
      Real.log (3 * y / 4) + Real.log (3 * y / 2) := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
  have hRhs : (∑ t ∈ range (1 + 1), (1 : ℝ) ^ t * Real.log y) =
      2 * Real.log y := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hL, hRhs] at hle
  have hprod : Real.log (3 * y / 4) + Real.log (3 * y / 2) =
      Real.log (9 * y ^ 2 / 8) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hgt : Real.log (y ^ 2) < Real.log (9 * y ^ 2 / 8) :=
    Real.log_lt_log (by positivity) (by nlinarith [pow_pos hy 2])
  have hlogy : Real.log (y ^ 2) = 2 * Real.log y := by
    rw [Real.log_pow]
    push_cast
    ring
  linarith

end DepreciationWage

#print axioms DepreciationWage.resources_d
#print axioms DepreciationWage.stationary_d
#print axioms DepreciationWage.stationary_d_witness
#print axioms DepreciationWage.stationary_d_NEGATIVE
