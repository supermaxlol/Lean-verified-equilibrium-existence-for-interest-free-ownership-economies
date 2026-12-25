/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder
import ModifiedGoldenRule

/-!

**Status: PROVED.**
# The no-borrowing stationary state with the return from production (Stage 917)

Stage 908 built the stationary state for a given return `R`. Stage 916 derived `R` from
production. This stage joins them.

Let household `i0` be the most patient, with `β_{i0} < 1`. Set capital to
`K* = kstar α A β_{i0}` and the return to `R* = 1 + α A K*^(α - 1)`.

* `rstar_patient`: `β_{i0} R* = 1`.
* `rstar_others`: every other household has `β_i R* ≤ 1`.
* `production_stationary`: all of Stage 908 holds at `(R*, K*)`. Capital clears, the most
  patient household's stationary plan is optimal, and every other household's best plan is to
  consume its grant.

So the stationary ownership pattern under no borrowing is derived with the return set by
the technology, not assumed.

**Not claimed here.** That grants equal any wage from production; ties in top patience;
convergence from other starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ProductionHolder
open ConstrainedEuler StationaryHolder ModifiedGoldenRule

def rstar (α A b : ℝ) : ℝ := 1 + mpk α A (kstar α A b)

theorem rstar_patient (α A b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) : b * rstar α A b = 1 :=
  golden_rule α A b hα hα1 hA hb hb1

theorem rstar_pos (α A b : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) :
    0 < rstar α A b := by
  have := mpk_pos α A (kstar α A b) hα hA (kstar_pos α A b hα hA hb hb1)
  unfold rstar; linarith

theorem rstar_others (α A b β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) (hle : β ≤ b) : β * rstar α A b ≤ 1 := by
  have hR := rstar_pos α A b hα hA hb hb1
  have := rstar_patient α A b hα hα1 hA hb hb1
  nlinarith

/-- **Stage 908's stationary state, with the return set by production.** -/
theorem production_stationary {I : Type*} [Fintype I] [DecidableEq I] (α A : ℝ) (β : I → ℝ)
    (y : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : ∀ i, 0 < β i)
    (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) (hy : ∀ i, 0 < y i) :
    (∑ i, (if i = i0 then kstar α A (β i0) else 0) = kstar α A (β i0)) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons (rstar α A (β i0)) (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t *
          Real.log (cons (rstar α A (β i0)) (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons (rstar α A (β i0))
        (rstar α A (β i0) * kstar α A (β i0) + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T, β i0 ^ t * Real.log (cons (rstar α A (β i0))
        (rstar α A (β i0) * kstar α A (β i0) + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ *
        Real.log ((rstar α A (β i0) - 1) * kstar α A (β i0) + y i0)) := by
  have hK := kstar_pos α A (β i0) hα hA (hβ i0) hβ1
  have hm := mpk_pos α A (kstar α A (β i0)) hα hA hK
  have hc : 0 < (rstar α A (β i0) - 1) * kstar α A (β i0) + y i0 := by
    unfold rstar
    have := mul_pos hm hK
    have := hy i0
    nlinarith
  exact stationary_ownership β (rstar α A (β i0)) y i0 (kstar α A (β i0)) hβ hβ1
    (rstar_patient α A (β i0) hα hα1 hA (hβ i0) hβ1)
    (fun i => rstar_others α A (β i0) (β i) hα hα1 hA (hβ i0) hβ1 (htop i)) hy hK.le hc

/-- Concrete witness for `production_stationary`, applied by name at two
households (`Fin 2`), `α = 1 / 2`, `A = 2`, patience `![1 / 2, 1 / 4]`
(household `0` most patient), grants `fun _ => 1` and `i0 = 0`: capital
clears at `kstar (1 / 2) 2 (1 / 2)`, household `1` optimally consumes
its grant, and household `0`'s stationary plan bounds every feasible
plan. -/
theorem production_stationary_witness :
    (∑ i : Fin 2, (if i = 0 then kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) else 0) = kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0)) ∧
    (∀ (i : Fin 2), i ≠ 0 → ∀ a : ℕ → ℝ, (∀ (t : ℕ), 0 ≤ a t) →
      (∀ (t : ℕ), 0 < cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0)) ((fun _ : Fin 2 => (1 : ℝ)) i) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) i) a t) → ∀ (T : ℕ),
      ∑ t ∈ range (T + 1), (![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) i ^ t *
          Real.log (cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0)) ((fun _ : Fin 2 => (1 : ℝ)) i) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) i) a t) ≤
        ∑ t ∈ range (T + 1), (![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) i ^ t * Real.log ((fun _ : Fin 2 => (1 : ℝ)) i)) ∧
    (∀ a : ℕ → ℝ, (∀ (t : ℕ), 0 ≤ a t) →
      (∀ (t : ℕ), 0 < cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0))
        (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 0) a t) → ∀ (U : ℝ),
      Tendsto (fun T : ℕ => ∑ t ∈ range T, (![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0 ^ t * Real.log (cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0))
        (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 0) a t)) atTop (𝓝 U) →
      U ≤ (1 - (![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0)⁻¹ *
        Real.log ((rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) - 1) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0)) :=
  production_stationary (1 / 2) 2 (![(1 / 2 : ℝ), 1 / 4] : Fin 2 → ℝ) (fun _ : Fin 2 => (1 : ℝ)) 0
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun _ => by norm_num)

/-- NEGATIVE for `production_stationary`, dropping the single named
hypothesis `htop` (`∀ i, β i ≤ β i0`) in the same model with patience
`![1 / 2, 3 / 4]` in place of `![1 / 2, 1 / 4]`, so household `1` is
more patient than the designated holder `0`; `hα`, `hα1`, `hA`, `hβ`,
`hβ1` and `hy` still hold. Here `rstar (1 / 2) 2 (1 / 2) = 2`, and
household `1`, saving `1 / 4` at date `0` only, consumes `3 / 4` then
`3 / 2` and beats consuming its grant `1` at both dates, so the
non-holder optimality component, and hence the conclusion, fails. -/
theorem production_stationary_NEGATIVE :
    ¬ ((∑ i : Fin 2, (if i = 0 then kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) else 0) = kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0)) ∧
    (∀ (i : Fin 2), i ≠ 0 → ∀ a : ℕ → ℝ, (∀ (t : ℕ), 0 ≤ a t) →
      (∀ (t : ℕ), 0 < cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0)) ((fun _ : Fin 2 => (1 : ℝ)) i) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) i) a t) → ∀ (T : ℕ),
      ∑ t ∈ range (T + 1), (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) i ^ t *
          Real.log (cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0)) ((fun _ : Fin 2 => (1 : ℝ)) i) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) i) a t) ≤
        ∑ t ∈ range (T + 1), (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) i ^ t * Real.log ((fun _ : Fin 2 => (1 : ℝ)) i)) ∧
    (∀ a : ℕ → ℝ, (∀ (t : ℕ), 0 ≤ a t) →
      (∀ (t : ℕ), 0 < cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
        (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 0) a t) → ∀ (U : ℝ),
      Tendsto (fun T : ℕ => ∑ t ∈ range T, (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0 ^ t * Real.log (cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
        (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 0) a t)) atTop (𝓝 U) →
      U ≤ (1 - (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0)⁻¹ *
        Real.log ((rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) - 1) * kstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) + (fun _ : Fin 2 => (1 : ℝ)) 0))) := by
  have hb0 : (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0 = 1 / 2 := by norm_num
  have hk : kstar (1 / 2 : ℝ) 2 (1 / 2) = 1 := by
    unfold kstar
    rw [show ((1 / 2 : ℝ) * 2 * (1 / 2) / (1 - 1 / 2)) = 1 by norm_num]
    exact Real.one_rpow _
  have hr : rstar (1 / 2 : ℝ) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0) = 2 := by
    rw [hb0]
    unfold rstar
    rw [hk]
    norm_num [mpk]
  intro h
  obtain ⟨-, hothers, -⟩ := h
  have ha : ∀ (t : ℕ), 0 ≤ (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t :=
    fun t => by by_cases ht : t = 0 <;> simp [ht]
  have ha_le : ∀ (t : ℕ), (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t ≤ 1 / 4 :=
    fun t => by by_cases ht : t = 0 <;> simp [ht]
  have hca : ∀ (t : ℕ), 0 < cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
      ((fun _ : Fin 2 => (1 : ℝ)) 1) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t := by
    intro t
    cases t with
    | zero => rw [cons_zero]; norm_num
    | succ t =>
      rw [cons_succ, hr]
      have h1 := ha t
      have h2 := ha_le (t + 1)
      show 0 < 2 * (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t + 1 -
        (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) (t + 1)
      linarith
  have hle := hothers 1 (by norm_num)
    (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) ha hca 1
  have hc0 : cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
      ((fun _ : Fin 2 => (1 : ℝ)) 1) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 0 = 3 / 4 := by
    rw [cons_zero]; norm_num
  have hc1 : cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
      ((fun _ : Fin 2 => (1 : ℝ)) 1) (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 1 = 3 / 2 := by
    rw [hr]
    have hsucc := cons_succ (2 : ℝ) ((fun _ : Fin 2 => (1 : ℝ)) 1)
      (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 0
    norm_num at hsucc
    exact hsucc
  have hb1 : (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 1 = 3 / 4 := by norm_num
  have hL : (∑ t ∈ range (1 + 1), (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 1 ^ t *
        Real.log (cons (rstar (1 / 2) 2 ((![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 0))
          ((fun _ : Fin 2 => (1 : ℝ)) 1)
          (fun _ => (fun _ : Fin 2 => (1 : ℝ)) 1)
          (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t)) =
      Real.log (3 / 4) + (3 / 4) * Real.log (3 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hb1, hc0, hc1, pow_zero, pow_one, one_mul]
  have hR : (∑ t ∈ range (1 + 1), (![(1 / 2 : ℝ), 3 / 4] : Fin 2 → ℝ) 1 ^ t *
        Real.log ((fun _ : Fin 2 => (1 : ℝ)) 1)) = 0 := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, Real.log_one]
  rw [hL, hR] at hle
  have key : 0 < Real.log (3 / 4 : ℝ) + (3 / 4) * Real.log (3 / 2) := by
    have e : 4 * (Real.log (3 / 4 : ℝ) + (3 / 4) * Real.log (3 / 2)) =
        Real.log (2187 / 2048 : ℝ) := by
      have h1 : (4 : ℝ) * Real.log (3 / 4 : ℝ) = Real.log ((3 / 4 : ℝ) ^ 4) := by
        rw [Real.log_pow]
        push_cast
        ring
      have h2 : (3 : ℝ) * Real.log (3 / 2 : ℝ) = Real.log ((3 / 2 : ℝ) ^ 3) := by
        rw [Real.log_pow]
        push_cast
        ring
      calc 4 * (Real.log (3 / 4 : ℝ) + (3 / 4) * Real.log (3 / 2))
          = Real.log ((3 / 4 : ℝ) ^ 4) + Real.log ((3 / 2 : ℝ) ^ 3) := by
            rw [← h1, ← h2]
            ring
        _ = Real.log (2187 / 2048 : ℝ) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]
            norm_num
    have hpos : 0 < Real.log (2187 / 2048 : ℝ) := Real.log_pos (by norm_num)
    linarith
  linarith

end ProductionHolder

#print axioms ProductionHolder.rstar_patient
#print axioms ProductionHolder.rstar_pos
#print axioms ProductionHolder.rstar_others
#print axioms ProductionHolder.production_stationary
#print axioms ProductionHolder.production_stationary_witness
#print axioms ProductionHolder.production_stationary_NEGATIVE
