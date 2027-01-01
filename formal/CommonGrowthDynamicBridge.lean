import GrowingState
import CommonGrowthRepresentation

/-!
# Growth bridge for the common dynamic ontology

This module does not introduce a second growth model. It reuses the existing
GrowingState issuance transition and proves that its date-varying unit stock
has an exact cumulative growth-scale representation. The resulting scale can
be used to define level and detrended asset coordinates.

The result is deliberately limited to productive units. Household resources,
reserves, claims and prices are not assigned the same growth factor without
additional economic hypotheses.
-/

noncomputable section
open scoped BigOperators

namespace CommonGrowthDynamicBridge

open GrowingState

variable {H J S : Type*}
  [Fintype H] [Fintype J] [Fintype S] [Nonempty H]

/-- Cumulative productive-unit growth through date t. -/
def cumulativeScale (γ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ k ∈ Finset.range t, (1 + γ k)

/-- Non-negative issuance rates generate a strictly positive cumulative scale. -/
theorem cumulativeScale_pos (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    ∀ t, 0 < cumulativeScale γ t := by
  intro t
  unfold cumulativeScale
  apply Finset.prod_pos
  intro k hk
  linarith [hγ k]

/-- The cumulative scale obeys the same one-step growth law as issuance. -/
theorem cumulativeScale_succ (γ : ℕ → ℝ) (t : ℕ) :
    cumulativeScale γ (t + 1) =
      cumulativeScale γ t * (1 + γ t) := by
  simp [cumulativeScale, Finset.prod_range_succ]

/-- The growing-state productive stock is its initial stock multiplied by
the cumulative issuance scale. This recovers the existing transition path
rather than postulating a separate growth equation. -/
theorem grow_units_eq_cumulativeScale
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x : ℕ → CanonicalState.Inputs H J S)
    (g0 : GState H J) :
    ∀ t j,
      (grow γ hγ lam hl0 hl1 x g0 t).N j =
        cumulativeScale γ t * g0.N j := by
  intro t
  induction t with
  | zero =>
      intro j
      simp [grow, cumulativeScale]
  | succ t ih =>
      intro j
      rw [grow_units (γ := γ) (hγ := hγ) (lam := lam)
        (hl0 := hl0) (hl1 := hl1) (x := x) (g0 := g0) t j]
      rw [ih j, cumulativeScale_succ]
      ring

/-- The actual issuance path induces a positive growth scale suitable for
the common level/detrended representation. -/
def issuanceScale (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) :
    CommonGrowthRepresentation.GrowthScale ℕ where
  factor := cumulativeScale γ
  factor_pos := cumulativeScale_pos γ hγ

/-- Detrending the growing productive stock by its cumulative issuance
scale recovers the initial productive stock at every date. -/
theorem grow_units_detrend_eq_initial
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x : ℕ → CanonicalState.Inputs H J S)
    (g0 : GState H J) (t : ℕ) (j : J) :
    CommonGrowthRepresentation.detrend (issuanceScale γ hγ)
      (fun n => (grow γ hγ lam hl0 hl1 x g0 n).N j) t = g0.N j := by
  rw [grow_units_eq_cumulativeScale γ hγ lam hl0 hl1 x g0 t j]
  simp [CommonGrowthRepresentation.detrend, issuanceScale, cumulativeScale_pos γ hγ t]
  field_simp

end CommonGrowthDynamicBridge
