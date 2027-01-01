import MarkovGrowth
import CommonGrowthDynamicBridge

/-!
# Markov growth and common growth-scale correspondence

This module reuses the existing finite-state Markov path measure and its
backward expected-product theorem. It establishes the expected cumulative
growth factor without assuming independent shocks.

The theorem concerns the multiplicative productive-unit factor. It does not
identify the MarkovGrowth stochastic run with GrowingState.grow: those are
distinct transition constructions and require a separate state-transition
correspondence.
-/

noncomputable section
open scoped BigOperators

namespace CommonMarkovGrowthBridge

open MarkovGrowth

variable {Sh : Type*} [Fintype Sh]

/-- Realised cumulative productive-unit scale along a finite shock path. -/
def pathScale (rate : Sh → ℝ) (T : ℕ) (p : Fin T → Sh) : ℝ :=
  ∏ t, (1 + rate (p t))

/-- The Markov expectation of the realised cumulative growth scale is
exactly the existing backward recursion V. -/
theorem expected_pathScale_eq_V
    (P : Sh → Sh → ℝ) (rate : Sh → ℝ) (T : ℕ) (s : Sh) :
    ∑ p : Fin T → Sh, mprob P T s p * pathScale rate T p =
      V P (fun q => 1 + rate q) T s := by
  exact sum_weighted P (fun q => 1 + rate q) T s

/-- If initial productive units are deterministic and each realised path
multiplies them by its cumulative scale, expected terminal units factor
into expected scale times initial units. -/
theorem expected_units_of_pathwise_scale
    (P : Sh → Sh → ℝ) (rate : Sh → ℝ) (T : ℕ) (s : Sh)
    (initial : ℝ) :
    ∑ p : Fin T → Sh,
      mprob P T s p * (pathScale rate T p * initial) =
        V P (fun q => 1 + rate q) T s * initial := by
  rw [← expected_pathScale_eq_V]
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul]

/-- Under Markov shocks, expected growth is governed by the Markov
backward recursion, not in general by the power of an unconditional
one-period mean. -/
theorem expected_growth_uses_markov_recursion
    (P : Sh → Sh → ℝ) (rate : Sh → ℝ) (T : ℕ) (s : Sh) :
    ∑ p : Fin T → Sh,
      mprob P T s p * pathScale rate T p =
        V P (fun q => 1 + rate q) T s :=
  expected_pathScale_eq_V P rate T s

end CommonMarkovGrowthBridge

#print axioms CommonMarkovGrowthBridge.expected_pathScale_eq_V
#print axioms CommonMarkovGrowthBridge.expected_units_of_pathwise_scale
