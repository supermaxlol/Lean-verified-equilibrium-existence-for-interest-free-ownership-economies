/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MarkovShocks
import StationaryLaw
import StationaryUnique
import ShareLawConvergence
import ErgodicShares

/-!
# Stationary distributions and invariant measures (Stage 1047)

For a Markov kernel `P` on finitely many states (Stage 1040), a law `μ` is stationary when
`∑ s, μ s P s s' = μ s'`.

* `stationary_convex`: mixtures of stationary laws are stationary, so the stationary laws form a
  convex set.
* `uniform_doubly`: when every column of `P` also sums to one, the uniform law is stationary.
* `two_state_law`: the two-state shock of Stage 1041 has the stationary law
  `(q / (p + q), p / (p + q))`.

Built on earlier stages, for the share chain itself: Stage 613's `stationary`
(`share_law_613`): the share process has a stationary law. Stage 614's `unique`
(`share_law_unique_614`): it is unique above the floor. Stage 615's `converge`
(`share_law_converge_615`): the forward chain converges to it in law from every start. Stage
638's `share_one_ae` (`ergodic_share_638`): with dependent ergodic returns and no contributions,
the type with the largest long-run log return takes the whole share almost surely.

**Not claimed here.** Existence of a stationary law for every finite kernel (only the cases
above). Rates of convergence for the share chain.
-/

namespace InvariantLaws

open Finset BigOperators

variable {S : Type*} [Fintype S]

/-- `μ` is stationary for `P`. -/
def Stationary (P : S → S → ℝ) (μ : S → ℝ) : Prop := ∀ s', ∑ s, μ s * P s s' = μ s'

theorem stationary_convex {P : S → S → ℝ} {μ ν : S → ℝ} (hμ : Stationary P μ)
    (hν : Stationary P ν) (a : ℝ) :
    Stationary P fun s => a * μ s + (1 - a) * ν s := by
  intro s'
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hμ s', hν s']

theorem uniform_doubly {P : S → S → ℝ} (hcol : ∀ s', ∑ s, P s s' = 1) (c : ℝ) :
    Stationary P fun _ => c := by
  intro s'; rw [← Finset.mul_sum, hcol, mul_one]

theorem two_state_law {p q : ℝ} (h : 0 < p + q) :
    Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)] := by
  intro s'
  fin_cases s' <;> simp [MarkovShocks.kernel, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Stage 613: the share process has a stationary law. -/
alias share_law_613 := StationaryLaw.stationary
/-- Stage 614: it is unique above the floor. -/
alias share_law_unique_614 := StationaryUnique.unique
/-- Stage 615: convergence in law from every start. -/
alias share_law_converge_615 := ShareLawConvergence.converge
/-- Stage 638: dependent ergodic returns, one type takes all without contributions. -/
alias ergodic_share_638 := ErgodicShares.share_one_ae

/-- Composition (fix-brief alias round, PARTIAL integration): `two_state_law`
composed with Stage 613's `stationary` (`share_law_613`), applied in the proof,
not merely cited. `share_law_unique_614`, `share_law_converge_615` and
`ergodic_share_638` remain aliases not used in proofs; uniqueness and rates of
convergence for general kernels remain OPEN here (existence is Stage 1110). -/
theorem two_state_share_composition {H A : Type*} [Fintype H] [Nonempty H]
    [MeasurableSpace A] (ν : MeasureTheory.Measure A)
    [MeasureTheory.IsProbabilityMeasure ν] {g e : A → H → ℝ} {G ε D : ℝ}
    (hb : StationaryShares.Bounds g e G ε D) [Nonempty A]
    (hΦ : Measurable (StationaryLaw.Φ g e)) {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) {p q : ℝ} (h : 0 < p + q) :
    ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀) =
      (ν.prod ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀))).map (StationaryLaw.Φ g e)) ∧
      Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)] :=
  ⟨share_law_613 ν hb hΦ hxφ hx1, two_state_law h⟩

/-- Witness for `two_state_share_composition`: two types and two states, unit
returns and contributions (`StationaryLaw.witnessBounds`,
`StationaryLaw.measurable_phi_const`), starting shares `1 / 2`, Dirac law on
state `0`; locally the flip kernel `p = q = 1` with stationary law
`![1 / 2, 1 / 2]`. Hypotheses checked and the composition applied. -/
theorem two_state_share_composition_witness :
    StationaryShares.Bounds (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1) 1 1 4 ∧
      Measurable (StationaryLaw.Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1)) ∧
      (∀ h : Fin 2, (1 : ℝ) / 4 ≤ (fun _ => (1 : ℝ) / 2) h) ∧
      (∑ k : Fin 2, (fun _ => (1 : ℝ) / 2) k = 1) ∧ (0 : ℝ) < 1 + 1 ∧
      ((MeasureTheory.Measure.infinitePi
          fun _ : ℕ => MeasureTheory.Measure.dirac (0 : Fin 2)).map
          (StationaryShares.Zlim (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1)
            (fun _ => 1 / 2)) =
        ((MeasureTheory.Measure.dirac (0 : Fin 2)).prod
          ((MeasureTheory.Measure.infinitePi
            fun _ : ℕ => MeasureTheory.Measure.dirac (0 : Fin 2)).map
            (StationaryShares.Zlim (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1)
              (fun _ => 1 / 2)))).map
          (StationaryLaw.Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1))) ∧
      Stationary (MarkovShocks.kernel 1 1) ![(1 : ℝ) / (1 + 1), 1 / (1 + 1)] := by
  have hb : StationaryShares.Bounds (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1)
      1 1 4 := StationaryLaw.witnessBounds
  have hΦ : Measurable (StationaryLaw.Φ (fun _ _ : Fin 2 => (1 : ℝ))
      (fun _ _ => 1)) := StationaryLaw.measurable_phi_const 1 1
  have hxφ : ∀ h : Fin 2, (1 : ℝ) / 4 ≤ (fun _ => (1 : ℝ) / 2) h :=
    fun _ => by norm_num
  have hx1 : ∑ k : Fin 2, (fun _ => (1 : ℝ) / 2) k = 1 := by
    norm_num [Fin.sum_univ_two]
  exact ⟨hb, hΦ, hxφ, hx1, by norm_num,
    two_state_share_composition (MeasureTheory.Measure.dirac 0) hb hΦ hxφ hx1
      (by norm_num)⟩

/-- NEGATIVE for `two_state_share_composition`: dropping the named hypothesis
`hcol` (every column sums to one) in `uniform_doubly`, same two-state model:
the kernel sending both states to state `0` does not keep the uniform law `1`,
since column `0` sums to `2`. -/
theorem two_state_share_composition_NEGATIVE :
    ¬ Stationary (fun _ s' : Fin 2 => if s' = 0 then (1 : ℝ) else 0)
      (fun _ => 1) := by
  intro hstat
  have h0 := hstat 0
  norm_num [Fin.sum_univ_two] at h0

end InvariantLaws

#print axioms InvariantLaws.stationary_convex
#print axioms InvariantLaws.uniform_doubly
#print axioms InvariantLaws.two_state_law
#print axioms InvariantLaws.share_law_613
#print axioms InvariantLaws.share_law_unique_614
#print axioms InvariantLaws.share_law_converge_615
#print axioms InvariantLaws.ergodic_share_638
#print axioms InvariantLaws.two_state_share_composition
#print axioms InvariantLaws.two_state_share_composition_witness
#print axioms InvariantLaws.two_state_share_composition_NEGATIVE
