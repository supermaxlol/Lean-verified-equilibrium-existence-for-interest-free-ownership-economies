/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Boundary crisis gap (Stage 1504)

Roadmap 1467--1516 (Full Formula), Stage 1504: `BoundaryCrisisGap`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** the practical viability set and the kernel set, as stated sets.
**Derived:** gap containment, gap exclusion from the kernel, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the gap incubates crisis in a measured system; the set geometry is proved, the dynamics is not claimed. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `gap_empty_of_subset` is the scalar headline. `practical_not_kernel_NEGATIVE` drops `h : Vp ⊆ Vstar` only and shows the gap is nonempty. `witness_concrete` applies the headline. `bridge_witness` applies `crisis_gap_unfolding_and_kernel_subset` at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace BoundaryCrisisGap

noncomputable section

/-- Crisis gap: practically viable states outside the kernel. -/
def crisisGap {α : Type*} (Vp Vstar : Set α) : Set α := Vp \ Vstar

theorem gap_subset_practical {α : Type*} (Vp Vstar : Set α) :
    crisisGap Vp Vstar ⊆ Vp := fun _ hs => hs.1

theorem gap_disjoint_kernel {α : Type*} {Vp Vstar : Set α} {s : α}
    (hs : s ∈ crisisGap Vp Vstar) : s ∉ Vstar := hs.2

theorem gap_empty_of_subset {α : Type*} {Vp Vstar : Set α} (h : Vp ⊆ Vstar) :
    crisisGap Vp Vstar = ∅ := by
  ext s
  simp only [crisisGap, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
  intro hs
  exact hs.2 (h hs.1)

/-- NEGATIVE: `h : Vp ⊆ Vstar` is dropped from `gap_empty_of_subset`.
Practical membership holds; the empty-gap conclusion fails. -/
theorem practical_not_kernel_NEGATIVE :
    ¬ ({0, 1} : Set ℕ) ⊆ {1} ∧ crisisGap {0, 1} {1} ≠ ∅ ∧
    (0 : ℕ) ∈ crisisGap {0, 1} {1} ∧ (0 : ℕ) ∉ ({1} : Set ℕ) := by
  refine ⟨?_, ?_, by simp [crisisGap], by simp⟩
  · intro hsub
    have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := hsub (by simp)
    simp at h0
  · intro hempty
    have h0 : (0 : ℕ) ∈ crisisGap ({0, 1} : Set ℕ) {1} := by
      simp [crisisGap]
    rw [hempty] at h0
    exact h0

theorem crisis_gap_unfolding_and_kernel_subset {α : Type*} (Vp Vstar : Set α) {s : α}
    (hs : s ∈ crisisGap Vp Vstar) {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) :
    (s ∈ Vp ∧ s ∉ Vstar) ∧
    (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b ⊆ InvariantDomainAndTruncation.InvariantStates (P := P) par menu b) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨gap_subset_practical Vp Vstar hs, gap_disjoint_kernel hs⟩
  ·
    exact WholeDomainSuccessorClosure.kernel_subset_domain par menu b

/-- Witness: `gap_empty_of_subset` at stated sets, with the stated gap. -/
theorem witness_concrete :
    crisisGap ({1} : Set ℕ) {0, 1} = ∅ ∧
    crisisGap ({0, 1} : Set ℕ) {1} = {0} :=
  ⟨gap_empty_of_subset (Set.singleton_subset_iff.mpr (by simp)), by
    ext s
    simp [crisisGap]⟩

def crisisGapOfKernel {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) : Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  InvariantDomainAndTruncation.InvariantStates (P := P) par menu b \ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b

theorem crisis_gap_disjoint_kernel {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) :
    Disjoint (crisisGapOfKernel par menu b)
      (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b) := by
  unfold crisisGapOfKernel
  rw [Set.disjoint_left]
  intro s hs
  exact hs.2

/-- Bridge witness: `crisis_gap_unfolding_and_kernel_subset` at stated sets and the landed
stationary witness economy. Kernel membership is OPEN. -/
theorem bridge_witness :
    ((0 : ℕ) ∈ ({0, 1} : Set ℕ) ∧ (0 : ℕ) ∉ ({1} : Set ℕ)) ∧
    (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ⊆
      InvariantDomainAndTruncation.InvariantStates (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds) :=
  crisis_gap_unfolding_and_kernel_subset {0, 1} {1} (by simp [crisisGap]) (P := Unit)
    EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds

#print axioms BoundaryCrisisGap.crisisGap
#print axioms BoundaryCrisisGap.gap_subset_practical
#print axioms BoundaryCrisisGap.gap_disjoint_kernel
#print axioms BoundaryCrisisGap.gap_empty_of_subset
#print axioms BoundaryCrisisGap.practical_not_kernel_NEGATIVE
#print axioms BoundaryCrisisGap.crisis_gap_unfolding_and_kernel_subset
#print axioms BoundaryCrisisGap.witness_concrete
#print axioms BoundaryCrisisGap.crisisGapOfKernel
#print axioms BoundaryCrisisGap.crisis_gap_disjoint_kernel

#print axioms BoundaryCrisisGap.bridge_witness

end

end BoundaryCrisisGap
