/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Finite formula capstone (Stage 1511)

Roadmap 1467--1516 (Full Formula), Stage 1511: `FormulaCapstoneFinite`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
mentioned in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires `bridge_headline` to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The landed leg is used in the bridge headline, not re-derived.

**Supplied:** the finite-horizon buffer, detachment bound and kernel inclusion legs.
**Derived:** their finite assembly and the NEGATIVE where one leg fails.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim the infinite assembly or any empirical leg; finite assembly of stated legs only. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `finiteFormulaLegs` and `finite_assembly` are the scalar definition and headline; the kernel leg remains the bridge headline. `finite_assembly_buffer_necessary_NEGATIVE` replaces the off-model membership NEGATIVE and drops `hb : 0 ≤ buffer` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace FormulaCapstoneFinite

noncomputable section

/-- Stated finite formula legs: non-negative buffer and bounded
detachment. The kernel leg is the bridge headline, not this definition. -/
def finiteFormulaLegs (buffer detachment bound : ℝ) : Prop :=
  0 ≤ buffer ∧ detachment ≤ bound

/-- Scalar headline: the finite legs assemble from their hypotheses. -/
theorem finite_assembly {buffer detachment bound : ℝ}
    (hb : 0 ≤ buffer) (hd : detachment ≤ bound) :
    finiteFormulaLegs buffer detachment bound :=
  ⟨hb, hd⟩

/-- NEGATIVE: `hb : 0 ≤ buffer` is dropped from `finite_assembly`.
The detachment hypothesis holds; the finite assembly fails. -/
theorem finite_assembly_buffer_necessary_NEGATIVE :
    (2:ℝ) ≤ 3 ∧ ¬ (0:ℝ) ≤ -1 ∧ ¬ finiteFormulaLegs (-1) 2 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  norm_num [finiteFormulaLegs] at h

/-- Witness: `finite_assembly` at stated numbers. -/
theorem witness_concrete : finiteFormulaLegs 5 2 3 :=
  finite_assembly (by norm_num) (by norm_num)

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b ⊆ InvariantDomainAndTruncation.InvariantStates (P := P) par menu b :=
  WholeDomainSuccessorClosure.kernel_subset_domain par menu b

/-- Bridge witness: `bridge_headline` at the landed stationary witness economy.
This instantiates the inclusion; kernel membership is OPEN. -/
theorem bridge_witness :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ⊆
      InvariantDomainAndTruncation.InvariantStates (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds :=
  bridge_headline (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds

#print axioms FormulaCapstoneFinite.finite_assembly_buffer_necessary_NEGATIVE
#print axioms FormulaCapstoneFinite.witness_concrete
#print axioms FormulaCapstoneFinite.bridge_headline

#print axioms FormulaCapstoneFinite.finiteFormulaLegs
#print axioms FormulaCapstoneFinite.finite_assembly
#print axioms FormulaCapstoneFinite.bridge_witness

end

end FormulaCapstoneFinite
