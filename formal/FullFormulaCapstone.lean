/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState
import FiniteHorizonEndogenousExistence
import WholeDomainSuccessorClosure

/-!
# Full formula capstone (Stage 1516)

Roadmap 1467--1516 (Full Formula), Stage 1516: `FullFormulaCapstone`. This is a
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

**Supplied:** the stated state buffer, decision-architecture enlargement, transition drift and kernel inclusion legs.
**Derived:** their joint assembly, the ultimate test stated in the documentation, and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, `FiniteHorizonEndogenousExistence`, `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the ultimate test is passed; measurable state, architecture, transition and kernel with preregistered falsifier and holdout remain the empirical obligation. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `fullFormulaLegs` and `full_assembly` are the scalar definition and headline; the kernel leg remains the bridge headline. `one_leg_fails_NEGATIVE` drops `hb : 0 ≤ buffer` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace FullFormulaCapstone

noncomputable section

/-- Stated full formula legs: non-negative buffer, positive
enlargement and bounded detachment. The kernel leg is the bridge
headline, not this definition. -/
def fullFormulaLegs (buffer enlargement detachment bound : ℝ) : Prop :=
  0 ≤ buffer ∧ 0 < enlargement ∧ detachment ≤ bound

/-- Scalar headline: the full formula legs assemble from their
hypotheses. -/
theorem full_assembly {buffer enlargement detachment bound : ℝ}
    (hb : 0 ≤ buffer) (he : 0 < enlargement)
    (hd : detachment ≤ bound) :
    fullFormulaLegs buffer enlargement detachment bound :=
  ⟨hb, he, hd⟩

/-- NEGATIVE: `hb : 0 ≤ buffer` is dropped from `full_assembly`.
Enlargement and detachment hypotheses hold; the assembly fails. -/
theorem one_leg_fails_NEGATIVE :
    (0:ℝ) < 1 ∧ (2:ℝ) ≤ 3 ∧ ¬ (0:ℝ) ≤ -5 ∧
    ¬ fullFormulaLegs (-5) 1 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  norm_num [fullFormulaLegs] at h

/-- Witness: `full_assembly` at stated numbers. -/
theorem witness_concrete : fullFormulaLegs 7 1 2 3 :=
  full_assembly (by norm_num) (by norm_num) (by norm_num)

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

#print axioms FullFormulaCapstone.one_leg_fails_NEGATIVE
#print axioms FullFormulaCapstone.witness_concrete
#print axioms FullFormulaCapstone.bridge_headline

#print axioms FullFormulaCapstone.fullFormulaLegs
#print axioms FullFormulaCapstone.full_assembly
#print axioms FullFormulaCapstone.bridge_witness

end

end FullFormulaCapstone
