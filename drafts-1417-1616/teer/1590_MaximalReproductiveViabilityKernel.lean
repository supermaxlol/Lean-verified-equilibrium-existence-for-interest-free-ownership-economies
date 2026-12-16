/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# MaximalReproductiveViabilityKernel (Stage 1590)

TEER roadmap 1517--1616, Stage 1590: `MaximalReproductiveViabilityKernel`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `WholeDomainSuccessorClosure.kernel_maximal` (imported from `WholeDomainSuccessorClosure`): it is kernel maximality over good sets. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported good set and state, contained in the kernel.

**NEGATIVE.** `good_states_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: the whole invariant domain is not good and not contained in the kernel.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `good_states_dropped_NEGATIVE` above. Composition: the `headline` proof applies `WholeDomainSuccessorClosure.kernel_maximal`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `good_states_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `KernelGapPosition`, `kernelGap`; replaced `candidate_beyond_kernel_NEGATIVE` with `good_states_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `WholeDomainSuccessorClosure.kernel_maximal` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `WholeDomainSuccessorClosure`: `WholeDomainSuccessorClosure.kernel_maximal`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel non-emptiness at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `WholeDomainSuccessorClosure.kernel_maximal`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace MaximalReproductiveViabilityKernel

/-- Headline bridge/interface corollary: applies
`WholeDomainSuccessorClosure.kernel_maximal` to the same objects. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (S : Set (ESCBookBudgetDynamics.EndogenousState I P J)) (h1 : EndogenousFiniteHorizonExistence.GoodStates par menu b S) :
    S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel par menu b :=
  (@WholeDomainSuccessorClosure.kernel_maximal I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b S h1)
/-- NEGATIVE (hypothesis drop): the whole invariant domain at the
stationary witness parameters is not a good set, and it is not
contained in the kernel, since the zero-hours state lies in the
domain but outside the kernel. Maximality therefore needs the
good-states hypothesis. -/
theorem good_states_dropped_NEGATIVE :
    ¬ EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds
          (InvariantDomainAndTruncation.InvariantStates (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds) ∧
      ¬ InvariantDomainAndTruncation.InvariantStates (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds
          ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds := by
  have h := WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨h.2.2.2.1, fun hsub => h.2.2.1 (hsub h.1)⟩

/-- Non-vacuity witness: the imported equilibrium witness supplies
parameters, menu, bounds, a good set and a state in it; `headline`
gives containment of the good set in the kernel, hence the state
lies in the kernel. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (Good : Set (ESCBookBudgetDynamics.EndogenousState
          (Fin 1) Unit (Fin 1)))
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      EndogenousFiniteHorizonExistence.GoodStates par menu b Good ∧
        s0 ∈ Good ∧
        Good ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          par menu b ∧
        s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          par menu b := by
  obtain ⟨par, -, menu, b, Good, s0, -, hGood, hs0, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hsub := headline par menu b Good hGood
  exact ⟨par, menu, b, Good, s0, hGood, hs0, hsub, hsub hs0⟩

end MaximalReproductiveViabilityKernel

#print axioms MaximalReproductiveViabilityKernel.headline
#print axioms MaximalReproductiveViabilityKernel.good_states_dropped_NEGATIVE
#print axioms MaximalReproductiveViabilityKernel.witness_concrete
