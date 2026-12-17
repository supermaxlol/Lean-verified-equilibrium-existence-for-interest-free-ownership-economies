/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Stochastic-institutions gate (Stage 1706)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `stochastic_institutions_gate_PARTIAL` is the gate statement: kernel is good and maximal (Stage 1324 `kernel_good`/`kernel_maximal`), while whole-domain closure fails at the witness parameters, so the gate passes only for kernel-selected initial states.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible not selected (Stage 1324).

**Non-vacuity.** Kernel nonempty witness.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the stationary witness parameters, menu and bounds. `good_states_drop_NEGATIVE` drops the good-states hypothesis of the maximality leg at the universal set; that set is not contained in the kernel. Hollow/disconnected leg named: the whole-domain closure failure leg is at fixed witness parameters, independent of the headline arguments `par`, `menu`, `b`.

**Status: PARTIAL (gate). Gate passes kernel-selected only; unconditional gate not claimed.**
-/

namespace StochasticInstitutionsGate

/-- **Headline (COMPOSE, PARTIAL gate).** Kernel good and maximal;
whole-domain closure false at witness parameters. -/
theorem stochastic_institutions_gate_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b) ∧
    ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses (P := Unit)
        EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu
        EndogenousDateConsistency.witnessBounds := by
  obtain ⟨-, -, -, -, -, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨WholeDomainSuccessorClosure.kernel_good (P := P) par menu b,
    fun S hS => WholeDomainSuccessorClosure.kernel_maximal (P := P)
      par menu b S hS, hclauses⟩

theorem feasible_not_selected_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  obtain ⟨-, -, hnot, -, -, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨hnot, hclauses⟩

theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
        s0 ∈ InvariantDomainAndTruncation.InvariantStates
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1 :=
  WholeDomainSuccessorClosure.kernel_nonempty_witness


/-- **Strict witness.** The headline at the stationary witness
parameters, menu and bounds. -/
theorem headline_witness :
    EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
        EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu
        EndogenousDateConsistency.witnessBounds
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1)
          Unit (Fin 1)),
      EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds) ∧
    ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
        (P := Unit)
        EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu
        EndogenousDateConsistency.witnessBounds :=
  stochastic_institutions_gate_PARTIAL
    EndogenousFiniteHorizonExistence.stationaryParams
    EndogenousDateConsistency.witnessMenu
    EndogenousDateConsistency.witnessBounds

/-- **Strict NEGATIVE.** The good-states hypothesis of the
maximality leg dropped at the universal set in the witness
economy: the universal set is not good and is not contained in
the kernel, since the zero-hours state lies outside it. -/
theorem good_states_drop_NEGATIVE :
    ¬ EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
        EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu
        EndogenousDateConsistency.witnessBounds Set.univ ∧
      ¬ (Set.univ ⊆
        WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds) := by
  refine ⟨fun hgood => ?_, fun hsub => ?_⟩
  · exact feasible_not_selected_NEGATIVE.1
      (headline_witness.2.1 Set.univ hgood (Set.mem_univ _))
  · exact feasible_not_selected_NEGATIVE.1
      (hsub (Set.mem_univ _))


end StochasticInstitutionsGate

#print axioms StochasticInstitutionsGate.stochastic_institutions_gate_PARTIAL
#print axioms StochasticInstitutionsGate.feasible_not_selected_NEGATIVE
#print axioms StochasticInstitutionsGate.witness_concrete
#print axioms StochasticInstitutionsGate.headline_witness
#print axioms StochasticInstitutionsGate.good_states_drop_NEGATIVE
