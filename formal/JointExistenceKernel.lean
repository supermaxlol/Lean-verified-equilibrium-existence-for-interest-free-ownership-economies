/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import WholeDomainSuccessorClosure

/-!
# Joint existence from the kernel (Stage 1708)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `joint_existence_kernel_PARTIAL` is Stage 1321 `deterministic_exists` at the constructed Stage 1324 kernel (good set derived, not supplied), as in Stage 1656. Supplied `par.s/κ/m` and retained coordinates remain.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible not selected (Stage 1324).

**Non-vacuity.** Kernel nonempty witness.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the stationary witness tuple with kernel membership from maximality. `kernel_drop_NEGATIVE` drops kernel membership at the zero-hours state; the infinite path leg is then false. No hollow leg: the price and simplex legs inside the finite-horizon part come from the base tuple fields and domain membership, named here as base-supplied structure content.

**Status: PARTIAL (COMPOSE). Existence kernel-selected; unconditional existence not claimed.**
-/

namespace JointExistenceKernel

/-- **Headline (COMPOSE, PARTIAL).** Finite-horizon tuples and
infinite path from a kernel-selected initial state. -/
theorem joint_existence_kernel_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T,
      eq.eq.state 0 = s0 ∧
      ∀ t : ℕ, t < T →
        DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
          = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
        VotedOwnership.Simplex (eq.eq.state t).x ∧
        eq.eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            (P := P) par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
          (state t) (state (t + 1)) :=
  DeterministicEndogenousEquilibrium.deterministic_exists (P := P)
    par V menu b (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    (WholeDomainSuccessorClosure.kernel_good (P := P) par menu b)
    s0 hs0 hbK hbKc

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
tuple, kernel membership by maximality of the witness good set. -/
theorem headline_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      (∀ T : ℕ, ∃ eq :
          DeterministicEndogenousEquilibrium.DeterministicEquilibrium
            (P := Unit) par menu b T,
        eq.eq.state 0 = s0 ∧
        ∀ t : ℕ, t < T →
          DeterministicEndogenousEquilibrium.settlementCash par
              (eq.eq.state t) (eq.eq.sel t)
            = DeterministicEndogenousEquilibrium.investmentCash par
              (eq.eq.state t) (eq.eq.sel t) ∧
          VotedOwnership.Simplex (eq.eq.state t).x ∧
          eq.eq.price t
            = JointComputeFactorChoice.unitCost par.q par.a) ∧
      ∃ (state : ℕ →
            ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
              (Fin 1))
          (sel : ℕ → EndogenousDateConsistency.DerivedSelection
            (Fin 1)),
        state 0 = s0 ∧
        ∀ t : ℕ,
          state t ∈ InvariantDomainAndTruncation.InvariantStates
              (P := Unit) par menu b ∧
          EndogenousDateConsistency.DerivedRegime (P := Unit)
            par b (state t) (sel t) ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency
            par (InvariantDomainAndTruncation.truncationOf par b)
            (EndogenousDateConsistency.ctxOf par (state t)
              (sel t)) (state t).toDynamicState ∧
          ComputeMarketClearingMap.ClearingSelection par
            (InvariantDomainAndTruncation.truncationOf par b)
            (EndogenousDateConsistency.ctxOf par (state t)
              (sel t)) (state t).toDynamicState
            (JointComputeFactorChoice.unitCost par.q par.a) ∧
          EndogenousFiniteHorizonExistence.Step' (P := Unit) par
            (sel t) (state t) (state (t + 1)) := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, -, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hs0k : s0 ∈
      WholeDomainSuccessorClosure.SuccessorViabilityKernel
        (P := Unit) par menu b :=
    WholeDomainSuccessorClosure.kernel_maximal (P := Unit)
      par menu b Good hGood hs0
  exact ⟨par, menu, b, s0,
    joint_existence_kernel_PARTIAL par V menu b s0 hs0k hbK hbKc⟩

/-- **Strict NEGATIVE.** Kernel membership dropped at the
zero-hours state in the witness economy: the infinite path leg
of the headline conclusion is false there. -/
theorem kernel_drop_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ ∃ (state : ℕ →
            ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
              (Fin 1))
          (sel : ℕ → EndogenousDateConsistency.DerivedSelection
            (Fin 1)),
        state 0 = WholeDomainSuccessorClosure.zeroHoursState ∧
        ∀ t : ℕ,
          state t ∈ InvariantDomainAndTruncation.InvariantStates
              (P := Unit)
              EndogenousFiniteHorizonExistence.stationaryParams
              EndogenousDateConsistency.witnessMenu
              EndogenousDateConsistency.witnessBounds ∧
          EndogenousDateConsistency.DerivedRegime (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessBounds
            (state t) (sel t) ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency
            EndogenousFiniteHorizonExistence.stationaryParams
            (InvariantDomainAndTruncation.truncationOf
              EndogenousFiniteHorizonExistence.stationaryParams
              EndogenousDateConsistency.witnessBounds)
            (EndogenousDateConsistency.ctxOf
              EndogenousFiniteHorizonExistence.stationaryParams
              (state t) (sel t)) (state t).toDynamicState ∧
          ComputeMarketClearingMap.ClearingSelection
            EndogenousFiniteHorizonExistence.stationaryParams
            (InvariantDomainAndTruncation.truncationOf
              EndogenousFiniteHorizonExistence.stationaryParams
              EndogenousDateConsistency.witnessBounds)
            (EndogenousDateConsistency.ctxOf
              EndogenousFiniteHorizonExistence.stationaryParams
              (state t) (sel t)) (state t).toDynamicState
            (JointComputeFactorChoice.unitCost
              EndogenousFiniteHorizonExistence.stationaryParams.q
              EndogenousFiniteHorizonExistence.stationaryParams.a) ∧
          EndogenousFiniteHorizonExistence.Step' (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            (sel t) (state t) (state (t + 1)) := by
  refine ⟨feasible_not_selected_NEGATIVE.1,
    fun ⟨state, sel, h0, hpath⟩ => ?_⟩
  exact feasible_not_selected_NEGATIVE.1
    ((WholeDomainSuccessorClosure.mem_kernel_iff_path (P := Unit)
      EndogenousFiniteHorizonExistence.stationaryParams
      EndogenousDateConsistency.witnessMenu
      EndogenousDateConsistency.witnessBounds
      WholeDomainSuccessorClosure.zeroHoursState).mpr
      ⟨state, sel, h0, fun t =>
        ⟨(hpath t).1, (hpath t).2.1,
          (hpath t).2.2.2.2⟩⟩)


end JointExistenceKernel

#print axioms JointExistenceKernel.joint_existence_kernel_PARTIAL
#print axioms JointExistenceKernel.feasible_not_selected_NEGATIVE
#print axioms JointExistenceKernel.witness_concrete
#print axioms JointExistenceKernel.headline_witness
#print axioms JointExistenceKernel.kernel_drop_NEGATIVE
