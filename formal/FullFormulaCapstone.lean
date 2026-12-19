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

Roadmap 1467--1516 (Full Formula), Stage 1516: `FullFormulaCapstone`.
Integrated in v2.33. The formula is S_{t+1} = T(S_t, Gamma(S_t)) with
S_0 in the viability kernel V-infinity. This stage composes the landed
base only: it does not redefine the canonical state, the viability
kernel, the ESC layer or the organs, and it does not claim the
neighbouring stages 1467--1515, which are mentioned in prose only.

**Headline.** `bridge_headline` composes, inside its proof, Stage 1324
`WholeDomainSuccessorClosure.kernel_subset_domain`,
`kernel_good` and `kernel_maximal` with Stage 1256
`EndogenousFiniteHorizonExistence.equilibrium_from_supplied_good_set` fed
the constructed kernel as its good set. From supplied parameters,
validity, menu, bounds with `0 < b.Kmin` and `0 ≤ b.Kcmin`, and a
kernel-selected initial state, it derives: the kernel is contained in
the invariant domain; the kernel is good; every good set is contained
in the kernel, so the kernel is the maximal good set; the initial
state is in the domain; an endogenous equilibrium exists at every
finite horizon starting at the initial state; and an infinite path
from there carries domain membership, the derived regime, date
consistency, clearing at unit cost and derived steps at every date.
That is the viability-kernel content of the formula at this stage:
S_0 in the kernel, successors staying viable. It is not the whole
Full Formula: the state buffer, decision-architecture enlargement,
transition drift, valuation and reconciliation legs of the roadmap,
and the ultimate test joining them to measured quantities, are not
composed here and remain OPEN.

**NEGATIVE.** `feasible_not_viable_NEGATIVE` is same-model, from
Stage 1324 `feasible_not_viable_kernel`: a domain-feasible zero-hours
state is outside the kernel, the kernel is a proper subset of the
domain, and whole-domain successor closure fails. Kernel selection of
the initial state is therefore load-bearing; the headline cannot be
stated from an arbitrary feasible state.

**Non-vacuity.** `witness_concrete` applies `bridge_headline` at the
Stage 1256 `equilibrium_witness` economy, which supplies validity, a
good set, bounds with positive floors and a unit-stock initial state;
Stage 1324 `kernel_maximal` puts that state in the kernel. The
witness exports the headline conclusion at that concrete economy.

**Supplied:** parameters, validity, menu, bounds, and the
kernel-selected initial state. **Derived:** kernel subset, goodness
and maximality, finite-horizon existence at every horizon, and the
infinite viable path, all composed from the imported theorems named
above.

**Built on.** `CanonicalEconomicState`,
`FiniteHorizonEndogenousExistence`, `WholeDomainSuccessorClosure`, and
through them `EndogenousFiniteHorizonExistence`.

**Scalar legs.** `fullFormulaLegs` and `fullFormulaLegs_unfolding` are the
stated scalar definition and assembly; they are not the kernel
composition. `fullFormulaLegs_buffer_NEGATIVE` drops `hb : 0 ≤ buffer`
only. `fullFormulaLegs_witness` applies the scalar assembly at
stated numbers. `bridge_headline_kernel_subset` is the kernel
inclusion alone, and `bridge_witness` instantiates it at the
landed stationary witness economy; kernel membership there is
OPEN. `witness_concrete` is the bridge headline witness
described above.

**Status: PARTIAL, with OPEN items.** The kernel composition above is
proved as stated. OPEN: the remaining Full Formula legs named above
and the ultimate test; no claim that the ultimate test is passed.
Measurable state, architecture, transition and kernel with
preregistered falsifier and holdout remain the empirical obligation.
The witness numbers are illustrative stated numbers, not
measurements.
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
theorem fullFormulaLegs_unfolding {buffer enlargement detachment bound : ℝ}
    (hb : 0 ≤ buffer) (he : 0 < enlargement)
    (hd : detachment ≤ bound) :
    fullFormulaLegs buffer enlargement detachment bound :=
  ⟨hb, he, hd⟩

/-- NEGATIVE: `hb : 0 ≤ buffer` is dropped from `fullFormulaLegs_unfolding`.
Enlargement and detachment hypotheses hold; the assembly fails. -/
theorem fullFormulaLegs_buffer_NEGATIVE :
    (0:ℝ) < 1 ∧ (2:ℝ) ≤ 3 ∧ ¬ (0:ℝ) ≤ -5 ∧
    ¬ fullFormulaLegs (-5) 1 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  norm_num [fullFormulaLegs] at h

/-- Witness: `fullFormulaLegs_unfolding` at stated numbers. The bridge
headline witness is `witness_concrete` below. -/
theorem fullFormulaLegs_witness : fullFormulaLegs 7 1 2 3 :=
  fullFormulaLegs_unfolding (by norm_num) (by norm_num) (by norm_num)

/-- Kernel inclusion alone: the subset leg of `bridge_headline`
below, stated without its validity, initial state and bound
hypotheses. PARTIAL interface only. -/
theorem bridge_headline_kernel_subset {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b ⊆ InvariantDomainAndTruncation.InvariantStates (P := P) par menu b :=
  WholeDomainSuccessorClosure.kernel_subset_domain par menu b

/-- Bridge witness: `bridge_headline_kernel_subset` at the landed
stationary witness economy.
This instantiates the inclusion; kernel membership is OPEN. -/
theorem bridge_witness :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ⊆
      InvariantDomainAndTruncation.InvariantStates (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds :=
  bridge_headline_kernel_subset (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds

#print axioms FullFormulaCapstone.fullFormulaLegs_buffer_NEGATIVE
#print axioms FullFormulaCapstone.fullFormulaLegs_witness

/-- Bridge headline (PARTIAL composition): from a kernel-selected
initial state, the kernel is contained in the domain, is good, and is
the maximal good set (Stage 1324 `kernel_subset_domain`,
`kernel_good`, `kernel_maximal`), and feeding the constructed kernel
to Stage 1256 `equilibrium_from_supplied_good_set` gives an endogenous
equilibrium at every finite horizon and an infinite viable path with
domain, regime, date consistency, clearing at unit cost and derived
steps at every date. The remaining Full Formula legs are OPEN; see the
header. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b ⊆
      InvariantDomainAndTruncation.InvariantStates (P := P) par menu b ∧
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b) ∧
    s0 ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b ∧
    (∀ T : ℕ, ∃ eq :
        EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P)
          par menu b T,
      eq.state 0 = s0) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
            par menu b ∧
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
          (state t) (state (t + 1)) := by
  have hsubset :=
    WholeDomainSuccessorClosure.kernel_subset_domain (P := P) par menu b
  have hgood :=
    WholeDomainSuccessorClosure.kernel_good (P := P) par menu b
  obtain ⟨hfin, hinf⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_from_supplied_good_set
      (P := P) par V menu b
      (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b)
      hgood s0 hs0 hbK hbKc
  exact ⟨hsubset, hgood,
    fun S hS =>
      WholeDomainSuccessorClosure.kernel_maximal (P := P) par menu b S hS,
    hsubset hs0, hfin, hinf⟩

/-- NEGATIVE (same model): the zero-hours state is domain-feasible
but outside the kernel, the kernel is a proper subset of the domain,
and whole-domain successor closure fails (Stage 1324
`feasible_not_viable_kernel`). Viability does not follow from
feasibility; kernel selection is load-bearing. -/
theorem feasible_not_viable_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∈
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ⊂
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  obtain ⟨hdom, -, hnot, -, hproper, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨hdom, hnot, hproper, hclauses⟩

/-- Non-vacuity witness: `bridge_headline` applied at the Stage 1256
`equilibrium_witness` economy. Validity, bounds with `0 < b.Kmin` and
`0 ≤ b.Kcmin`, and the unit-stock initial state come from that
witness; kernel membership comes from Stage 1324 `kernel_maximal`
applied to its good set. The full headline conclusion is exported at
that concrete economy. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 ∧
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          par menu b ⊆
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          par menu b ∧
      EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
          (WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      (∀ S : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1)),
        EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
            S →
        S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      (∀ T : ℕ, ∃ eq :
          EndogenousFiniteHorizonExistence.EndogenousEquilibrium
            (P := Unit) par menu b T,
        eq.state 0 = s0) ∧
      ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1))
        (sel : ℕ → EndogenousDateConsistency.DerivedSelection (Fin 1)),
        state 0 = s0 ∧
        ∀ t : ℕ,
          state t ∈ InvariantDomainAndTruncation.InvariantStates
              (P := Unit) par menu b ∧
          EndogenousDateConsistency.DerivedRegime (P := Unit) par b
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
          EndogenousFiniteHorizonExistence.Step' (P := Unit) par (sel t)
            (state t) (state (t + 1)) := by
  obtain ⟨par, V, menu, b, Good, s0, -, hGood, hs0Good, hbK, hbKc,
    -, -, -, -, -, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hs0 : s0 ∈
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
        par menu b :=
    WholeDomainSuccessorClosure.kernel_maximal par menu b Good hGood
      hs0Good
  obtain ⟨hsubset, hgood, hmax, -, hfin, hinf⟩ :=
    bridge_headline par V menu b s0 hs0 hbK hbKc
  exact ⟨par, V, menu, b, s0, hbK, hbKc, hs0, hK, hKc, hsubset,
    hgood, hmax, hfin, hinf⟩

#print axioms FullFormulaCapstone.bridge_headline
#print axioms FullFormulaCapstone.feasible_not_viable_NEGATIVE
#print axioms FullFormulaCapstone.witness_concrete

#print axioms FullFormulaCapstone.fullFormulaLegs
#print axioms FullFormulaCapstone.fullFormulaLegs_unfolding
#print axioms FullFormulaCapstone.bridge_witness
#print axioms FullFormulaCapstone.bridge_headline_kernel_subset

end

end FullFormulaCapstone
