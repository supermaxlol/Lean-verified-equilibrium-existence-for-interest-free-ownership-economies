/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Infinite viability, stochastic leg (Stage 1705)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `infinite_viability_stochastic_PARTIAL` joins Stage 1324 `mem_kernel_iff_path` (infinite derived path from kernel membership) with Stage 1193 factor exhaustion at every history. The deterministic viability path and stochastic histories are not identified.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible zero-hours state outside kernel; whole-domain closure fails (Stage 1324).

**Non-vacuity.** Kernel nonempty witness (Stage 1324).

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the kernel witness tuple and the concrete `witnessStochGE` economy. `kernel_drop_NEGATIVE` drops kernel membership at the zero-hours state; the infinite path leg is then false. Hollow/disconnected legs named: the viability path and the stochastic exhaustion leg concern unidentified tuples, and `θ`, `p` occur only in hypotheses.

**Status: PARTIAL (COMPOSE). Infinite viability and stochastic clearing joined, not identified.**
-/

namespace InfiniteViabilityStochastic

/-- **Headline (COMPOSE, PARTIAL).** Infinite derived viability
path from kernel membership, plus stochastic factor exhaustion. -/
theorem infinite_viability_stochastic_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    (∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            (P := P) par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (state t) (sel t) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
          (state t) (state (t + 1))) ∧
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) :=
  ⟨(WholeDomainSuccessorClosure.mem_kernel_iff_path (P := P)
      par menu b s).mp hs, fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2⟩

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

/-- Concrete stochastic economy for the strict witness: one
shock state, one household type, unit stocks on every history,
`α = β = δ = 1/2`, `γ = δc = 1/4`. -/
noncomputable def witnessStochGE :
    StochasticWorkerOwnerGEPartialDepreciation.StochGE
      (Fin 1) (Fin 1) where
  tech :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      A := fun _ => 1
      hA := fun _ => by norm_num
      δw := fun _ => 1 / 4
      δr := fun _ => 0
      δo := fun _ => 0
      hδ := fun _ => by norm_num }
  demand :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      e := fun _ => 1
      he := fun _ => by norm_num }
  α := 1 / 2
  γ := 1 / 4
  β := 1 / 2
  δ := 1 / 2
  δc := 1 / 4
  K0 := 1
  H :=
    { ℓ := fun _ => 1
      k0 := fun _ => 1
      ℓ_nonneg := fun _ => by norm_num
      k0_nonneg := fun _ => by norm_num
      has := fun _ => Or.inl (by norm_num)
      ℓ_sum := by simp
      k0_sum := by simp }
  K := fun _ _ => 1
  Kc := fun _ _ => 1
  L := fun _ _ => 1
  C := fun _ _ => 1

/-- **Strict witness.** The headline at the kernel witness tuple
and `witnessStochGE`, with `θ = 1/2` and `p = 1`. -/
theorem headline_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      (∃ (state : ℕ →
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
          EndogenousFiniteHorizonExistence.Step' (P := Unit) par
            (sel t) (state t) (state (t + 1))) ∧
      (∀ h t,
          ComputeAugmentedProduction.rentC
              (witnessStochGE.tech.A (h t)) witnessStochGE.α
              witnessStochGE.γ (witnessStochGE.K h t)
              (witnessStochGE.L h t) (witnessStochGE.C h t)
            * witnessStochGE.K h t
          + ComputeAugmentedProduction.wageC
              (witnessStochGE.tech.A (h t)) witnessStochGE.α
              witnessStochGE.γ (witnessStochGE.K h t)
              (witnessStochGE.L h t) (witnessStochGE.C h t)
            * witnessStochGE.L h t
          + ComputeAugmentedProduction.rC
              (witnessStochGE.tech.A (h t)) witnessStochGE.α
              witnessStochGE.γ (witnessStochGE.K h t)
              (witnessStochGE.L h t) (witnessStochGE.C h t)
            * witnessStochGE.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath
              witnessStochGE h t) := by
  obtain ⟨par, menu, b, s0, hs0, -, -, -⟩ :=
    WholeDomainSuccessorClosure.kernel_nonempty_witness
  exact ⟨par, menu, b, s0,
    infinite_viability_stochastic_PARTIAL par menu b s0 hs0
      witnessStochGE (θ := 1 / 2) (p := 1) (by norm_num)
      (by norm_num) (by norm_num)
      (fun _ _ => by norm_num [witnessStochGE])
      (fun _ _ => by norm_num [witnessStochGE])
      (fun _ _ => by norm_num [witnessStochGE])⟩

/-- **Strict NEGATIVE.** Kernel membership dropped at the
zero-hours state in the witness economy: no infinite derived
path starts there, so the headline path leg is false. -/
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
          EndogenousFiniteHorizonExistence.Step' (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            (sel t) (state t) (state (t + 1)) := by
  refine ⟨feasible_not_selected_NEGATIVE.1, fun hpath => ?_⟩
  exact feasible_not_selected_NEGATIVE.1
    ((WholeDomainSuccessorClosure.mem_kernel_iff_path (P := Unit)
      EndogenousFiniteHorizonExistence.stationaryParams
      EndogenousDateConsistency.witnessMenu
      EndogenousDateConsistency.witnessBounds
      WholeDomainSuccessorClosure.zeroHoursState).mpr hpath)


end InfiniteViabilityStochastic

#print axioms InfiniteViabilityStochastic.infinite_viability_stochastic_PARTIAL
#print axioms InfiniteViabilityStochastic.feasible_not_selected_NEGATIVE
#print axioms InfiniteViabilityStochastic.witness_concrete
#print axioms InfiniteViabilityStochastic.witnessStochGE
#print axioms InfiniteViabilityStochastic.headline_witness
#print axioms InfiniteViabilityStochastic.kernel_drop_NEGATIVE
