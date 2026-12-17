/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import WholeDomainSuccessorClosure
import StochasticWorkerOwnerGEPartialDepreciation
import EndToEnd

/-!
# Closure capstone (Stage 1716)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `closure_capstone_PARTIAL` conjoins kernel existence (1708 leg), stochastic factor exhaustion (1193) and Stage 1028 ten components. Honest label PARTIAL: paths not identified (1700), κ/s not derived on path (1712), retained/institutional coordinates supplied relative to admissibility/split (1701/1702), price at unit-cost pin, supergradients interior-only (1634), no unconditional joint fixed point.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible-not-selected (1324).

**Non-vacuity.** Kernel nonempty witness.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the stationary witness tuple, concrete `witnessStochGE` and concrete `witnessEconomy`. `simplex_drop_NEGATIVE` drops the validity simplex hypothesis on initial shares; the unique-equilibrium component fails. Hollow/disconnected legs named: kernel existence, stochastic exhaustion and the ten components concern unidentified tuples, and `θ`, `p` occur only in hypotheses.

**Status: PARTIAL (COMPOSE capstone). Every gap in the headline doc remains; quoting without them overclaims.**
-/

namespace ClosureCapstone

/-- **Headline (COMPOSE, PARTIAL capstone).** Kernel existence,
stochastic exhaustion and Stage 1028 components, not identified
with each other. -/
theorem closure_capstone_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (e : ProductiveOwnershipEconomy I) (Ve : e.Valid)
    (hl : e.lam < 1) :
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T, eq.eq.state 0 = s0) ∧
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) ∧
    (EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧
      EndToEnd.RepresentativePlanner e) := by
  obtain ⟨hfin, -⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_exists (P := P)
      par V menu b (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
      (WholeDomainSuccessorClosure.kernel_good (P := P) par menu b)
      s0 hs0 hbK hbKc
  exact ⟨fun T => by obtain ⟨eq, h0, -⟩ := hfin T; exact ⟨eq, h0⟩,
    fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2, EndToEnd.productive_ownership Ve hl⟩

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
shock state, one household type, unit stocks, `α = β = δ = 1/2`,
`γ = δc = 1/4`. -/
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

/-- Concrete one-type economy for the strict witness. -/
noncomputable def witnessEconomy :
    ProductiveOwnershipEconomy (Fin 1) where
  μ := fun _ => 1
  φ := fun _ => 1
  m := fun _ => 0
  κ := fun _ => 1 / 2
  i0 := 0
  A := 1
  α := 1 / 2
  δ := 1 / 2
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := fun _ => 1

/-- Validity of `witnessEconomy`, field by field. -/
theorem witnessEconomy_valid : witnessEconomy.Valid :=
  ⟨fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    ⟨fun _ => by norm_num [witnessEconomy],
      by simp [witnessEconomy]⟩⟩

/-- **Strict witness.** The headline at the stationary witness
tuple, `witnessStochGE` and `witnessEconomy`. -/
theorem headline_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      (∀ T : ℕ, ∃ eq :
          DeterministicEndogenousEquilibrium.DeterministicEquilibrium
            (P := Unit) par menu b T, eq.eq.state 0 = s0) ∧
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
              witnessStochGE h t) ∧
      (EndToEnd.OutputDerived witnessEconomy ∧
        EndToEnd.UniqueEquilibrium witnessEconomy ∧
        EndToEnd.IssuanceFinances witnessEconomy ∧
        EndToEnd.StationaryUnique witnessEconomy ∧
        EndToEnd.GlobalConvergence witnessEconomy ∧
        EndToEnd.ShareFloor witnessEconomy ∧
        EndToEnd.PatientRamsey witnessEconomy ∧
        EndToEnd.BalancedGrowth witnessEconomy ∧
        EndToEnd.StationaryPlanner witnessEconomy ∧
        EndToEnd.RepresentativePlanner witnessEconomy) := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, -, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hs0k : s0 ∈
      WholeDomainSuccessorClosure.SuccessorViabilityKernel
        (P := Unit) par menu b :=
    WholeDomainSuccessorClosure.kernel_maximal (P := Unit)
      par menu b Good hGood hs0
  exact ⟨par, menu, b, s0,
    closure_capstone_PARTIAL par V menu b s0 hs0k hbK hbKc
      witnessStochGE (θ := 1 / 2) (p := 1) (by norm_num)
      (by norm_num) (by norm_num)
      (fun _ _ => by norm_num [witnessStochGE])
      (fun _ _ => by norm_num [witnessStochGE])
      (fun _ _ => by norm_num [witnessStochGE])
      witnessEconomy witnessEconomy_valid
      (by norm_num [witnessEconomy])⟩

/-- **Strict NEGATIVE.** Validity simplex hypothesis dropped:
initial shares `fun _ => 2`. The unique-equilibrium component
of the headline conclusion is false. -/
theorem simplex_drop_NEGATIVE :
    ¬ VotedOwnership.Simplex
        ({ witnessEconomy with x0 := fun _ => (2 : ℝ) }.x0) ∧
      ¬ EndToEnd.UniqueEquilibrium
        { witnessEconomy with x0 := fun _ => (2 : ℝ) } := by
  refine ⟨by norm_num [VotedOwnership.Simplex], fun h => ?_⟩
  obtain ⟨K, L, w, r, γ, ℓ, x, hE, -, hx0⟩ := h.1
  have hsum := (hE.simplex 0).2
  rw [hx0] at hsum
  simp at hsum


end ClosureCapstone

#print axioms ClosureCapstone.closure_capstone_PARTIAL
#print axioms ClosureCapstone.feasible_not_selected_NEGATIVE
#print axioms ClosureCapstone.witness_concrete
#print axioms ClosureCapstone.witnessStochGE
#print axioms ClosureCapstone.witnessEconomy
#print axioms ClosureCapstone.witnessEconomy_valid
#print axioms ClosureCapstone.headline_witness
#print axioms ClosureCapstone.simplex_drop_NEGATIVE
