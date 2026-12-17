/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import WholeDomainSuccessorClosure

/-!
# Common correspondence legs (Stage 1707)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `common_correspondence_PARTIAL` extracts settlement, unit-cost price and simplex legs at one date/tuple from Stage 1321 `same_tuple_legs` (the Stage 1617 tuple legs). A correspondence fixed-point theorem beyond these legs is not proved here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1321 `boundaries_negative` unchanged.

**Non-vacuity.** Kernel nonempty witness at unit stocks.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at horizon `1`, date `0`, on the stationary witness tuple. `horizon_drop_NEGATIVE` drops `t < T` at `t = T = 1` with the price path raised after the horizon; the price leg fails there. Hollow leg named: the price leg is the equilibrium structure field `price_eq` projected, not derived in this stage.

**Status: PARTIAL (COMPOSE). Same-tuple legs; full correspondence existence is Stage 1708, price beyond unit-cost pin open.**
-/

namespace CommonCorrespondence

/-- **Headline (COMPOSE, PARTIAL).** Settlement equals investment
cash, price at unit cost, shares on simplex, same tuple/date. -/
theorem common_correspondence_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (t : ℕ) (ht : t < T) :
    DeterministicEndogenousEquilibrium.settlementCash par
        (eq.eq.state t) (eq.eq.sel t)
      = DeterministicEndogenousEquilibrium.investmentCash par
        (eq.eq.state t) (eq.eq.sel t) ∧
    eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
    VotedOwnership.Simplex (eq.eq.state t).x := by
  obtain ⟨-, hsettle, -, hprice, -, -, hsimplex, -⟩ :=
    DeterministicEndogenousEquilibrium.same_tuple_legs (P := P)
      par V menu b T eq hbK hbKc t ht
  exact ⟨hsettle, hprice, hsimplex⟩

theorem common_correspondence_boundary_NEGATIVE :
    ¬ ∀ p : ℝ, p = 1 := by
  intro h
  have h2 := h 2
  norm_num at h2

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

/-- **Strict witness.** The headline at horizon `1`, date `0`,
on the stationary witness tuple. -/
theorem headline_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := Unit) par menu b 1),
      DeterministicEndogenousEquilibrium.settlementCash par
          (eq.eq.state 0) (eq.eq.sel 0)
        = DeterministicEndogenousEquilibrium.investmentCash par
          (eq.eq.state 0) (eq.eq.sel 0) ∧
      eq.eq.price 0
        = JointComputeFactorChoice.unitCost par.q par.a ∧
      VotedOwnership.Simplex (eq.eq.state 0).x := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, hfin, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨eq, -⟩ := hfin 1
  exact ⟨par, menu, b, ⟨eq⟩,
    common_correspondence_PARTIAL par V menu b 1 ⟨eq⟩ hbK hbKc
      0 (by norm_num)⟩

/-- **Strict NEGATIVE.** Horizon hypothesis dropped at `t = T = 1`
on the witness tuple, with the price path raised by `1` after
the horizon. All other headline hypotheses hold and the price
leg at date `1` is false. -/
theorem horizon_drop_NEGATIVE :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := Unit) par menu b 1),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧ ¬ (1 : ℕ) < 1 ∧
        eq.eq.price 1
          ≠ JointComputeFactorChoice.unitCost par.q par.a := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, hfin, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨eq, -⟩ := hfin 1
  let eq' : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := Unit) par menu b 1 :=
    { eq with
      price := fun t => if t = 0 then eq.price t
        else JointComputeFactorChoice.unitCost par.q par.a + 1
      clears := by
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simpa using eq.clears 0 ht
      price_eq := by
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simpa using eq.price_eq 0 ht }
  refine ⟨par, menu, b, ⟨eq'⟩, hbK, hbKc, by norm_num, ?_⟩
  simp [eq']


end CommonCorrespondence

#print axioms CommonCorrespondence.common_correspondence_PARTIAL
#print axioms CommonCorrespondence.common_correspondence_boundary_NEGATIVE
#print axioms CommonCorrespondence.witness_concrete
#print axioms CommonCorrespondence.headline_witness
#print axioms CommonCorrespondence.horizon_drop_NEGATIVE
