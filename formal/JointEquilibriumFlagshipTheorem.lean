/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FinalCapstone
import JointEndogenousEquilibriumCapstone

/-!
# Joint equilibrium flagship theorem (Stage 1665): restatement of Stage 1290 plus composition with the Stage 1656 capstone

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1665: `JointEquilibriumFlagshipTheorem`, integrated into
the formal library and published in v2.33. Classified
BRIDGE by the overlap audit. Honest title: this file is a
restatement of Stage 1290 `FinalCapstone.final_capstone`, plus, in
`joint_equilibrium_flagship_with_capstone_PARTIAL`, an explicit
composition of that restatement with the Stage 1656 capstone
`JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL`,
which is imported and applied in that theorem's proof. It is not a
new equilibrium theorem. Stages 1657--1664 are not imported or
composed here. The Stage 1290 package tuple and the Stage 1656
kernel-selected tuple are separate supplied objects in the composed
theorem: no identification between them is supplied or claimed, and
that identification, with the Stage 1656 PARTIAL residuals in the
table below, remains OPEN.

**Headline.** `joint_equilibrium_flagship_PARTIAL` states, in one
paper-ready statement at one package `A`, the regime facts
`0 < A.γ`, `0 ≤ A.lam`, `A.lam < 1` and every leg of
`FinalCapstone.final_capstone A`: ownership successor on the
simplex above its positive floor; governed equilibrium existence
with subgame perfection at realised shares; infinite endogenous
equilibrium at unit-cost price with derived transversality;
pathwise-consistent stochastic context with bounded infinite
equilibrium and invariant grid law; the issuance floor never
binding at an interior fixed point; mixed stationary voting
equilibrium; the amendment cycle stationary, recurrent and never
settling; and entrenchment absorption with non-paralysis and no
single decisive holder. Assembly only: no leg is proved here that
an earlier stage did not prove, and the conjunction format is the
Stage 1290 format, which the Stage 1656 Gate D rule explicitly
does not accept as joint-equilibrium closure by itself.

**Composed theorem.** `joint_equilibrium_flagship_with_capstone_PARTIAL`
states the conjunction of the two named conclusions explicitly: the
full Stage 1290 flagship conclusion at the supplied package `A`
(regime facts and every leg), and the full Stage 1656 capstone
conclusion at supplied parameters, validity, menu, bounds and a
kernel-selected initial state (kernel good and maximal, one
deterministic tuple at every finite horizon with all same-date legs,
and the infinite reproducing path). Its proof applies
`joint_equilibrium_flagship_PARTIAL` and the Stage 1656 headline.
Because the two sides are stated at independent type indices and
independent supplied objects, the conjunction is composition, not
identification: it does not show that the Stage 1290 tuple is the
Stage 1656 tuple. That identification is OPEN, as are the Stage 1656
residuals.

**Supplied vs derived, with the boundary atlas.**

| Object | Status in this stage |
| --- | --- |
| Assumption package `A`: ownership, infinite-horizon and stochastic packages, governance game and compatibility, grant/floor constants, Markov governance and entrenchment data | Supplied (Stage 1290 `FinalAssumptions` fields) |
| Grant/floor regime `0 < A.γ`, `0 ≤ A.lam < 1` | Supplied fields of `A`, restated in the headline so the regime cannot be dropped when quoting it; the concentration regime at sale fraction one is excluded, not conjoined |
| Every headline leg listed above | Derived (Stage 1290 `final_capstone` in the headline proof) |
| Stage 1656 common fixed point in the Stage 1024 economy | Imported and composed in `joint_equilibrium_flagship_with_capstone_PARTIAL`, at its own supplied parameters, validity, menu, bounds and kernel-selected initial state; still PARTIAL, conditional on kernel selection, with household fractions identified only up to scale, supergradients discharged only on the interior subclass, price at the unit-cost pin, supplied saving-share and non-labour-income fields, and the stochastic leg unidentified with the deterministic tuple. Identification of the Stage 1656 tuple with the Stage 1290 package tuple is OPEN and not claimed |
| Governance, claim-conversion power, contestability, multi-sector, heterogeneous and post-wage generality (Stages 1657--1662) | Not composed here; integrated stages, each with its own supplied-vs-derived table and label |
| Identification and falsifiers (Stage 1664) | Not composed here; the flagship prediction is falsifiable only through that stage's observed-income contrapositives and separator data |
| Comparative debt-versus-ownership claim (dropped Stage 1663) | DROP-DUPLICATE per the overlap audit: matched comparison already proved at Stages 1293, 1302 and 1410. Folded into this boundary table only; no comparative superiority is claimed by the flagship |
| Release (dropped Stage 1666, Gate E) | DROP-DUPLICATE as a theorem stage per the overlap audit; scalar release gates already exist at Stages 1366 and 1416. Gate E is a process checklist and is not discharged by this file: green full build, zero warnings, axiom audit, manifest and documentation sync, identity verification and DOI all remain to be earned at release time, after Gate D closes with its label earned |
| Unconditional joint endogenous equilibrium with saving share, household fractions, non-labour incomes, returns and supergradients all derived | Not claimed; quoting this flagship without the regime facts and the Stage 1656 residuals overclaims by exactly those items |

**Boundary corollary, not a dropped-hypothesis NEGATIVE.** `flagship_boundary_corollary` is the
negative atlas in miniature at the same package `A` as the
headline, whose ownership-simplex and floor legs are composed
into the NEGATIVE statement itself: at that same package the
grant/floor regime excludes the concentration boundary
`A.lam = 1`, and the amendment cycle does not settle, so no date
exists after which the constitution is constant. A flagship
quoted as convergence to a settled constitution, or at full
pro-rata sale, is false in this regime. Hollow test: the
headline is a repackaging of Stage 1290 `final_capstone` plus
regime fields of `A`; no leg is strengthened here, which is why
the status stays PARTIAL (BRIDGE) and Stage 1656 closure remains
OPEN as tabled.

**Non-vacuity.** `witness_concrete` reuses Stage 1290
`final_capstone_witness` and applies the headline at that
package, exhibiting the grant/floor regime facts there: the
assumption package is inhabited at two holders and two states,
the ownership successor split is `![3 / 8, 5 / 8]` above its
floor, the infinite equilibrium price is `1`, and the governance
constitution actually moves at date zero. The headline
hypothesis is therefore inhabited, not only its legs separately.

**Status: PARTIAL (BRIDGE), with OPEN residuals.** The Stage 1290
restatement, its negative boundary, and the explicit conjunction
with the Stage 1656 capstone conclusion are proved as stated. This
is not a new equilibrium theorem and not Stage 1656 closure: Gate D
remains conditional on the residuals tabled above, the two tuples
are not identified, Stages 1657--1664 are not composed here, and
dropped Stages 1663 and 1666 add no formal content. Integrated and
published in v2.33 with this PARTIAL label.
-/

namespace JointEquilibriumFlagshipTheorem

/-- **Headline (BRIDGE, PARTIAL).** Paper-ready flagship assembly:
the grant/floor regime facts and every leg of Stage 1290
`FinalCapstone.final_capstone` at one supplied package `A`. No
leg beyond Stage 1290 is proved here, and the Stage 1656 PARTIAL
residuals in the header table are not discharged. -/
theorem joint_equilibrium_flagship_PARTIAL
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G)) :
    0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1 ∧
    (VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor A.own.par A.own.con
          A.γ A.own.x0)
      ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card I : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i)
    ∧ (∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P := P)
          A.inf.par A.inf.b A.game,
        ge.eq.state 0 = A.s0 ∧
        AmendmentBackwardInduction.SubgamePerfect
          (GovernedEconomyFinite.realisedGame A.game
            ge.eq.state)
          (AmendmentBackwardInduction.govPath
            (GovernedEconomyFinite.realisedGame A.game
              ge.eq.state)
            (ge.eq.state 0).constitution
            (ge.eq.state 0).access) ∧
        ∀ i : I,
          AmendmentBackwardInduction.govValue
              (GovernedEconomyFinite.realisedGame A.game
                ge.eq.state)
              A.game.horizon 0 (ge.eq.state 0).constitution
              (ge.eq.state 0).access i
            = ∑ s ∈ Finset.range A.game.horizon,
                A.game.discount ^ s
                  * GovernanceFeedbackAndAmendment.amendmentPayoff A.game.menu
                      (ge.eq.state s).x
                      (AmendmentBackwardInduction.govPath
                        (GovernedEconomyFinite.realisedGame
                          A.game ge.eq.state)
                        (ge.eq.state 0).constitution
                        (ge.eq.state 0).access (s + 1)).1 i)
    ∧ (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
            A.inf.par A.inf.menu A.inf.b,
        infEq.state = A.inf.B.state ∧
        infEq.sel = A.inf.B.sel ∧
        (∀ t, infEq.price t =
          JointComputeFactorChoice.unitCost A.inf.par.q
            A.inf.par.a) ∧
        ∀ i, TransversalityNoBubble.HouseholdTVC A.inf.par
          A.inf.menu A.inf.b infEq i)
    ∧ (StochasticContextFromChoices.PathwiseConsistent
          A.stoch.par A.stoch.b A.stoch.sd
        ∧ (∃ eq :
              StochasticCRRAInfinite.InfiniteEquilibrium
                A.stoch.E,
            (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : S),
                |eq.x t s|
                  ≤ 2 * (Fintype.card I : ℝ) * A.stoch.B)
        ∧ ∃ μ : SG × G → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel
                  A.stoch.tech A.stoch.policy A.stoch.grid) μ
            ∧ ∀ B' : ℝ,
                (∀ g : G, |A.stoch.grid.point g| ≤ B') →
                |∑ a : SG × G,
                    μ a * A.stoch.grid.point a.2| ≤ B')
    ∧ (∀ (β x : I → ℝ), (∀ i, 0 < β i) →
          VotedOwnership.Simplex x → (∀ i, 0 < x i) →
          ConstrainedShares.stepK A.γ A.lam β x = x →
          ∀ i, IssuanceFloorFixedPoint.floorOf (I := I)
            A.γ A.lam < x i)
    ∧ Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium A.govW A.govQ
        A.govProp A.govPay A.govBeta)
    ∧ ((∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
            MarkovGovernance.cyclePropG
            MarkovGovernance.cyclePayG A.govBeta,
          (∀ c, eq.p c = 1) ∧
            eq.V = InfiniteAmendmentCycles.cycleValueβ
              A.govBeta) ∧
        (∀ t, InfiniteAmendmentCycles.cyclePath (t + 3)
          = InfiniteAmendmentCycles.cyclePath t) ∧
        (∀ c : Fin 3, ∀ T : ℕ, ∃ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t = c) ∧
        ¬ ∃ T : ℕ, ∀ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t
            = InfiniteAmendmentCycles.cyclePath T)
    ∧ (Entrenchment.Absorbing A.entC ∧
        (∀ t : ℕ, Entrenchment.NonParalysing (A.entX t)
          A.entQ) ∧
        ∀ t : ℕ, ∀ i : I,
          ¬ VotingPower.Decisive (A.entX t) A.entQ
            (Finset.univ \ {i})) := by
  obtain ⟨hown, hgov, hinf, hstoch, hfloor, hmixed, hcycle,
    hentrench⟩ := FinalCapstone.final_capstone A
  exact ⟨A.hγ, A.hlam0, A.hlam1, hown, hgov, hinf, hstoch, hfloor,
    hmixed, hcycle, hentrench⟩

/-- **Composed flagship (BRIDGE, PARTIAL, OPEN residuals).** The
conjunction, stated explicitly, of the Stage 1290 flagship
conclusion at the supplied package `A` and the Stage 1656 capstone
conclusion at supplied parameters, validity, menu, bounds and a
kernel-selected initial state. The proof applies
`joint_equilibrium_flagship_PARTIAL` and
`JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL`.
The two tuples are not identified with each other; that
identification and the Stage 1656 residuals remain OPEN. -/
theorem joint_equilibrium_flagship_with_capstone_PARTIAL
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    {I2 κ2 J2 P2 : Type*}
    [Fintype I2] [DecidableEq I2] [Fintype κ2] [Fintype J2]
    [DecidableEq J2] [Nonempty I2] [Nonempty J2]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G))
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I2 κ2 J2)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I2)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I2 P2 J2)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P2) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1 ∧
    (VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor A.own.par A.own.con
          A.γ A.own.x0)
      ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card I : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i)
    ∧ (∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P := P)
          A.inf.par A.inf.b A.game,
        ge.eq.state 0 = A.s0 ∧
        AmendmentBackwardInduction.SubgamePerfect
          (GovernedEconomyFinite.realisedGame A.game
            ge.eq.state)
          (AmendmentBackwardInduction.govPath
            (GovernedEconomyFinite.realisedGame A.game
              ge.eq.state)
            (ge.eq.state 0).constitution
            (ge.eq.state 0).access) ∧
        ∀ i : I,
          AmendmentBackwardInduction.govValue
              (GovernedEconomyFinite.realisedGame A.game
                ge.eq.state)
              A.game.horizon 0 (ge.eq.state 0).constitution
              (ge.eq.state 0).access i
            = ∑ s ∈ Finset.range A.game.horizon,
                A.game.discount ^ s
                  * GovernanceFeedbackAndAmendment.amendmentPayoff A.game.menu
                      (ge.eq.state s).x
                      (AmendmentBackwardInduction.govPath
                        (GovernedEconomyFinite.realisedGame
                          A.game ge.eq.state)
                        (ge.eq.state 0).constitution
                        (ge.eq.state 0).access (s + 1)).1 i)
    ∧ (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
            A.inf.par A.inf.menu A.inf.b,
        infEq.state = A.inf.B.state ∧
        infEq.sel = A.inf.B.sel ∧
        (∀ t, infEq.price t =
          JointComputeFactorChoice.unitCost A.inf.par.q
            A.inf.par.a) ∧
        ∀ i, TransversalityNoBubble.HouseholdTVC A.inf.par
          A.inf.menu A.inf.b infEq i)
    ∧ (StochasticContextFromChoices.PathwiseConsistent
          A.stoch.par A.stoch.b A.stoch.sd
        ∧ (∃ eq :
              StochasticCRRAInfinite.InfiniteEquilibrium
                A.stoch.E,
            (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : S),
                |eq.x t s|
                  ≤ 2 * (Fintype.card I : ℝ) * A.stoch.B)
        ∧ ∃ μ : SG × G → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel
                  A.stoch.tech A.stoch.policy A.stoch.grid) μ
            ∧ ∀ B' : ℝ,
                (∀ g : G, |A.stoch.grid.point g| ≤ B') →
                |∑ a : SG × G,
                    μ a * A.stoch.grid.point a.2| ≤ B')
    ∧ (∀ (β x : I → ℝ), (∀ i, 0 < β i) →
          VotedOwnership.Simplex x → (∀ i, 0 < x i) →
          ConstrainedShares.stepK A.γ A.lam β x = x →
          ∀ i, IssuanceFloorFixedPoint.floorOf (I := I)
            A.γ A.lam < x i)
    ∧ Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium A.govW A.govQ
        A.govProp A.govPay A.govBeta)
    ∧ ((∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
            MarkovGovernance.cyclePropG
            MarkovGovernance.cyclePayG A.govBeta,
          (∀ c, eq.p c = 1) ∧
            eq.V = InfiniteAmendmentCycles.cycleValueβ
              A.govBeta) ∧
        (∀ t, InfiniteAmendmentCycles.cyclePath (t + 3)
          = InfiniteAmendmentCycles.cyclePath t) ∧
        (∀ c : Fin 3, ∀ T : ℕ, ∃ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t = c) ∧
        ¬ ∃ T : ℕ, ∀ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t
            = InfiniteAmendmentCycles.cyclePath T)
    ∧ (Entrenchment.Absorbing A.entC ∧
        (∀ t : ℕ, Entrenchment.NonParalysing (A.entX t)
          A.entQ) ∧
        ∀ t : ℕ, ∀ i : I,
          ¬ VotingPower.Decisive (A.entX t) A.entQ
            (Finset.univ \ {i}))) ∧
    (EndogenousFiniteHorizonExistence.GoodStates (P := P2) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I2 P2 J2),
      EndogenousFiniteHorizonExistence.GoodStates (P := P2) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
        par menu b) ∧
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P2) par menu b T,
      eq.eq.state 0 = s0 ∧
      ∀ t : ℕ, t < T →
        DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
          = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
        FirmComputeInvestmentFunding.Funding
          (EndogenousDateConsistency.savingsAt par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.sel t).retained (eq.eq.sel t).alloc
          (DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)) ∧
        eq.eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a ∧
        par.θ * EndogenousDateConsistency.expenditureAt par
            (eq.eq.state t) (eq.eq.sel t)
          = par.γ * EndogenousDateConsistency.outputAt par
            (eq.eq.state t) (eq.eq.sel t) ∧
        VotedOwnership.Simplex (eq.eq.state t).x ∧
        (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
        (eq.eq.sel t).L
          = EndogenousLabourAndHours.labourMap par
              (eq.eq.state t).toDynamicState
              (EndogenousDateConsistency.computeQty par
                (eq.eq.state t) (eq.eq.sel t).L)
              (eq.eq.sel t).L ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.state t).toDynamicState (eq.eq.price t) ∧
        (eq.eq.state t)
          ∈ InvariantDomainAndTruncation.InvariantStates (P := P2)
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P2) par b
          (eq.eq.state t) (eq.eq.sel t) ∧
        (eq.eq.state (t + 1)).K
          = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).Kc
          = (1 - DynamicComputeEquilibriumState.outflowRate par)
              * (eq.eq.state t).Kc
            + FundingPortfolioAndGoodsClosure.invCOf par.ph
                (FundingPortfolioAndGoodsClosure.fundsOf
                  (EndogenousDateConsistency.savingsAt par
                    (eq.eq.state t) (eq.eq.sel t))
                  (eq.eq.sel t).retained)
                (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).x
          = ConstrainedShares.stepK (eq.eq.sel t).γi
              (eq.eq.sel t).lamUsed par.κ (eq.eq.state t).x) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I2 P2 J2)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J2),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈
          InvariantDomainAndTruncation.InvariantStates (P := P2) par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P2) par b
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
        EndogenousFiniteHorizonExistence.Step' (P := P2) par (sel t)
          (state t) (state (t + 1))) :=
  ⟨joint_equilibrium_flagship_PARTIAL A,
    JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL
      par V menu b s0 hs0 hbK hbKc⟩

/-- **NEGATIVE (same model).** At the same package `A` where the
flagship headline gives the ownership successor on the simplex
above its floor, the regime excludes the concentration boundary
and the amendment cycle never settles: no constant constitution
date exists in this regime. -/
theorem flagship_boundary_corollary
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G)) :
    A.lam ≠ 1 ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t
        = InfiniteAmendmentCycles.cyclePath T) ∧
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor A.own.par A.own.con
          A.γ A.own.x0)
      ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card I : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i := by
  have h := joint_equilibrium_flagship_PARTIAL A
  obtain ⟨-, -, -, -, -, -, hcycle, -⟩ :=
    FinalCapstone.final_capstone A
  exact ⟨ne_of_lt h.2.2.1, hcycle.2.2.2, h.2.2.2.1⟩

/-- **Non-vacuity witness.** Stage 1290 `final_capstone_witness`
with the flagship headline applied at that package: the package
is inhabited at two holders and two states in the grant/floor
regime, with successor split `![3 / 8, 5 / 8]`, unit infinite
price and a constitution that moves at date zero. -/
theorem witness_concrete :
    ∃ A : FinalCapstone.FinalAssumptions (S := Fin 2) (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
        (G := Fin 3),
      (0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1) ∧
      OwnershipShareMap.shareSuccessor A.own.par A.own.con A.γ
          A.own.x0 = ![3 / 8, 5 / 8] ∧
      (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card (Fin 2) : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i) ∧
      (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
            A.inf.par A.inf.menu A.inf.b,
        ∀ t, infEq.price t = 1) ∧
      A.stoch.B = 5 ∧
      A.s0.x = ![1 / 2, 1 / 2] ∧
      (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame A.game
            (fun _ => FinalCapstone.witnessState2)) 0 1 A.s0.constitution
          A.s0.access).1 = FinalCapstone.gov2C1 ∧
      FinalCapstone.gov2C1 ≠ A.s0.constitution := by
  obtain ⟨A, hsucc, hfloor, hprice, hB, hs0, hgov, hne⟩ :=
    FinalCapstone.final_capstone_witness
  have h := joint_equilibrium_flagship_PARTIAL A
  exact ⟨A, ⟨h.1, h.2.1, h.2.2.1⟩, hsucc, hfloor, hprice, hB.1,
    hs0, hgov, hne⟩

end JointEquilibriumFlagshipTheorem

#print axioms JointEquilibriumFlagshipTheorem.joint_equilibrium_flagship_PARTIAL
#print axioms JointEquilibriumFlagshipTheorem.joint_equilibrium_flagship_with_capstone_PARTIAL
#print axioms JointEquilibriumFlagshipTheorem.flagship_boundary_corollary
#print axioms JointEquilibriumFlagshipTheorem.witness_concrete
