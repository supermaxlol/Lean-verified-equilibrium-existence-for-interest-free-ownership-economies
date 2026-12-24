/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InfiniteReproducingEconomy
import PostWageGeneralEquilibrium
import WholeDomainSuccessorClosure

/-!
# Post-wage dynamic equilibrium capstone (Stage 1446) -- composed, PARTIAL

**Status: PARTIAL.**

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1446.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft was removed and this file was only a bridge/interface
restating Stage 1331. It now also carries a composed headline whose proof
imports and applies component theorems at one economy object. The old
bridge corollary is kept, named as a corollary, below the headline.

**Composed headline.**
`post_wage_dynamic_equilibrium_composed_PARTIAL`: for one
`InfiniteReproducingEconomy` object `E`, the legs in
`ComposedCapstoneLegs E` are derived in the proof by applying, at that
same `E`:

* Stage 1331 `InfiniteReproducingEconomy.finite_restriction_eq_infinite`
  (finite restrictions equal the infinite path at every horizon/date);
* Stage 1331 `InfiniteReproducingEconomy.same_tuple_legs` at every date
  (domain, derived regime, date consistency, clearing selection, unit-cost
  price, production, spending share, portfolio best response and required
  allocation, labour aggregation and fixed point, both accumulations,
  ownership step on the simplex, operator supply best response);
* Stage 1331 `InfiniteReproducingEconomy.limit_is_stationary_tuple`
  (componentwise convergence to the stationary tuple, exact replacement
  there, share-step fixed point and spending share there);
* Stage 1331 `InfiniteReproducingEconomy.composition_1317_1321_1330`
  (Stage 1317 canonical lift under its coherence hypothesis, Stage 1321
  settlement equals investment with funding at every date, Stage 1330
  geometric convergence under its `DerivedBasin` identification
  hypotheses; those two hypotheses stay explicit inside the leg because
  no theorem here derives a coherent register/claims pair or a
  `DerivedBasin` for a general basin path);
* Stage 1331 `InfiniteReproducingEconomy.ownership_grant_limit`, under
  its explicit named hypotheses `0 < γ`, `0 ≤ lam`, `lam < 1`, constant
  issuance and rule along the path, and
  `E.A.par.κ = OwnershipShareMap.weightsOf E.A.par` (grant-regime
  ownership limit identified with the stationary shares, with floor).
  These hypotheses are not discharged: the witness economy has zero
  issuance, so the ownership leg is conditional, not instantiated;
* Stage 1441
  `PostWageGeneralEquilibrium.supplied_good_set_bridge_corollary`
  applied at `E.A.par`, `E.A.menu`, `E.A.b` with
  `Good := Set.range E.inf.state` and `s0 := E.inf.state 0`. The
  `GoodStates` hypothesis is proved in the proof from
  `E.inf.inDomain`, `E.inf.regime` and `E.inf.steps`, and
  `ParamsValid`, `0 < b.Kmin`, `0 ≤ b.Kcmin` are `E.A.V`, `E.A.hbK`,
  `E.A.hbKc`. This is the new join: deterministic finite equilibria at
  every horizon and an infinite deterministic path starting at this
  economy's initial state. The existential path in that leg is not
  identified with `E.inf.state` by the Stage 1441 statement, so that
  identification is not claimed.

**Witness.** `composed_headline_witness` and `witness_concrete` apply
the composed headline to the concrete economy from
`InfiniteReproducingEconomy.infinite_reproducing_witness` (labour
`1 / 4`, unit stationary stocks). The conditional ownership hypotheses
are not instantiated at that economy, as stated above.

**NEGATIVEs.** `initial_state_outside_good_set_NEGATIVE` applies Stage
1441's NEGATIVE: dropping the named hypothesis `s0 ∈ Good` (all other
Stage 1441 hypotheses held) makes the deterministic-existence conclusion
fail. `feasible_not_viable_NEGATIVE` applies Stage 1324
`WholeDomainSuccessorClosure.feasible_not_viable_kernel`: a
domain-feasible zero-hours state is outside the viability kernel, so the
economy cannot be started from an arbitrary feasible state.
`replacement_shortfall_boundary_corollary` records the replacement
boundary from `InfiniteReproducingEconomy.boundaries_negative`.

**Supplied:** the economy object `E` itself, which packages Stage 1276
assumptions (parameters, validity, menu, bounds, stationary tuple,
basin) and the infinite/finite equilibria. Nothing here derives `E`
from primitives, and no post-wage scalar stage is joined: Stages
1442--1445 state their results about transition, income-blend,
capital-transition and reserve systems with no identification theorem
to `E.inf.state`/`E.inf.sel`, so adjoining them would be a glued
conjunction over unrelated objects. That join is OPEN. Also OPEN: a
zero-wage conclusion at this tuple (the witness has labour `1 / 4`),
budget-level viability identified with this economy's dated stocks
(Stage 1331 `viability_criterion` is quantified over budgets with the
economy unused, so it is not a headline leg), and NEGATIVEs dropping
the ownership or convergence hypotheses.

**Changed statements.** Old headline: the single bridge corollary
restating `supplied_infinite_economy_projection_bundle`, with
`witness_concrete` exporting that bundle at the witness economy. New:
`post_wage_dynamic_equilibrium_composed_PARTIAL` proves
`ComposedCapstoneLegs E` by the applications above;
`witness_concrete` now exports the witness numbers together with
`ComposedCapstoneLegs E` obtained by applying the composed headline.
The old bridge corollary and `headline_bridge_witness` are unchanged.

**Status: PARTIAL, with OPEN items** as named above. No joint
equilibrium, empirical or real-economy claim is made beyond the
component theorems' own statements.
-/

namespace PostWageDynamicEquilibriumCapstone

/-- **Composed capstone legs at one economy (PARTIAL).** Each leg is
the conclusion of a named component theorem applied at the same `E`
in `post_wage_dynamic_equilibrium_composed_PARTIAL` below: Stage 1331
finite restriction, same-tuple legs, stationary limit, Stages
1317/1321/1330 composition and conditional ownership grant limit, and
Stage 1441 deterministic existence from `E.inf.state 0`. The Stage
1317 coherence, Stage 1330 `DerivedBasin` identification and ownership
grant hypotheses remain explicit inside their legs; see the module
doc for exactly why they are not discharged. -/
def ComposedCapstoneLegs {I κ J P : Type*} [Fintype I]
    [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) : Prop :=
  ((∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
      (E.finite T).sel t = E.inf.sel t ∧
      (E.finite T).price t = E.inf.price t ∧
      StationaryIntegratedPath.projState ((E.finite T).state t)
        = StationaryIntegratedPath.projState (E.inf.state t)) ∧
    (∀ (T T' t : ℕ), (E.finite T).state t
        = (E.finite T').state t ∧
      (E.finite T).sel t = (E.finite T').sel t ∧
      (E.finite T).price t = (E.finite T').price t) ∧
    ∀ t : ℕ, E.inf.state t = E.A.B.state t ∧
      E.inf.sel t = E.A.B.sel t) ∧
  (∀ t : ℕ,
    E.inf.state t ∈
        InvariantDomainAndTruncation.InvariantStates
          E.A.par E.A.menu E.A.b ∧
    EndogenousDateConsistency.DerivedRegime E.A.par E.A.b
        (E.inf.state t) (E.inf.sel t) ∧
    FiniteHorizonComputeEquilibriumExistence.DateConsistency
        E.A.par
        (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
        (EndogenousDateConsistency.ctxOf E.A.par (E.inf.state t)
          (E.inf.sel t))
        (E.inf.state t).toDynamicState ∧
    ComputeMarketClearingMap.ClearingSelection E.A.par
        (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
        (EndogenousDateConsistency.ctxOf E.A.par (E.inf.state t)
          (E.inf.sel t))
        (E.inf.state t).toDynamicState (E.inf.price t) ∧
    E.inf.price t
      = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
    EndogenousDateConsistency.outputAt E.A.par (E.inf.state t)
        (E.inf.sel t)
      = ComputeAugmentedProduction.Y E.A.par.A E.A.par.α
          E.A.par.γ (E.inf.state t).K (E.inf.sel t).L
          (EndogenousDateConsistency.computeQty E.A.par
            (E.inf.state t) (E.inf.sel t).L) ∧
    E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par
          (E.inf.state t) (E.inf.sel t)
        = E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par
            (E.inf.state t) (E.inf.sel t) ∧
    (E.inf.sel t).alloc
      ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (EndogenousDateConsistency.goodsReturn E.A.par
            (E.inf.state t) (E.inf.sel t).L)
          (EndogenousDateConsistency.computeReturnOf E.A.par)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (EndogenousDateConsistency.savingsAt E.A.par
              (E.inf.state t) (E.inf.sel t))
            (E.inf.sel t).retained) ∧
    (E.inf.sel t).alloc
      = FundingPortfolioAndGoodsClosure.allocRequired E.A.par.θ
          (EndogenousDateConsistency.outputAt E.A.par
            (E.inf.state t) (E.inf.sel t))
          (EndogenousDateConsistency.expenditureAt E.A.par
            (E.inf.state t) (E.inf.sel t))
          (GoodsComputeResourceConstraint.resourceCostOf
            E.A.par.q E.A.par.a
            (EndogenousDateConsistency.computeQty E.A.par
              (E.inf.state t) (E.inf.sel t).L)) ∧
    (E.inf.sel t).L = ∑ i, E.A.par.μ i * (E.inf.state t).ℓ i ∧
    (E.inf.sel t).L = EndogenousLabourAndHours.labourMap
        E.A.par (E.inf.state t).toDynamicState
        (EndogenousDateConsistency.computeQty E.A.par
          (E.inf.state t) (E.inf.sel t).L)
        (E.inf.sel t).L ∧
    (E.inf.state (t + 1)).K
      = (1 - E.A.par.δ) * (E.inf.state t).K
          + (E.inf.sel t).alloc ∧
    (E.inf.state (t + 1)).Kc
      = (1 - DynamicComputeEquilibriumState.outflowRate E.A.par)
          * (E.inf.state t).Kc
          + FundingPortfolioAndGoodsClosure.invCOf E.A.par.ph
              (FundingPortfolioAndGoodsClosure.fundsOf
                (EndogenousDateConsistency.savingsAt E.A.par
                  (E.inf.state t) (E.inf.sel t))
                (E.inf.sel t).retained)
              (E.inf.sel t).alloc ∧
    (E.inf.state (t + 1)).x = ConstrainedShares.stepK
        (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ
        (E.inf.state t).x ∧
    VotedOwnership.Simplex (E.inf.state t).x ∧
    (∑ j, (E.inf.sel t).x j)
      = EndogenousDateConsistency.computeQty E.A.par
          (E.inf.state t) (E.inf.sel t).L ∧
    (E.inf.sel t).x
      ∈ OperatorBestResponseCorrespondence.supplyBR E.A.par.q
          (fun _ => E.A.par.a)
          (OperatorSupplyAttainability.capOf
            (E.inf.state t).toDynamicState)
          (JointComputeFactorChoice.unitCost E.A.par.q
            E.A.par.a)) ∧
  (Filter.Tendsto (fun t => (E.inf.state t).K) Filter.atTop
        (nhds E.A.st.sStar.K) ∧
    Filter.Tendsto (fun t => (E.inf.state t).Kc) Filter.atTop
        (nhds E.A.st.sStar.Kc) ∧
    (∀ i : I, Filter.Tendsto (fun t => (E.inf.state t).x i)
      Filter.atTop (nhds (E.A.st.sStar.x i))) ∧
    (∀ i : I, Filter.Tendsto (fun t => (E.inf.state t).ℓ i)
      Filter.atTop (nhds (E.A.st.sStar.ℓ i))) ∧
    (∀ j : J,
      Filter.Tendsto (fun t => (E.inf.state t).stocks.serviceable j)
        Filter.atTop (nhds (E.A.st.sStar.stocks.serviceable j))) ∧
    Filter.Tendsto (fun t => (E.inf.state t).stocks.cash)
        Filter.atTop (nhds E.A.st.sStar.stocks.cash) ∧
    Filter.Tendsto (fun t => (E.inf.state t).stocks.reserve)
        Filter.atTop (nhds E.A.st.sStar.stocks.reserve) ∧
    Filter.Tendsto (fun t => (E.inf.sel t).L) Filter.atTop
        (nhds E.A.st.sel.L) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (E.inf.state t).constitution
        = E.A.st.sStar.constitution) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (E.inf.state t).access = E.A.st.sStar.access) ∧
    E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
    FundingPortfolioAndGoodsClosure.invCOf E.A.par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (EndogenousDateConsistency.savingsAt E.A.par E.A.st.sStar
            E.A.st.sel)
          E.A.st.sel.retained)
        E.A.st.sel.alloc
      = DynamicComputeEquilibriumState.outflowRate E.A.par
          * E.A.st.sStar.Kc ∧
    E.A.st.sStar.x = ConstrainedShares.stepK E.A.st.sel.γi
        E.A.st.sel.lamUsed E.A.par.κ E.A.st.sStar.x ∧
    E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par
          E.A.st.sStar E.A.st.sel
        = E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par
            E.A.st.sStar E.A.st.sel) ∧
  ((∀ (t : ℕ)
        (r : ComputeAssetRegister.Register J) (c : I → ℝ),
      CanonicalEconomicState.Coherent
          (CanonicalEconomicState.ofEndogenous
            (E.inf.state t) r c t) →
      CanonicalEconomicState.InDomain E.A.par E.A.menu E.A.b
          (CanonicalEconomicState.ofEndogenous
            (E.inf.state t) r c t) ∧
      CanonicalEconomicState.projectEndogenous
          (CanonicalEconomicState.ofEndogenous
            (E.inf.state t) r c t) = E.inf.state t) ∧
    (∀ t : ℕ,
      DeterministicEndogenousEquilibrium.settlementCash
          E.A.par (E.inf.state t) (E.inf.sel t)
        = DeterministicEndogenousEquilibrium.investmentCash
            E.A.par (E.inf.state t) (E.inf.sel t) ∧
      FirmComputeInvestmentFunding.Funding
        (EndogenousDateConsistency.savingsAt E.A.par
          (E.inf.state t) (E.inf.sel t))
        (E.inf.sel t).retained (E.inf.sel t).alloc
        (DeterministicEndogenousEquilibrium.settlementCash
          E.A.par (E.inf.state t) (E.inf.sel t))) ∧
    (∀ D : EndogenousStationaryConvergence.DerivedBasin
        E.A.par E.A.menu E.A.b E.A.st,
      D.state = E.inf.state → D.sel = E.inf.sel →
      (∀ t : ℕ, |(E.inf.state t).K - E.A.st.sStar.K|
          ≤ D.q ^ t * |(E.inf.state 0).K - E.A.st.sStar.K|) ∧
      Filter.Tendsto (fun t => D.alloc ((E.inf.state t).K))
        Filter.atTop (nhds E.A.st.sel.alloc) ∧
      E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
      (∀ (k : ℕ → ℝ) (L : ℝ), 0 < L →
        (∀ t : ℕ, k (t + 1)
          = IntegratedConvergence.reducedMap E.A.par D.alloc
              (k t)) →
        Filter.Tendsto k Filter.atTop (nhds L) →
          L = E.A.st.sStar.K))) ∧
  (∀ (γ lam : ℝ), 0 < γ → 0 ≤ lam → lam < 1 →
    (∀ t : ℕ, (E.inf.sel t).γi = γ) →
    (∀ t : ℕ, (E.inf.sel t).lamUsed = lam) →
    E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam
          (OwnershipShareMap.weightsOf E.A.par) ss = ss ∧
      (∀ i : I, Filter.Tendsto (fun t => (E.inf.state t).x i)
        Filter.atTop (nhds (ss i))) ∧
      ss = E.A.st.sStar.x ∧
      ∀ i : I, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ss i ∧ 0 < ss i) ∧
  ((∀ (T : ℕ),
      ∃ eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) E.A.par E.A.menu E.A.b T,
        eq.eq.state 0 = E.inf.state 0 ∧
          ∀ t < T,
            DeterministicEndogenousEquilibrium.settlementCash
                E.A.par (eq.eq.state t) (eq.eq.sel t)
              = DeterministicEndogenousEquilibrium.investmentCash
                  E.A.par (eq.eq.state t) (eq.eq.sel t) ∧
              VotedOwnership.Simplex (eq.eq.state t).x ∧
              eq.eq.price t
                = JointComputeFactorChoice.unitCost E.A.par.q
                    E.A.par.a) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = E.inf.state 0 ∧
        ∀ (t : ℕ),
          state t ∈ InvariantDomainAndTruncation.InvariantStates
              E.A.par E.A.menu E.A.b ∧
            EndogenousDateConsistency.DerivedRegime E.A.par E.A.b
              (state t) (sel t) ∧
            FiniteHorizonComputeEquilibriumExistence.DateConsistency
              E.A.par
              (InvariantDomainAndTruncation.truncationOf E.A.par
                E.A.b)
              (EndogenousDateConsistency.ctxOf E.A.par (state t)
                (sel t)) (state t).toDynamicState ∧
            ComputeMarketClearingMap.ClearingSelection E.A.par
              (InvariantDomainAndTruncation.truncationOf E.A.par
                E.A.b)
              (EndogenousDateConsistency.ctxOf E.A.par (state t)
                (sel t)) (state t).toDynamicState
              (JointComputeFactorChoice.unitCost E.A.par.q
                E.A.par.a) ∧
            EndogenousFiniteHorizonExistence.Step' E.A.par (sel t)
              (state t) (state (t + 1)))
#print axioms PostWageDynamicEquilibriumCapstone.ComposedCapstoneLegs

/-- **Composed headline (PARTIAL).** Every leg of
`ComposedCapstoneLegs E` is obtained by applying a named component
theorem at the same economy `E`: Stage 1331
`finite_restriction_eq_infinite`, `same_tuple_legs`,
`limit_is_stationary_tuple`, `composition_1317_1321_1330` and
`ownership_grant_limit`, and Stage 1441
`supplied_good_set_bridge_corollary` at `Good := Set.range
E.inf.state`, whose `GoodStates` hypothesis is proved here from
`E.inf.inDomain`, `E.inf.regime` and `E.inf.steps`. No leg is a
supplied conjunct, a structure field projection, or a restatement of
the Stage 1331 projection bundle. The conditional hypotheses named in
the module doc remain explicit inside their legs. -/
theorem post_wage_dynamic_equilibrium_composed_PARTIAL
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    ComposedCapstoneLegs E := by
  have hGood : EndogenousFiniteHorizonExistence.GoodStates
      E.A.par E.A.menu E.A.b (Set.range E.inf.state) := by
    rintro s ⟨t, rfl⟩
    exact ⟨E.inf.inDomain t, E.inf.sel t, E.inf.state (t + 1),
      E.inf.regime t, E.inf.steps t, ⟨t + 1, rfl⟩⟩
  exact ⟨InfiniteReproducingEconomy.finite_restriction_eq_infinite E,
    fun t => InfiniteReproducingEconomy.same_tuple_legs E t,
    InfiniteReproducingEconomy.limit_is_stationary_tuple E,
    InfiniteReproducingEconomy.composition_1317_1321_1330 E,
    fun γ lam hγ hl0 hl1 hγt hlamt hid =>
      InfiniteReproducingEconomy.ownership_grant_limit E γ lam hγ
        hl0 hl1 hγt hlamt hid,
    PostWageGeneralEquilibrium.supplied_good_set_bridge_corollary
      E.A.par E.A.V E.A.menu E.A.b (Set.range E.inf.state) hGood
      (E.inf.state 0) ⟨0, rfl⟩ E.A.hbK E.A.hbKc⟩
#print axioms PostWageDynamicEquilibriumCapstone.post_wage_dynamic_equilibrium_composed_PARTIAL

/-- **Non-vacuity witness for the composed headline.** The concrete
economy from `InfiniteReproducingEconomy.infinite_reproducing_witness`
satisfies the composed headline, applied to it here, with labour
`1 / 4` and unit stationary stocks. The conditional ownership
hypotheses inside the legs are not instantiated at this economy. -/
theorem composed_headline_witness :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
        E.A.st.sStar.Kc = 1 ∧ ComposedCapstoneLegs E := by
  obtain ⟨E, hL, hK, hKc, _hCqty, _hY, _hfinite, _hKlim,
    _hKclim⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  exact ⟨E, hL, hK, hKc,
    post_wage_dynamic_equilibrium_composed_PARTIAL E⟩
#print axioms PostWageDynamicEquilibriumCapstone.composed_headline_witness

/-- **NEGATIVE (dropped named hypothesis).** Stage 1441's
deterministic-existence conclusion fails when the hypothesis
`s0 ∈ Good` is dropped and every other Stage 1441 hypothesis is held,
by applying Stage 1441
`PostWageGeneralEquilibrium.initial_state_outside_good_set_NEGATIVE`.
The composed headline's Stage 1441 leg therefore cannot be stated
from an arbitrary initial state. -/
theorem initial_state_outside_good_set_NEGATIVE :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1)
        Unit (Fin 1)))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      DynamicComputeEquilibriumState.ParamsValid par ∧
        EndogenousFiniteHorizonExistence.GoodStates par menu b
          Good ∧
        s0 ∉ Good ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
        ¬ ((∀ (T : ℕ),
              ∃ eq :
                  DeterministicEndogenousEquilibrium.DeterministicEquilibrium
                    (P := Unit) par menu b T,
                eq.eq.state 0 = s0 ∧
                  ∀ t < T,
                    DeterministicEndogenousEquilibrium.settlementCash
                        par (eq.eq.state t) (eq.eq.sel t)
                      = DeterministicEndogenousEquilibrium.investmentCash
                          par (eq.eq.state t) (eq.eq.sel t) ∧
                      VotedOwnership.Simplex (eq.eq.state t).x ∧
                      eq.eq.price t
                        = JointComputeFactorChoice.unitCost par.q
                            par.a) ∧
            ∃ (state : ℕ →
                  ESCBookBudgetDynamics.EndogenousState (Fin 1)
                    Unit (Fin 1))
              (sel : ℕ →
                  EndogenousDateConsistency.DerivedSelection
                    (Fin 1)),
              state 0 = s0 ∧
                ∀ (t : ℕ),
                  state t
                      ∈ InvariantDomainAndTruncation.InvariantStates
                          par menu b ∧
                    EndogenousDateConsistency.DerivedRegime par b
                      (state t) (sel t) ∧
                    FiniteHorizonComputeEquilibriumExistence.DateConsistency
                      par
                      (InvariantDomainAndTruncation.truncationOf
                        par b)
                      (EndogenousDateConsistency.ctxOf par
                        (state t) (sel t))
                      (state t).toDynamicState ∧
                    ComputeMarketClearingMap.ClearingSelection par
                      (InvariantDomainAndTruncation.truncationOf
                        par b)
                      (EndogenousDateConsistency.ctxOf par
                        (state t) (sel t))
                      (state t).toDynamicState
                      (JointComputeFactorChoice.unitCost par.q
                        par.a) ∧
                    EndogenousFiniteHorizonExistence.Step' par
                      (sel t) (state t) (state (t + 1))) :=
  PostWageGeneralEquilibrium.initial_state_outside_good_set_NEGATIVE
#print axioms PostWageDynamicEquilibriumCapstone.initial_state_outside_good_set_NEGATIVE


/-- Bridge corollary (not the headline): this corollary restates the existing `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, used here as the proof;
its hypotheses are supplied, not re-derived in this module. -/
theorem supplied_infinite_economy_bridge_corollary :
    ∀ {I : Type*} {κ : Type*} {J : Type*} {P : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Nonempty I]
  [Nonempty J] (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J) (P := P)),
  (∀ (T t : ℕ),
      (E.finite T).state t = E.inf.state t ∧ (E.finite T).sel t = E.inf.sel t ∧ (E.finite T).price t = E.inf.price t) ∧
    (∀ (t : ℕ),
        E.inf.state t ∈ InvariantDomainAndTruncation.InvariantStates E.A.par E.A.menu E.A.b ∧
          EndogenousDateConsistency.DerivedRegime E.A.par E.A.b (E.inf.state t) (E.inf.sel t) ∧
            E.inf.price t = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
              E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par (E.inf.state t) (E.inf.sel t) =
                  E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t) ∧
                (E.inf.state (t + 1)).K = (1 - E.A.par.δ) * (E.inf.state t).K + (E.inf.sel t).alloc ∧
                  (E.inf.state (t + 1)).x =
                      ConstrainedShares.stepK (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ (E.inf.state t).x ∧
                    VotedOwnership.Simplex (E.inf.state t).x) ∧
      Filter.Tendsto (fun t => (E.inf.state t).K) Filter.atTop (nhds E.A.st.sStar.K) ∧
        Filter.Tendsto (fun t => (E.inf.state t).Kc) Filter.atTop (nhds E.A.st.sStar.Kc) ∧
          (∀ (i : I), Filter.Tendsto (fun t => (E.inf.state t).x i) Filter.atTop (nhds (E.A.st.sStar.x i))) ∧
            Filter.Tendsto (fun t => (E.inf.sel t).L) Filter.atTop (nhds E.A.st.sel.L) ∧
              E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
                (∀ (i : I), TransversalityNoBubble.HouseholdTVC E.A.par E.A.menu E.A.b E.inf i) ∧
                  (∀ (i : I),
                      FiatNoBubble.TVC (TransversalityNoBubble.sdfOf E.A.par i)
                        (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)) ∧
                    (∀ (i : I),
                        FiatNoBubble.Prices (TransversalityNoBubble.sdfOf E.A.par i)
                            (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)
                            (TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf) →
                          (∀ (t : ℕ), 0 ≤ TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf t) →
                            ∀ (t : ℕ),
                              HasSum
                                (fun k =>
                                  TransversalityNoBubble.sdfOf E.A.par i (t + k + 1) *
                                    TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf (t + k + 1))
                                (TransversalityNoBubble.sdfOf E.A.par i t *
                                  TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf t)) ∧
                      (∀ (γ lam : ℝ),
                          0 < γ →
                            0 ≤ lam →
                              lam < 1 →
                                (∀ (t : ℕ), (E.inf.sel t).γi = γ) →
                                  (∀ (t : ℕ), (E.inf.sel t).lamUsed = lam) →
                                    E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
                                      ∃ ss,
                                        VotedOwnership.Simplex ss ∧
                                          ss = E.A.st.sStar.x ∧
                                            ∀ (i : I), (1 - lam) * γ / ↑(Fintype.card I) / (1 + γ) ≤ ss i ∧ 0 < ss i) :=
  @InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle
#print axioms PostWageDynamicEquilibriumCapstone.supplied_infinite_economy_bridge_corollary

/-- Boundary corollary: the replacement leg of the source boundary theorem. The boundary recorded
here is the replacement leg of the source boundary theorem at the
witness economy: an allocation different from replacement
`δ * K` moves the stock away from `K`, alongside the unit-cost
price leg at every date. -/
theorem replacement_shortfall_boundary_corollary :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧
        (∀ t : ℕ, E.inf.price t =
          JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a) ∧
        ∃ (δ K alloc K' : ℝ), K' = (1 - δ) * K + alloc ∧
          alloc ≠ δ * K ∧ K' ≠ K := by
  obtain ⟨E, hL, _hK, _hKc, _hCqty, _hY, _hfinite, _hKlim, _hKclim⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  have hb := InfiniteReproducingEconomy.boundaries_negative E
  exact ⟨E, hL, hb.1, hb.2.1⟩
#print axioms PostWageDynamicEquilibriumCapstone.replacement_shortfall_boundary_corollary

/-- Non-vacuity witness: the source witness economy is a concrete
economy object, and the bridge corollary conclusion is obtained by
applying `supplied_infinite_economy_bridge_corollary` to it. -/
theorem headline_bridge_witness :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
        E.A.st.sStar.Kc = 1 ∧
        (∀ (T t : ℕ),
              (E.finite T).state t = E.inf.state t ∧ (E.finite T).sel t = E.inf.sel t ∧ (E.finite T).price t = E.inf.price t) ∧
            (∀ (t : ℕ),
                E.inf.state t ∈ InvariantDomainAndTruncation.InvariantStates E.A.par E.A.menu E.A.b ∧
                  EndogenousDateConsistency.DerivedRegime E.A.par E.A.b (E.inf.state t) (E.inf.sel t) ∧
                    E.inf.price t = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
                      E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par (E.inf.state t) (E.inf.sel t) =
                          E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t) ∧
                        (E.inf.state (t + 1)).K = (1 - E.A.par.δ) * (E.inf.state t).K + (E.inf.sel t).alloc ∧
                          (E.inf.state (t + 1)).x =
                              ConstrainedShares.stepK (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ (E.inf.state t).x ∧
                            VotedOwnership.Simplex (E.inf.state t).x) ∧
              Filter.Tendsto (fun t => (E.inf.state t).K) Filter.atTop (nhds E.A.st.sStar.K) ∧
                Filter.Tendsto (fun t => (E.inf.state t).Kc) Filter.atTop (nhds E.A.st.sStar.Kc) ∧
                  (∀ (i : Fin 1), Filter.Tendsto (fun t => (E.inf.state t).x i) Filter.atTop (nhds (E.A.st.sStar.x i))) ∧
                    Filter.Tendsto (fun t => (E.inf.sel t).L) Filter.atTop (nhds E.A.st.sel.L) ∧
                      E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
                        (∀ (i : Fin 1), TransversalityNoBubble.HouseholdTVC E.A.par E.A.menu E.A.b E.inf i) ∧
                          (∀ (i : Fin 1),
                              FiatNoBubble.TVC (TransversalityNoBubble.sdfOf E.A.par i)
                                (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)) ∧
                            (∀ (i : Fin 1),
                                FiatNoBubble.Prices (TransversalityNoBubble.sdfOf E.A.par i)
                                    (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)
                                    (TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf) →
                                  (∀ (t : ℕ), 0 ≤ TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf t) →
                                    ∀ (t : ℕ),
                                      HasSum
                                        (fun k =>
                                          TransversalityNoBubble.sdfOf E.A.par i (t + k + 1) *
                                            TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf (t + k + 1))
                                        (TransversalityNoBubble.sdfOf E.A.par i t *
                                          TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf t)) ∧
                              (∀ (γ lam : ℝ),
                                  0 < γ →
                                    0 ≤ lam →
                                      lam < 1 →
                                        (∀ (t : ℕ), (E.inf.sel t).γi = γ) →
                                          (∀ (t : ℕ), (E.inf.sel t).lamUsed = lam) →
                                            E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
                                              ∃ ss,
                                                VotedOwnership.Simplex ss ∧
                                                  ss = E.A.st.sStar.x ∧
                                                    ∀ (i : Fin 1), (1 - lam) * γ / ↑(Fintype.card (Fin 1)) / (1 + γ) ≤ ss i ∧ 0 < ss i) := by
  obtain ⟨E, hL, hK, hKc, _hCqty, _hY, _hfinite, _hKlim, _hKclim⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  exact ⟨E, hL, hK, hKc, supplied_infinite_economy_bridge_corollary E⟩
#print axioms PostWageDynamicEquilibriumCapstone.headline_bridge_witness

/-- NEGATIVE (same model): the zero-hours state is domain-feasible
but outside the viability kernel, the kernel is a proper subset of
the domain, and whole-domain successor closure fails (Stage 1324
`WholeDomainSuccessorClosure.feasible_not_viable_kernel`). The
headline economy therefore cannot be started from an arbitrary
feasible state; kernel selection is load-bearing. Dropping the
ownership or convergence hypotheses is not tested here and is OPEN. -/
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
#print axioms PostWageDynamicEquilibriumCapstone.feasible_not_viable_NEGATIVE

/-- Non-vacuity witness under the standard witness name: the concrete
witness economy, with the composed headline applied to it. Changed
statement: this previously exported the Stage 1331 projection bundle;
it now exports `ComposedCapstoneLegs E` from
`post_wage_dynamic_equilibrium_composed_PARTIAL`. -/
theorem witness_concrete :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
        E.A.st.sStar.Kc = 1 ∧ ComposedCapstoneLegs E :=
  composed_headline_witness
#print axioms PostWageDynamicEquilibriumCapstone.witness_concrete

end PostWageDynamicEquilibriumCapstone
