/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InfiniteReproducingEconomy
import WholeDomainSuccessorClosure

/-!
# Post-wage dynamic equilibrium capstone (Stage 1446) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1446.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `supplied_infinite_economy_bridge_corollary`: corollary/instantiation of the existing
  `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `replacement_shortfall_boundary_corollary (NEGATIVE)`: the headline has no hypothesis beyond the economy object itself, so no hypothesis-drop counterexample to it exists; the boundary corollary is instead the same-model replacement boundary from `InfiniteReproducingEconomy.boundaries_negative` at the witness economy: allocation below replacement `δ * K` moves the stock away from `K`.
* `feasible_not_viable_NEGATIVE (NEGATIVE)`: same-model boundary from
  Stage 1324 `WholeDomainSuccessorClosure.feasible_not_viable_kernel`:
  a domain-feasible zero-hours state is outside the viability kernel
  and whole-domain successor closure fails, so the economy behind the
  headline cannot be started from an arbitrary feasible state. This
  drops the viability and kernel-selection hypothesis; it does not
  test dropping the ownership or convergence hypotheses, which
  remains OPEN.
* `headline_bridge_witness` and `witness_concrete`: the source witness economy of `InfiniteReproducingEconomy.infinite_reproducing_witness` is a concrete economy object, and the proof applies `supplied_infinite_economy_bridge_corollary` to it, stating the full headline conclusion with its stated numbers (labour `1 / 4`, unit stationary stocks).

**Supplied:** exactly the hypotheses of `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion (by restatement), its concrete
witness instance, and the two NEGATIVE boundaries stated above.

**Status: PARTIAL, with OPEN items.** Complete only as a bridge to
the existing theorem named above. OPEN: a post-wage theorem beyond
that restatement, and NEGATIVEs dropping the ownership and
convergence hypotheses. No joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageDynamicEquilibriumCapstone

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, used here as the proof;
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

/-- Boundary corollary (not a dropped-hypothesis NEGATIVE; that NEGATIVE is OPEN): the headline quantifies over
every economy object with no further hypothesis, so there is no
hypothesis whose dropping could falsify it. The boundary recorded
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
economy object, and the full headline conclusion is obtained by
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

/-- Non-vacuity witness under the standard witness name: the same
concrete economy and full headline conclusion as
`headline_bridge_witness`, whose statement this reuses. -/
theorem witness_concrete :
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
                                                    ∀ (i : Fin 1), (1 - lam) * γ / ↑(Fintype.card (Fin 1)) / (1 + γ) ≤ ss i ∧ 0 < ss i) :=
  headline_bridge_witness
#print axioms PostWageDynamicEquilibriumCapstone.witness_concrete

end PostWageDynamicEquilibriumCapstone
