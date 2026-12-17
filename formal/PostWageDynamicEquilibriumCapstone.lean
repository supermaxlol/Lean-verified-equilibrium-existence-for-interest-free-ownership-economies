/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InfiniteReproducingEconomy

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
* `replacement_shortfall_NEGATIVE (NEGATIVE)`: the headline has no hypothesis beyond the economy object itself, so no hypothesis-drop counterexample to it exists; the NEGATIVE is instead the same-model replacement boundary from `InfiniteReproducingEconomy.boundaries_negative` at the witness economy: allocation below replacement `δ * K` moves the stock away from `K`.
* `headline_bridge_witness`: the source witness economy of `InfiniteReproducingEconomy.infinite_reproducing_witness` is a concrete economy object, and the proof applies `headline_bridge` to it, stating the full headline conclusion.

**Supplied:** exactly the hypotheses of `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, its concrete witness
instance, and the NEGATIVE boundary stated above.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageDynamicEquilibriumCapstone

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `InfiniteReproducingEconomy.supplied_infinite_economy_projection_bundle`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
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

/-- NEGATIVE (same-model boundary): the headline quantifies over
every economy object with no further hypothesis, so there is no
hypothesis whose dropping could falsify it. The boundary recorded
here is the replacement leg of the source boundary theorem at the
witness economy: an allocation different from replacement
`δ * K` moves the stock away from `K`, alongside the unit-cost
price leg at every date. -/
theorem replacement_shortfall_NEGATIVE :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧
        (∀ t : ℕ, E.inf.price t =
          JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a) ∧
        ∃ (δ K alloc K' : ℝ), K' = (1 - δ) * K + alloc ∧
          alloc ≠ δ * K ∧ K' ≠ K := by
  obtain ⟨E, hL, _hK, _hKc, _hCqty, _hY, _hfinite, _hKlim, _hKclim,
    _hcanon, _hdet, _hconv⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  have hb := InfiniteReproducingEconomy.boundaries_negative E
  exact ⟨E, hL, hb.1, hb.2.1⟩
#print axioms PostWageDynamicEquilibriumCapstone.replacement_shortfall_NEGATIVE

/-- Non-vacuity witness: the source witness economy is a concrete
economy object, and the full headline conclusion is obtained by
applying `headline_bridge` to it. -/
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
                                                    ∀ (i : Fin 1), (1 - lam) * γ / ↑(Fintype.card (Fin 1)) / (1 + γ) ≤ ss i ∧ 0 < ss i) ∧
                                E.canonical1317 ∧ E.deterministic1321 ∧ E.convergence1330 := by
  obtain ⟨E, hL, hK, hKc, _hCqty, _hY, _hfinite, _hKlim, _hKclim,
    _hcanon, _hdet, _hconv⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  exact ⟨E, hL, hK, hKc, headline_bridge E⟩
#print axioms PostWageDynamicEquilibriumCapstone.headline_bridge_witness

end PostWageDynamicEquilibriumCapstone
