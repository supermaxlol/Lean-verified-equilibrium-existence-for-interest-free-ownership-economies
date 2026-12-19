/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium

/-!
# Post-wage general equilibrium (Stage 1441) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1441.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `supplied_good_set_bridge_corollary`: corollary/instantiation of the existing
  `DeterministicEndogenousEquilibrium.deterministic_exists`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `initial_state_outside_good_set_NEGATIVE (NEGATIVE)`: dropping the initial-state hypothesis `s0 ∈ Good`, using the source witness economy with ownership shares replaced by zero and `Good = {s0}` for the original witness state, makes the headline conclusion fail because its ownership simplex leg fails at date zero.
* `headline_bridge_witness`: the source witness economy of `EndogenousFiniteHorizonExistence.equilibrium_witness` satisfies every headline hypothesis, and the proof applies `headline_bridge` to it, stating the full headline conclusion.

**Supplied:** exactly the hypotheses of `DeterministicEndogenousEquilibrium.deterministic_exists`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, its concrete witness
instance, and the NEGATIVE boundary stated above.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `DeterministicEndogenousEquilibrium.deterministic_exists`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageGeneralEquilibrium

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `DeterministicEndogenousEquilibrium.deterministic_exists`, used here as the proof;
its hypotheses are supplied, not re-derived in this module. -/
theorem supplied_good_set_bridge_corollary :
    ∀ {I : Type*} {κ : Type*} {J : Type*} {P : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J),
  DynamicComputeEquilibriumState.ParamsValid par →
    ∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J)),
      EndogenousFiniteHorizonExistence.GoodStates par menu b Good →
        ∀ s0 ∈ Good,
          0 < b.Kmin →
            0 ≤ b.Kcmin →
              (∀ (T : ℕ),
                  ∃ eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium (P := P) par menu b T,
                    eq.eq.state 0 = s0 ∧
                      ∀ t < T,
                        DeterministicEndogenousEquilibrium.settlementCash par (eq.eq.state t) (eq.eq.sel t) =
                            DeterministicEndogenousEquilibrium.investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
                          VotedOwnership.Simplex (eq.eq.state t).x ∧
                            eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a) ∧
                ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
                  (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
                  state 0 = s0 ∧
                    ∀ (t : ℕ),
                      state t ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
                        EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧
                          FiniteHorizonComputeEquilibriumExistence.DateConsistency par
                              (InvariantDomainAndTruncation.truncationOf par b)
                              (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState ∧
                            ComputeMarketClearingMap.ClearingSelection par
                                (InvariantDomainAndTruncation.truncationOf par b)
                                (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState
                                (JointComputeFactorChoice.unitCost par.q par.a) ∧
                              EndogenousFiniteHorizonExistence.Step' par (sel t) (state t) (state (t + 1)) :=
  @DeterministicEndogenousEquilibrium.deterministic_exists
#print axioms PostWageGeneralEquilibrium.supplied_good_set_bridge_corollary

/-- NEGATIVE (hypothesis drop): the initial-state hypothesis
`s0 ∈ Good` cannot be dropped. Take the source witness economy,
replace the ownership shares of its initial state by zero, and take
`Good` to be the singleton of the original witness state. Parameter
validity, the good-states property for that singleton, and both
bounds hypotheses hold, the dropped hypothesis fails, and the
headline conclusion fails because its date-zero ownership simplex
leg would require the zero shares to sum to one. -/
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
        EndogenousFiniteHorizonExistence.GoodStates par menu b Good ∧
        s0 ∉ Good ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
        ¬ (
          (∀ (T : ℕ),
                            ∃ eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium (P := Unit) par menu b T,
                              eq.eq.state 0 = s0 ∧
                                ∀ t < T,
                                  DeterministicEndogenousEquilibrium.settlementCash par (eq.eq.state t) (eq.eq.sel t) =
                                      DeterministicEndogenousEquilibrium.investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
                                    VotedOwnership.Simplex (eq.eq.state t).x ∧
                                      eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a) ∧
                          ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
                            (sel : ℕ → EndogenousDateConsistency.DerivedSelection (Fin 1)),
                            state 0 = s0 ∧
                              ∀ (t : ℕ),
                                state t ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
                                  EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧
                                    FiniteHorizonComputeEquilibriumExistence.DateConsistency par
                                        (InvariantDomainAndTruncation.truncationOf par b)
                                        (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState ∧
                                      ComputeMarketClearingMap.ClearingSelection par
                                          (InvariantDomainAndTruncation.truncationOf par b)
                                          (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState
                                          (JointComputeFactorChoice.unitCost par.q par.a) ∧
                                        EndogenousFiniteHorizonExistence.Step' par (sel t) (state t) (state (t + 1))
        ) := by
  obtain ⟨par, V, menu, b, _Good, s0, sel, _hGood, _hs0, hbK, hbKc,
    hInv, hRegime, hStep, _hfin, _hL, _hCqty, _hY, _hK, _hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨_h1, _h2, _h3, _h4, _h5, hsimplex, _hrest⟩ := hInv
  refine ⟨par, menu, b, {s0}, { s0 with x := fun _ => 0 }, V, ?_,
    ?_, hbK, hbKc, ?_⟩
  · intro s hs
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨⟨_h1, _h2, _h3, _h4, _h5, hsimplex, _hrest⟩, sel, s, hRegime, hStep, by simp⟩
  · intro hmem
    simp only [Set.mem_singleton_iff] at hmem
    have hx := congrArg
      (fun s : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1) => s.x) hmem
    have hsum := hsimplex.2
    rw [← hx] at hsum
    simp at hsum
  · intro hcon
    obtain ⟨hfin, _hpath⟩ := hcon
    obtain ⟨eq, heq0, hlegs⟩ := hfin 1
    have hleg := hlegs 0 (by norm_num)
    rw [heq0] at hleg
    have hsum := hleg.2.1.2
    simp at hsum
#print axioms PostWageGeneralEquilibrium.initial_state_outside_good_set_NEGATIVE

/-- Non-vacuity witness: the source witness economy satisfies every
headline hypothesis, and the full headline conclusion is obtained
by applying `headline_bridge` to it. The initial stocks are the
unit stocks of that witness economy. -/
theorem headline_bridge_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1)
        Unit (Fin 1)))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      DynamicComputeEquilibriumState.ParamsValid par ∧
        EndogenousFiniteHorizonExistence.GoodStates par menu b Good ∧
        s0 ∈ Good ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
        s0.K = 1 ∧ s0.Kc = 1 ∧
        (∀ (T : ℕ),
                          ∃ eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium (P := Unit) par menu b T,
                            eq.eq.state 0 = s0 ∧
                              ∀ t < T,
                                DeterministicEndogenousEquilibrium.settlementCash par (eq.eq.state t) (eq.eq.sel t) =
                                    DeterministicEndogenousEquilibrium.investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
                                  VotedOwnership.Simplex (eq.eq.state t).x ∧
                                    eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a) ∧
                        ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
                          (sel : ℕ → EndogenousDateConsistency.DerivedSelection (Fin 1)),
                          state 0 = s0 ∧
                            ∀ (t : ℕ),
                              state t ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
                                EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧
                                  FiniteHorizonComputeEquilibriumExistence.DateConsistency par
                                      (InvariantDomainAndTruncation.truncationOf par b)
                                      (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState ∧
                                    ComputeMarketClearingMap.ClearingSelection par
                                        (InvariantDomainAndTruncation.truncationOf par b)
                                        (EndogenousDateConsistency.ctxOf par (state t) (sel t)) (state t).toDynamicState
                                        (JointComputeFactorChoice.unitCost par.q par.a) ∧
                                      EndogenousFiniteHorizonExistence.Step' par (sel t) (state t) (state (t + 1)) := by
  obtain ⟨par, V, menu, b, Good, s0, _sel, hGood, hs0, hbK, hbKc,
    _hInv, _hRegime, _hStep, _hfin, _hL, _hCqty, _hY, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  exact ⟨par, menu, b, Good, s0, V, hGood, hs0, hbK, hbKc, hK, hKc,
    supplied_good_set_bridge_corollary par V menu b Good hGood s0 hs0 hbK hbKc⟩
#print axioms PostWageGeneralEquilibrium.headline_bridge_witness

end PostWageGeneralEquilibrium
