/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RegimeComparisonFrame

/-!
# GeneralTEERComparativeTheorem (Stage 1606)

TEER roadmap 1517--1616, Stage 1606: `GeneralTEERComparativeTheorem`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `general_teer_comparative_theorem` is wired directly to the audit-named existing
theorem `RegimeComparisonFrame.restriction_recovers_r0` (imported from `RegimeComparisonFrame`): it applies that theorem to
the same objects and derives the first-and-last conjuncts of the 5-fold conjunction. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: the imported witness economy mapped to banned debt terms, where the headline gives zero debt at every date; the NEGATIVE keeps debt allowed in the same witness equilibrium, whose date-one debt is `1 / 4`.

**Results.** `general_teer_comparative_theorem`, `witness_concrete`, `debt_allowed_NEGATIVE`.

**Supplied:** the hypotheses of `RegimeComparisonFrame.restriction_recovers_r0` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `RegimeComparisonFrame`: `RegimeComparisonFrame.restriction_recovers_r0`, applied in `general_teer_comparative_theorem`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `RegimeComparisonFrame.restriction_recovers_r0`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace GeneralTEERComparativeTheorem

/-- Headline bridge/interface corollary: applies `RegimeComparisonFrame.restriction_recovers_r0` to the
same objects and derives the first-and-last conjuncts of the 5-fold conjunction. -/
theorem general_teer_comparative_theorem {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) (terms : DebtRegimeEquilibrium.DebtTerms) (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms) (h1 : terms.allowed = false) :
    (∀ t ≤ T, eq.debt t = 0) ∧ ∀ t < T, ∀ (Kc : ℝ), OwnershipShareMap.gammaIOf par.ph (DebtRegimeEquilibrium.fundsWithDebt terms (EndogenousDateConsistency.savingsAt par (eq.base.state t) (eq.base.sel t)) (eq.base.sel t).retained (eq.debt t) (eq.netBorrowing t)) (eq.base.sel t).alloc Kc = OwnershipShareMap.gammaIOf par.ph (FundingPortfolioAndGoodsClosure.fundsOf (EndogenousDateConsistency.savingsAt par (eq.base.state t) (eq.base.sel t)) (eq.base.sel t).retained) (eq.base.sel t).alloc Kc :=
  by
  have h := (@RegimeComparisonFrame.restriction_recovers_r0 I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T terms eq h1)
  exact ⟨h.1, h.2.2.2.2⟩
theorem witness_concrete :
    ∃ (P : Type)
      (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b 2
        (RegimeComparisonFrame.bannedTerms
          DebtRegimeEquilibrium.witnessTerms)),
      (∀ t ≤ 2, eq.debt t = 0) ∧
        ∀ t < 2, ∀ Kc : ℝ,
          OwnershipShareMap.gammaIOf par.ph
              (DebtRegimeEquilibrium.fundsWithDebt
                (RegimeComparisonFrame.bannedTerms
                  DebtRegimeEquilibrium.witnessTerms)
                (EndogenousDateConsistency.savingsAt par
                  (eq.base.state t) (eq.base.sel t))
                (eq.base.sel t).retained (eq.debt t)
                (eq.netBorrowing t))
              (eq.base.sel t).alloc Kc =
            OwnershipShareMap.gammaIOf par.ph
              (FundingPortfolioAndGoodsClosure.fundsOf
                (EndogenousDateConsistency.savingsAt par
                  (eq.base.state t) (eq.base.sel t))
                (eq.base.sel t).retained)
              (eq.base.sel t).alloc Kc := by
  obtain ⟨⟨P, par, menu, b, -, eq, -, hcap, -⟩, -⟩ :=
    RegimeComparisonFrame.regime_comparison_witness
  refine ⟨P, par, menu, b,
    RegimeComparisonFrame.equityReplacement par menu b 2
      DebtRegimeEquilibrium.witnessTerms hcap eq, ?_⟩
  exact general_teer_comparative_theorem par menu b 2
    (RegimeComparisonFrame.bannedTerms
      DebtRegimeEquilibrium.witnessTerms)
    (RegimeComparisonFrame.equityReplacement par menu b 2
      DebtRegimeEquilibrium.witnessTerms hcap eq) rfl
/-- NEGATIVE: with debt allowed instead of banned, the same
witness equilibrium carries debt `1 / 4` at date one, so the
zero-debt conclusion fails. -/
theorem debt_allowed_NEGATIVE :
    ∃ (P : Type)
      (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b 2
        DebtRegimeEquilibrium.witnessTerms),
      eq.debt 1 = 1 / 4 ∧ ¬ ∀ t ≤ 2, eq.debt t = 0 := by
  obtain ⟨⟨P, par, menu, b, -, eq, hdebt, -⟩, -⟩ :=
    RegimeComparisonFrame.regime_comparison_witness
  have h1 : eq.debt 1 = 1 / 4 := by
    rw [hdebt]
    norm_num [DebtRegimeEquilibrium.witnessDebt]
  exact ⟨P, par, menu, b, eq, h1, fun h => by
    rw [h 1 (by norm_num)] at h1
    norm_num at h1⟩

end GeneralTEERComparativeTheorem

#print axioms GeneralTEERComparativeTheorem.general_teer_comparative_theorem
#print axioms GeneralTEERComparativeTheorem.witness_concrete
#print axioms GeneralTEERComparativeTheorem.debt_allowed_NEGATIVE
