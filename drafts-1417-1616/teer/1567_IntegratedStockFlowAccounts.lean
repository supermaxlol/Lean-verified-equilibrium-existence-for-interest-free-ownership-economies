/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCBookBudgetDynamics

/-!
# IntegratedStockFlowAccounts (Stage 1567)

TEER roadmap 1517--1616, Stage 1567: `IntegratedStockFlowAccounts`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `ESCBookBudgetDynamics.budget_lines_derived` (imported from `ESCBookBudgetDynamics`): it derives the receipts identity and the net-versus-retained identity from the imported budget-lines theorem. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: concrete stocks and clearing quantities give receipts `7` with finance-in `4` and capex `1`.

**NEGATIVE.** `false_settled_term_NEGATIVE` is a same-model hypothesis-drop counterexample: the headline has no hypothesis, so the NEGATIVE drops the false-settled term instead and the receipts identity fails (`7` against `6`).

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `false_settled_term_NEGATIVE` above. Composition: the `headline` proof applies `ESCBookBudgetDynamics.budget_lines_derived`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `witnessStocks`, `witnessQuantities`, `headline`, `false_settled_term_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `StockFlowAccount`, `closingStock`, `closingStock_eq`, `closingStock_nonneg`, `closingStock_le_of_no_inflow`; replaced `outflow_exceeds_stock_NEGATIVE` with `false_settled_term_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `ESCBookBudgetDynamics.budget_lines_derived` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `ESCBookBudgetDynamics`: `ESCBookBudgetDynamics.budget_lines_derived`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving the clearing quantities from a canonical economy and joining the accounts to the full dynamics.

**Not claimed.** No new proof of `ESCBookBudgetDynamics.budget_lines_derived`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace IntegratedStockFlowAccounts

/-- Headline bridge/interface corollary: applies
`ESCBookBudgetDynamics.budget_lines_derived` to the same objects. -/
theorem headline {J : Type*} (s0 : ESCBookBudgetDynamics.DatedStocks J) (ψ : ℕ → ℝ) (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J) (t : ℕ) :
    (ESCBookBudgetDynamics.budgetOf s0 ψ q).receipts t = ψ t * (q t).p * (q t).C + (q t).falseSettled ∧ ESCBookBudgetDynamics.netOf (ESCBookBudgetDynamics.budgetLinesOf (ψ t) (q t)) = ESCBookBudgetDynamics.retainedOfLines (ESCBookBudgetDynamics.budgetLinesOf (ψ t) (q t)) + (q t).financeIn - (q t).capex :=
  by
  have h := (@ESCBookBudgetDynamics.budget_lines_derived J s0 ψ q t)
  exact ⟨h.1, h.2.2.2.2.2.2.2⟩
def witnessStocks : ESCBookBudgetDynamics.DatedStocks (Fin 1) :=
  ⟨10, 2, 0, 0, fun _ => 1, [], DisputeFinality.init⟩

def witnessQuantities : ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨2, 3, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, fun _ => 1, [],
    DisputeFinality.init⟩

/-- NEGATIVE (term drop; the headline has no hypothesis to drop):
omitting the false-settled term from the receipts identity fails at
the witness quantities, where receipts are `7`, not `6`. -/
theorem false_settled_term_NEGATIVE :
    ¬ (ESCBookBudgetDynamics.budgetOf witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities)).receipts 0 = 1 * 2 * 3 := by
  have h := (headline witnessStocks (fun _ => 1)
    (fun _ => witnessQuantities) 0).1
  norm_num [witnessQuantities] at h
  rw [h]
  norm_num

/-- Non-vacuity witness: concrete dated stocks and clearing
quantities with price `2`, quantity `3`, false-settled `1`,
finance-in `4` and capex `1`; the headline conclusion is obtained
by applying `headline`, and receipts evaluate to `7`. -/
theorem witness_concrete :
    (ESCBookBudgetDynamics.budgetOf witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities)).receipts 0 = 7 ∧
      ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf 1 witnessQuantities) =
        ESCBookBudgetDynamics.retainedOfLines
            (ESCBookBudgetDynamics.budgetLinesOf 1 witnessQuantities)
          + 4 - 1 := by
  have h := headline witnessStocks (fun _ => 1)
    (fun _ => witnessQuantities) 0
  norm_num [witnessQuantities] at h
  exact h

end IntegratedStockFlowAccounts

#print axioms IntegratedStockFlowAccounts.witnessStocks
#print axioms IntegratedStockFlowAccounts.witnessQuantities
#print axioms IntegratedStockFlowAccounts.headline
#print axioms IntegratedStockFlowAccounts.false_settled_term_NEGATIVE
#print axioms IntegratedStockFlowAccounts.witness_concrete
