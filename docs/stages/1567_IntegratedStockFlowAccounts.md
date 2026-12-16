# Stage 1567 - IntegratedStockFlowAccounts

# IntegratedStockFlowAccounts (Stage 1567)

TEER roadmap 1517--1616, Stage 1567: `IntegratedStockFlowAccounts`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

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
