# Stage 404: the integrated productive-ownership cycle

Status: **PARTIAL**. Formation equilibrium, whole lots, consent and settlement evidence, cash safe flows, incomes and losses are supplied. Formation optimality and evidence are not derived. Later markets are sequential.

Lean 4.35 + Mathlib. Compiled (full compile: 0 errors, 0 warnings, 3 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/IntegratedCycle.lean`](../../formal/IntegratedCycle.lean).

## What is proved
`integrated_cycle` is one theorem in which each output is the next input:
1. voluntary formation by actual optima;
2. escrow execution to release, with units equal to optimal holdings, the operating account equal to the reserve, and every supplied flow path cash-safe;
3. exact first-date loss accounting (reserve + owners + write-off = loss);
4. the ownership cycle with the reserve → pool → owners → write-off order at every later date.
## External evidence (hypotheses, not proved)
* buyer consent, settlement and receipts;
* operating flow paths;
* whole lots;
* every date's income, output, loss and pool resources.
## Limits
Formation and later markets are sequential. The evidence predicates are not shown to be true in the world. No legal or Shariah validity is claimed.
