# Stage 404: the integrated productive-ownership cycle

Status: **PARTIAL**. Formation equilibrium, whole lots, consent and settlement evidence, cash safe flows, incomes and losses are supplied. Formation optimality and evidence are not derived. Later markets are sequential.

Lean 4.35 + Mathlib. Compiled (full compile: 0 errors, 0 warnings, 5 declarations with qualified `#print axioms` lines (3 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/IntegratedCycle.lean`](../../formal/IntegratedCycle.lean).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_integrated_cycle` applies `integrated_cycle` to plan cap `2`/cost `1`/buffer `1`, two buyers with cash `3` in formation equilibrium at price `3/2` with `1` unit each (KKT score `0`, checked), whole lots, `True` evidence fixture, flows `[-1, 2]`, loss `3`, and the later waterfall (loss `3`, reserve `1`, output `2`, pool `1`).
* NEGATIVE: `integrated_cycle_NEGATIVE` drops `hinc` in the same model with income `-100`: ongoing-cycle date-1 resources sum to `-197`, so the conclusion fails for any later data.
* Composition: The headline composes formation, escrow execution, first-date accounting and the limited-liability cycle; the witness instantiates the whole chain on concrete data.
* Hollow test: Execution state and cycle path are derived; formation equilibrium, evidence and flows are supplied, which is why the label stays PARTIAL. Label unchanged: PARTIAL.
