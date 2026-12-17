# Stage 1811 ProductionSavingDecision1811

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10, no upgrade.

Imports: `JointMarketOwnershipBalance1810`,
`ComputeAugmentedProduction`. Local compile exit 0,
0 errors, 0 warnings, standard axioms only.

## Decisions

- Restated Strong target adopted; legacy `s_eq` is not
  parameter-fitted. Restated legs hold at the witness
  while legacy `s_eq` fails.
- Production restatement uses existing Stage 1167
  Cobb-Douglas labour, productive capital and compute:
  positive marginal-product factor prices, wage as labour
  derivative, Euler exhaustion.
- Contrast Stage 1803 linear production: labour absent,
  interior hours not a firm optimum at positive wage.
- Saving is derived log-regime optimum inside the
  restated target; Euler candidate is exactly income
  growth, not derived from the saving rule.

Witness: `A = 1`, `alpha = 1 / 2`, `gamma = 1 / 4`,
`K = Kc = 1`, `L = 16`, output `2`, factor payments
`1`, `1 / 2`, `1 / 2`, headline applied.

NEGATIVE: essential compute gives zero output at zero
compute while linear witness output is `3`; Euler
candidate fails at the Stage 1803 witness path.

Not claimed: Cobb-Douglas integration into the Stage 1803
successor, firm quantity or entry optimisation,
infinite-horizon household optimisation, general Strong
existence.
