# Stage 407: production chosen at every date

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Capacity is optimal at the supplied price sequence. That price is not shown to equal the cycle equilibrium price. Price taking and sequential. No investment lags.

Lean 4.35 + Mathlib. Compiled (full compile: 0 errors, 0 warnings, 7 declarations with qualified `#print axioms` lines (5 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleProduction.lean`](../../formal/CycleProduction.lean).

## What is proved
* At any price, an optimal capacity exists on a finite menu.
* Law of supply: a higher price never gives a smaller optimum (`law_of_supply`).
* Shutdown guarantees nonnegative optimal profit.
* `production_cycle`: the stage-400 cycle runs with an optimal capacity choice at every date, its output paid out as the net distribution.
## Limits
Price-taking and sequential: the price used for the choice is not shown to equal the same date's market price. There are no investment lags and no ownership-dependent costs.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_production_cycle` applies `production_cycle` to the two-household model with menu `{0, 1}`, capacity `1` costing `1/2`, price `1`, yield `2` at every date.
* NEGATIVE: `production_cycle_NEGATIVE` drops `hy : ∀ t j, 0 ≤ yield t j` in the same model with yield `-100`: capacity `1` is the unique optimum at price `1`, per-unit distribution `-50`, date-1 resources sum to `-98`, so the conclusion fails for any data.
* Composition: The headline composes menu optimisation (`optimal_exists`) with the stage-400 cycle; the witness instantiates both. The price is still supplied, not shown to equal the cycle price.
* Hollow test: Optimal capacity and the cycle path are derived; price and yield sequences are supplied. Label unchanged: PARTIAL.
