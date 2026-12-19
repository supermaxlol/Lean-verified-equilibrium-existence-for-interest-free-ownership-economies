# Stage 407: production chosen at every date

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Capacity is optimal at the supplied price sequence. That price is not shown to equal the cycle equilibrium price. Price taking and sequential. No investment lags.

Lean 4.35 + Mathlib. Compiled (full compile: 0 errors, 0 warnings, 5 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleProduction.lean`](../../formal/CycleProduction.lean).

## What is proved
* At any price, an optimal capacity exists on a finite menu.
* Law of supply: a higher price never gives a smaller optimum (`law_of_supply`).
* Shutdown guarantees nonnegative optimal profit.
* `production_cycle`: the stage-400 cycle runs with an optimal capacity choice at every date, its output paid out as the net distribution.
## Limits
Price-taking and sequential: the price used for the choice is not shown to equal the same date's market price. There are no investment lags and no ownership-dependent costs.
