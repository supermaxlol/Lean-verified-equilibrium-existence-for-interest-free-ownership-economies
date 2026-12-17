# Stage 401: the loss waterfall inside the cycle


Restriction: pool resources are supplied. Contribution pricing and moral hazard are not derived here.
Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 8 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleWaterfall.lean`](../../formal/CycleWaterfall.lean).

## What is proved
Losses fall in the order reserve → accepted `FundedProtection` pool → owners pro rata. `loss_accounting`: the three amounts sum exactly to the loss. Owner loss equals the pool's unmet claims, and is zero when the pool is fully funded. `waterfall_cycle`: the cycle runs at every date when owner loss is at most gross output.
## Limits
Pool resources are supplied. Neither the pricing of contributions, moral hazard nor the verification of losses is modelled.
