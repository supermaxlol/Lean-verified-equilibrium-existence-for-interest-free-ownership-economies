# Stage 401: the loss waterfall inside the cycle


Restriction: pool resources are supplied. Contribution pricing and moral hazard are not derived here.
Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 10 declarations with qualified `#print axioms` lines (8 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleWaterfall.lean`](../../formal/CycleWaterfall.lean).

## What is proved
Losses fall in the order reserve → accepted `FundedProtection` pool → owners pro rata. `loss_accounting`: the three amounts sum exactly to the loss. Owner loss equals the pool's unmet claims, and is zero when the pool is fully funded. `waterfall_cycle`: the cycle runs at every date when owner loss is at most gross output.
## Limits
Pool resources are supplied. Neither the pricing of contributions, moral hazard nor the verification of losses is modelled.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_waterfall_cycle` applies `waterfall_cycle` to the two-household, one-enterprise model (supply `2`, unit data, income `1`) with loss `3`, reserve `1`, output `2`, pool `1` at every date; coverage holds since owner loss is at most the excess `2 ≤ 2·2`.
* NEGATIVE: `waterfall_cycle_NEGATIVE` drops `hcover` in the same model with loss `100`: excess `99`, pool pays `1`, owner loss `98 > 4`, net distribution `-47`, date-1 resources sum to `-92`, so the conclusion fails for any data.
* Composition: The headline composes the stage-400 cycle with the `FundedProtection` pool waterfall; the witness instantiates that composition.
* Hollow test: The path and equilibria are derived; loss, reserve, output and pool resources are supplied parameters, as the stage states. Label unchanged: PROVED.
