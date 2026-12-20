# Stage 403: reinvestment from cycle resources

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 7 declarations with qualified `#print axioms` lines (5 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleReinvest.lean`](../../formal/CycleReinvest.lean).

## What is proved
`demand_mono_cash`: actual CRRA demand is weakly increasing in cash. This is new, and it is proved from the accepted KKT and strict-score lemmas. `reinvestment_forms`: if a plan can form at one cash profile, it forms at any profile that dominates it. `cycle_reinvests`: at any cycle date whose resources dominate such a profile, the new enterprise forms by voluntary optimisation.
## Limits
Resources are not claimed to grow. The new issue is not shown to be in joint equilibrium with the existing market on the same date. Project selection is not modelled.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_cycle_reinvests` applies `cycle_reinvests` to the stage-400 model plus a new plan (cap `2`, cost `1`, buffer `1`) and two buyers with cash `3`; financeability at cash profile `3` is proved from the score at holding `1` (`1 - 1/2 > 0`, demand exceeds `1` each at floor price `1`).
* NEGATIVE: `cycle_reinvests_NEGATIVE` drops `hnet` in the same plan/economy (financeability rechecked) with net distribution `-2`: date-1 resources sum to `-2` while date-1 consumption is positive and clears against them, so the conclusion fails for any data.
* Composition: The headline composes the stage-400 cycle with `reinvestment_forms`/`demand_mono_cash`; the witness checks the financeability hypothesis from primitives rather than supplying it.
* Hollow test: Formation at dominating dates and the cycle path are derived; preferences and the plan are supplied. Label unchanged: PROVED.
