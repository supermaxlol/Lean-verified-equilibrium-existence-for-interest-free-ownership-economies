# Stage 403: reinvestment from cycle resources

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleReinvest.lean`](../../formal/CycleReinvest.lean).

## What is proved
`demand_mono_cash`: actual CRRA demand is weakly increasing in cash. This is new, and it is proved from the accepted KKT and strict-score lemmas. `reinvestment_forms`: if a plan can form at one cash profile, it forms at any profile that dominates it. `cycle_reinvests`: at any cycle date whose resources dominate such a profile, the new enterprise forms by voluntary optimisation.
## Limits
Resources are not claimed to grow. The new issue is not shown to be in joint equilibrium with the existing market on the same date. Project selection is not modelled.
