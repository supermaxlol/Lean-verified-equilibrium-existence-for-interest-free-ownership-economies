# Stage 399: formation hands off to the next ownership market


Restriction: formation equilibrium and realised state are supplied. This stage proves the handoff conditional on them, not formation existence.
Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleHandoff.lean`](../../formal/CycleHandoff.lean).

## What is proved
* `cycle_continues`: take the holdings of an accepted voluntary formation (`PrimaryCRRAFormation.Equilibrium`) and a realised state `s` with operating loss `L`. If the loss left after the reserve, `max(L − B, 0)`, is at most `N · output(s)`, then an ownership-market equilibrium exists in which formation holdings are the initial ownership. Each household's resources are income plus its share of output minus its share of the loss.
* `resources_nonpos_of_large_loss`: above that boundary, with owners bearing the full loss, a household's resources can be non-positive.
## Limits
Output, income and loss are supplied data. Formation and the next market are sequential, not one simultaneous equilibrium.
