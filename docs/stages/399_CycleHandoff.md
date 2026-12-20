# Stage 399: formation hands off to the next ownership market


Restriction: formation equilibrium and realised state are supplied. This stage proves the handoff conditional on them, not formation existence.
Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleHandoff.lean`](../../formal/CycleHandoff.lean).

## What is proved
* `cycle_continues`: take the holdings of an accepted voluntary formation (`PrimaryCRRAFormation.Equilibrium`) and a realised state `s` with operating loss `L`. If the loss left after the reserve, `max(L − B, 0)`, is at most `N · output(s)`, then an ownership-market equilibrium exists in which formation holdings are the initial ownership. Each household's resources are income plus its share of output minus its share of the loss.
* `resources_nonpos_of_large_loss`: above that boundary, with owners bearing the full loss, a household's resources can be non-positive.
## Limits
Output, income and loss are supplied data. Formation and the next market are sequential, not one simultaneous equilibrium.

Four tests (fix brief section 1). Witness:
`witness_formation_then_continuation` checks every hypothesis on a
concrete plan (cap `2`, physical cost `1`, buffer `1`, outside `0`),
two identical buyers (cash `3`, unit curvatures, income, weight and
output in both states) and unit period-2 data, with realised state
`0` and loss `L = 1` absorbed by the buffer; the cost-demand condition
is proved from `positive_score_below` (each demand at the floor price
`1` exceeds `1`), and `formation_then_continuation` is applied.
NEGATIVE: `formation_then_continuation_NEGATIVE` drops the named
hypothesis `hL : max (L - P.buffer) 0 ≤ supply P * E.output s` with
loss `L = 100`; the cost-demand condition still holds, but period-2
resources then sum to `-95` at any formation equilibrium while
period-2 consumption is positive and must clear against them, so the
conclusion fails. Composition: the file imports the formation and
ownership-limit stages and the headline composes both; the concrete
plan, economy and data are defined here. Hollow: the formation
equilibrium, period-2 prices, consumption and holdings are derived by
the headline, not supplied.
