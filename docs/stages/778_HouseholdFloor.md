# Stage 778 — HouseholdFloor: a savings floor for each household under pooling

Status: PARTIAL

File: [`formal/HouseholdFloor.lean`](../../formal/HouseholdFloor.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 3 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `IncomeFloor`.

## What it closes
688 bounds aggregate savings from below. Its note leaves open "a floor state by state for each household (the
bound is aggregate)". This stage gives the household floor when the voted income pool stays active.

## Statements
- `after_ge`: pooling at rate `τ` leaves every household at least `τ` times mean resources.
- `sum_after`: the income pool only redistributes.
- `hh_step`: in every period, each household's new savings are at least `a · τ_t / N` times aggregate new savings.
  Here `τ_t` is the voted pooling rate and `a` the lower bound on saving propensities.
- `household_floor`: under 688's hypotheses, if every voted rate along the path is at least `τ0 ≥ 0`, then from
  period 1 on every household's savings are at least `a · τ0 · F / N`. `F > 0` is 688's aggregate floor.

## Not claimed (still OPEN)
- A household floor with no lower bound on the voted rate. Without pooling, 607 drives a non-contributing household's
  share to zero (share model), but a vanishing share does not rule out an absolute floor when aggregate savings grow.
- Conditions on primitives that guarantee the voted rate stays above `τ0` (494 `pool_vote` gives a positive rate when
  a strict majority wants pooling; a uniform bound is not proved).

## Status
PROVED (conditional on the voted rate). `HouseholdFloor.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 3 audited
statements. Confirmed by the release CI build.
