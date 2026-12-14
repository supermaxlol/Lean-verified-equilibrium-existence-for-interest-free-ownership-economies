# Stage 653: ForeseenUndefeated

Status: PROVED

File: [`formal/ForeseenUndefeated.lean`](../../formal/ForeseenUndefeated.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

**Question:** Is the foreseen rate from stage 652 one of the rates that stage 524's own pool vote can return?

**Answer:** Yes. `median_undefeated`: under concave values, any weighted median of the favourites is undefeated, not only a median that is itself a favourite (which is what 494's `condorcet` covers). Take any rival rate `x`. The households whose favourite lies on the other side of the median from `x` hold at least half the weight, and they weakly prefer the median (`concave_between`). So `foreseen_cundef` gives: the 652 rate satisfies 524's `CUndef` at the incomes it induces.

**Limit:** 524's `csel` is an arbitrary fixed choice among the undefeated rates. If several rates are undefeated (an even split), `csel` may pick a different one. Adding one rule, "among undefeated rates, keep the anticipated one", makes the anticipated rate the voted rate.
