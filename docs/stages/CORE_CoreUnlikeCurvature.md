# Unlike curvature as well: somebody still runs out of claims

Module: `CoreUnlikeCurvature.lean`. Label: **PROVED** for the results below, with the limits named. Whether differing patience or curvature can give two outcomes is **OPEN**. Author: Shehzad Ahmed.

`CoreUnlikePatience` proves savers who differ in patience cannot all hold claims at every date, with one curvature. This file drops that. The curvatures may differ as well.

## PROVED

- `weighted_step`: two holders, unlike patience and unlike curvature allowed. What the first eats, to the power of its own curvature, over what the second eats, to the power of its own, is multiplied by the ratio of the patiences at every date. The return cancels. Reuses `CoreUnlikePatience.euler_holder` for each holder.
- `no_two_holders_unlike_curvature`: the two cannot both hold claims at every date when the less patient eats at least a fixed amount and the more patient at most a fixed amount. The weighted ratio would pass every bound.
- `somebody_runs_out_unlike_curvature`: in the setting of `CoreOneWhenUnlike`, a certain future with financing open, unlike patience, curvatures anything, the less patient doing some of the work. In every outcome in the band, at some date at least one of the two holds no claims. The floor is paid for by its pay (`CompleteLoopAmendForever.income_floor` and `even_floor`). The top is paid for by the band (`Givens.eat_top`).
- `no_all_hold_unlike_curvature`: an outcome in which everybody holds claims at every date does not exist when patience differs, whatever the curvatures are.

## NEGATIVE

- `drift_witness_unlike_curvature`: the floor cannot be dropped. Paths meeting the margin equations at one return, patiences `24 / 25` and `5 / 9`, curvatures `2` and `3`, eating `1` and `(5 / 6) ^ t`. The ratio passes every bound. Paths meeting the equations, not an outcome of the core.
- `equal_patience_witness_unlike_curvature`: unlike patience cannot be dropped. One patience, curvatures `2` and `3`, both eating `1`, meets the margin equations and nothing drifts. Unlike curvature on its own forces nobody out.

## Limits

- Somebody holds no claims at some date. It is not shown who, and it is not shown that they stay out.
- That an outcome in the band exists at all is not shown here.
- A certain future with financing open is used. Real risk and nodes where financing closes are not covered.
- The proportion step is not extended to unlike curvature.

## OPEN

- Whether savers who differ in patience, or in curvature, can give two outcomes with the split fixed. No example of two outcomes is known here, and none is claimed.
