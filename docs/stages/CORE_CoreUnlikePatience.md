# Savers who differ in patience: somebody runs out of claims

Module: `CoreUnlikePatience.lean`. Label: **PROVED** for the results below, with the limits named. Whether differing patience can give two outcomes is **OPEN**. Author: Shehzad Ahmed.

`CoreOneWhenUnlike` proves one outcome for owners with impatient workers under real risk, and for any division of claims in a certain future among outcomes in which everybody holds claims at every date, with one patience and one curvature. This file is about savers who differ in patience.

## PROVED

- `euler_holder`: in a certain future with financing open, somebody who holds claims at every date saves rightly at the margin, with their own patience and curvature.
- `ratio_step`: two such holders with one curvature. What the more patient eats, over what the less patient eats, to the power of the curvature, is multiplied by the ratio of the patiences at every date. The return is the same for both, so it cancels.
- `no_two_holders`: the two cannot both hold claims at every date when the less patient eats at least a fixed amount at every date and the more patient eats at most a fixed amount.
- `somebody_runs_out`: in the setting of `CoreOneWhenUnlike`, a certain future with financing open, one curvature, two households of unlike patience, and the less patient doing some of the work. In every outcome in the band, at some date at least one of the two holds no claims. The floor under what the less patient eats is paid for by its pay. The top on what the more patient eats is paid for by the band.
- `proportion_forces_equal_patience`: if what one holder eats stays a fixed part of what the other eats, their patiences are equal. The proportion kept among savers of one patience cannot be kept among savers of unlike patience.

## NEGATIVE

- `drift_witness`: the floor on the less patient cannot be dropped. Two paths meeting the margin equations at one return, patiences `24 / 25` and `2 / 3`, curvature `2`, the more patient eating `1` and the less patient `(5 / 6) ^ t`. The ratio passes every bound. These are paths meeting the equations, not an outcome of the core.

## Limits

- Somebody holds no claims at some date. It is not shown who, and it is not shown that they stay out.
- One curvature, a certain future and financing open are used. Unlike curvature, real risk and nodes where financing closes are not covered.

## OPEN

- Whether savers who differ in patience can give two outcomes with the split fixed. In a certain future any such outcome has somebody out of claims at some date, so the proof for any division does not reach it. No example of two outcomes is known here, and none is claimed.
