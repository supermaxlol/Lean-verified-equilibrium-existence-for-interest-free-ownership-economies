# The rule on idle compute is not needed at yearly numbers, while financing stays open

Module: `CoreIdleYearly.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopHoursVoteCut.idle_votes` has a rule: firms use at most the compute they would want
under the heaviest levy on wages, and the rest stands idle. Without the rule there may be no
equilibrium (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`), in an economy whose numbers are far
from yearly ones. `split_votes` needs no rule when compute is scarce at the start and wears
out fast enough. But its condition looks one date ahead, and it is met here only when
compute loses about a third a year. **This file looks several dates ahead. Then a fifth a year is enough,
with everything else at yearly numbers, as long as financing is never shut.**

## The argument

1. A household values a unit today at least as it values what the unit returns next date.
   Its consumption is then at most `g` times its mean at the next nodes (`save_ge`, `margin_mean`).
   This is linear, so it holds for all people together. Consumption here is what is left after the
   cost of work.
2. Compute can stand idle at a next node only if capital fell a lot. Then people ate capital. By
   step 1 they go on eating at least that much, divided by `g` each date, in the mean.
3. Output later is at most what is made at full use of compute, however much compute is
   built meanwhile (`Y_le_top`). That is a power of capital below one. So its mean is at
   most the power of the mean (`ahead_pow`).
4. A few dates later the mean of capital would be below zero (`runs_down`). So capital never
   falls that far.

## Results

- `runs_down` (**PROVED**): the four steps, on any tree without a last date.
- `save_ge` (**PROVED**): the saving condition on the tree of all histories, at any returns and
  incomes, whether or not a household carries claims.
- `stays_scarce` (**PROVED**): compute is never above demand under the heaviest levy on wages.
- `split_votes_slow_wear` (**PROVED**): the conclusion of `split_votes`, with
  `WearsSlow` in place of `Wears` and financing open. A vote equilibrium with no last date and no rule
  on the use of compute. A voter compares every split on the ballot and every share of
  investment, and output and rent there are those of the economy's own labour market.
- `slow_witness` (**PROVED**, non-vacuity): capital's share a third, capital loses 8% a year and
  compute 20%, patience `0.96` and `0.94`, curvature two, hours that respond one for one to pay,
  a levy of 1% of output or 2% after a bad year. Three dates ahead are enough.

## NEGATIVE

- `one_date_NEGATIVE`: at these numbers the condition of `split_votes` cannot be met, whatever its two
  free numbers are. So looking further ahead is what does it.
- `CompleteLoopHoursVoteTight.no_wear_NEGATIVE`: with no wear at all compute does stand idle on a
  finite tree with a closure.

## Limits

- **Financing is open at every node.** Where it is shut, some people would like to save more and
  can't, so step 1 fails for them. By hand, those who still can may then eat into capital because the
  others will save later. With cuts the older condition stands: about a third a year at these numbers. Cuts
  with slower wear are **OPEN**.
- **Compute is scarce at the start.** A start with too much of it, without the rule, is **OPEN** at
  yearly numbers.
- Every household has some labour, or it is impatient enough: `β (1 - δ) ^ (1 - σ) < 1` (`hj`).
- `WearsSlow` is enough and is not shown to be needed. It depends on the shares and on the levy: with
  a heavier levy or a larger share of compute, compute has to wear out faster. The numbers are an
  example and are not fitted.
- The other limits are those of `split_votes`: the levy's size is given, households do not work
  less when they are richer, all have the same response of hours to pay, nobody borrows, and
  uniqueness is not claimed. This file proves no accounts. The uses of output are named in
  `CompleteLoopHoursVoteJoin`. No claim pays interest.
