# Stage 656: SurplusUnique

Status: PROVED

File: [`formal/SurplusUnique.lean`](../../formal/SurplusUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

**Question (654/655 open item):** Is the stage 654 step, where households foresee next period's surplus, unique?

**Answer:** Yes, when, in every state, the ratio of next period's lump sum to the return per unit saved (`c/a`) does not fall as anticipated aggregate saving rises. That happens when a larger aggregate lowers the return per unit, raises the lump sum (the pooled share of others' savings, or the surplus), or both.
- `diff_mono`: the gain from saving more falls as the anticipated aggregate rises (decreasing differences).
- `saving_antitone`: so each household's optimal saving does not rise with the anticipated aggregate. This is Topkis's argument, using 654's uniqueness of the optimum.
- `step_unique`: so total saving minus the anticipated aggregate is strictly decreasing in the aggregate, and there is at most one step.

With 654 (existence) and 655 (positivity), the 510 step with foreseen surplus exists, is positive and is unique under this condition.

**Not claimed:** uniqueness without the monotone ratio.
