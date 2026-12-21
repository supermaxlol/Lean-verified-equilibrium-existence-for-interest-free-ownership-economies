# Stage 545: SelectionAS

File: [`formal/SelectionAS.lean`](../../formal/SelectionAS.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 3 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The accurate belief takes over, almost surely.

Stage 535 shows that the household with the true belief gains in expectation each period. Here, with states drawn
independently from the true law `q`, Mathlib's strong law of large numbers turns this into an almost-sure
statement.

(i) `sum_atTop`: if running averages converge to `c > 0`, the running sums tend to `+∞`.
(ii) `log_ratio_sum`: along any path of states, the log wealth ratio is its start plus the summed log belief ratios.
(iii) `mean_eq`: the expected log belief ratio under `q` is the finite sum `∑ q s (log π h s − log π k s)`.
(iv) `ratio_zero_ae`: if `h` holds the true belief and `k` does not, `W k / W h → 0` almost surely.
(v) `share_one_ae`: if `h` alone holds the true belief, `h`'s wealth share tends to one almost surely.

Assumptions: states i.i.d. with law `q` (positive, summing to one); beliefs positive and summing to one; the wealth
ratio moves by the belief ratio each period (stage 528 with a common saving fraction, stage 535 (i)).

Status: PROVED under these assumptions. Different saving fractions add a deterministic drift `log (b h / b k)` per
period, not covered here. "Accurate" means equal to `q`; nothing here says which beliefs are better in any other
sense.

Witness/NEGATIVE backfill: `ratio_zero_ae_witness` applies `ratio_zero_ae` to i.i.d. fair-coin states (product measure `witnessμ` on paths, coordinate projections), true belief `![1/2, 1/2]` against `![1/4, 3/4]`, with wealth the product of belief ratios. `ratio_zero_ae_NEGATIVE` drops `hwrong` (`π k ≠ q`): in the same model with both households holding the true belief and constant wealths satisfying the step equation, relative wealth stays `1`, not tending to `0`. Label unchanged: PROVED under the stated i.i.d./common-saving assumptions; different saving fractions remain stage 546 and "accurate" still means only equal to `q`.
