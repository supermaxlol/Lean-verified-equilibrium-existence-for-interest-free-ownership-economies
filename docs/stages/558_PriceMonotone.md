# Stage 558: PriceMonotone

File: [`formal/PriceMonotone.lean`](../../formal/PriceMonotone.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

The price of a risky project rises with its success probability.

Stage 556 finds a clearing price `q ∈ (0, π X)` for a project that fails with probability `1 − π`. Here:

(i) `clear_iff`: `a* = 1` exactly when `h π q = q (X − q) − W (π X − q) = 0`.
(ii) `price_rises`: if `π < π'` and `q`, `q'` clear at `π`, `π'` (each below its expected payoff), then `q < q'`:
     a safer project sells for more.

Status: PROVED for stage 556's economy (one project, log utility, representative household).

Witness/NEGATIVE backfill: `price_rises_witness` applies the headline at wealth `2`, payoff `4`, clearing prices `3 - √5` (probability `1 / 2`) and `3 - √3` (probability `3 / 4`), both gaps checked. `price_rises_NEGATIVE` drops `π < π'` (`hππ`) with probabilities swapped: both prices clear but the ordering conclusion fails. Label unchanged: PROVED for stage 556 economy.
