# Stage 493: SavingChoice

Status: PROVED

File: [`formal/SavingChoice.lean`](../../formal/SavingChoice.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The saving rate is a household choice.

A household with resources `y > 0` consumes `c > 0` now and buys units `v ≥ 0` at prices `q`, with
`c + q·v ≤ y`. It values `log c + γ Σ_s π_s log W_s(v)`, where `γ > 0` weights the wealth it carries
into the next period.

(i) `joint_optimal`: consuming `y/(1+γ)` and holding a `Kelly` portfolio of size `γ y/(1+γ)` is
    optimal among all affordable plans, whatever the prices and payoffs.
(ii) `joint_unique`: every affordable plan that does as well has the same consumption and the same
     wealth in every state.

So the saving rate `γ/(1+γ)` of stage 491 is derived from preferences when wealth carried forward is
what the household values. The household does not foresee later transfers: with wealth valued
through future pooling or founders' surplus, the saving rate would not be constant.

## Witness/NEGATIVE backfill
- `joint_optimal_witness`: one state, one issue paying `1`, beliefs `![1]`, `γ = 1`, `y = 2`, price/candidate `![1]` (`Kelly` checked directly), alternative `c = 1/2`, `v = ![1]`; all hypotheses checked and `joint_optimal` applied.
- `joint_optimal_NEGATIVE`: same model and checked `Kelly` candidate, named hypothesis `hb` (budget `c + q·v ≤ y`) dropped at `c = 2`, `v = ![1]` (`2 + 1 ≤ 2` fails, all other hypotheses retained); then `U = log 2 > 0`, the candidate value, so optimality fails.
- Composition: `joint_optimal` itself composes `gap` (via `spend_bound` from stage 483) with `log_gap`. Foreseeing later transfers/pooling remains outside the stage, as above.
