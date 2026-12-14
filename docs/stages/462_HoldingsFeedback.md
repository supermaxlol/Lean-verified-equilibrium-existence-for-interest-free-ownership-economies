# Stage 462: infinite horizon with holdings-to-contribution feedback

Status: PROVED

File: [`formal/HoldingsFeedback.lean`](../../formal/HoldingsFeedback.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Setup
- Output from contributions is paid pro rata to holdings.
- Household `i` with share `x_i` keeps fraction `x_i` of what its own contribution produces, so it contributes `c_i = θx_i/κ`.
- Contributions buy units one for one: `u_i' = u_i + c_i`.

## Results
- `step_eq`, `total_step`: `u_i' = u_i(1 + θ/(κN))` and `N' = N(1 + θ/(κN))`, so every holding grows by the same factor.
- `share_step`, `iterate`: shares are exactly preserved at every date. The incentive effect (bigger owners contribute more) and the dilution effect cancel, so concentration neither grows nor shrinks.
- `surplus_formula`: per-period surplus is `θ²/κ − (θ²/(2κ))Σx_i²`. It depends on the distribution only through the concentration index `Σx_i²`.
- `surplus_iterate`, `discounted`: surplus is the same at every date, and the infinite-horizon discounted total is `surplus(u₀)/(1−β)`, fixed by initial holdings.
- `equal_best`, `equal_attains`: by Cauchy–Schwarz, `Σx² ≥ 1/n`, so the discounted total is largest under equal initial holdings, and equal holdings attain the bound.

Under holdings-based payouts, initial inequality is permanent and lowers output in every period. Compare 455 and 459, where contribution-based issuance can wash endowments out.

## Open
- Mixed rules, with payouts partly to contributions and partly to holdings.
- Risk aversion in this dynamic.
- Non-quadratic costs.
