# Stage 442: contributions respond to the payout rule

Status: PROVED

File: [`formal/EndogenousContribution.lean`](../../formal/EndogenousContribution.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Setup
- `n` households each choose a contribution `y ∈ [0, C]` at cost `k` per unit. Output is `θ` per unit contributed.
- Output is paid by the stage-435 mixed rule: a fraction `lam` pro rata to contribution, the rest split equally.
- Each household's private marginal return is `m = θ(lam + (1 − lam)/n) − k`.

## Results
- `pay_eq`: payoff is linear in a household's own contribution, with slope `m` whatever the others do.
- `best_full`, `best_zero`: if `m > 0`, contributing the maximum is strictly best; if `m < 0`, contributing nothing is.
- `equal_free_ride`: under equal split with `θ < nk`, nobody contributes, even when each unit creates more than it costs. `pro_rata_contributes`: under pro rata with `k < θ`, everyone contributes fully.
- `tradeoff`: for `n > 1`, raising `lam` strictly raises the incentive `m`. It also strictly raises the stage-435 factor `ρ`, which slows the convergence of shares to equality.
- `example3`: with `n = 3`, `θ = 2`, `k = 1`, equal split gets no contributions and pro rata gets full ones. The middle rule `lam = 1/2` still gets full contributions (`m = 1/3`) and still deconcentrates ownership (`ρ = 3/4`).

The mathematics states the trade-off; it does not choose `lam`.

## Not proved
- Nonlinear costs or risk aversion.
- Contributions that feed into later-period ownership. Here contributions are one-shot.
