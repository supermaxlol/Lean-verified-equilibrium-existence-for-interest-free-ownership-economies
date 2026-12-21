# Stage 472: exact long-run ownership under persistent secondary trade

Status: PROVED

File: [`formal/TradeLimit.lean`](../../formal/TradeLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits, no sorryAx).

## Setup
`e_t` is the change in a household's share caused by trade at date `t`, and `d_t = x_t − 1/n`. The stage-435 law gives `d_{t+1} = ρ_t (d_t + e_t)`, with `ρ_t ≤ ρ < 1` when `lam < 1` and the issuance rate satisfies `γ_t ≥ g0 > 0`. Stage 441 bounded `|d_t|`; this stage settles exact convergence.

## Results
- `vanishing_trade`: if `e_t → 0`, then `x_t → 1/n`. Trade may continue forever; only its size has to shrink.
- `grow_vanishing_trade`: the same holds for the actual shares of the stage-439 growing economy, with any market inputs.
- `constant_trade_limit`: with a constant rate `γ > 0` and constant trade `e`, shares converge to `1/n + ρ e/(1 − ρ)`.
- `constant_trade_misses`: if `e ≠ 0`, that limit is not `1/n`. Trade of fixed size moves the long-run share by exactly `ρe/(1 − ρ)`, so the stage-441 bound is attained.
- `exact_iff`: with a constant rate and `0 ≤ lam < 1`, `x_t → 1/n` holds if and only if `e_t → 0`.

## Open
- Whether real secondary trade vanishes. This depends on household trading behaviour, which is not modelled here.

Four tests: `vanishing_trade_witness` applies `vanishing_trade` and `exact_iff` at `γ=1`, `lam=0`, `n=2`, `e=0`, share path `1/2 + (1/2)^t/4` tending to `1/2`. `vanishing_trade_NEGATIVE` keeps `γ, lam, n` and drops the named hypothesis `he` (`e → 0`) with constant trade `e=1`: the share is constant at `3/2`, not `1/2`. Composition: the perturbation bound is stage 441's, via `perturbed_bound`. Hollow: the path and its constant negative counterpart are explicit and distinct.
