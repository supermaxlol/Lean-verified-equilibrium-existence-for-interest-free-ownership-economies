# Stage 441: long-run ownership with secondary trading

Status: PROVED

File: [`formal/TradeConvergence.lean`](../../formal/TradeConvergence.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 2 clean audits).

## Setup
Stage 439 proved that shares converge to `1/n` only when households do not trade units between dates. Here trade at each date may move a household's share by any amount `e_t` with `|e_t| ≤ E`. Trade need not follow any rule.

## Results
- `perturbed_bound`: with issuance rule `lam < 1`, rates `γ_t ≥ g0 > 0` and `ρ = ρ(g0) < 1`,
  `|x_t − 1/n| ≤ ρ^t |x_0 − 1/n| + E ρ / (1 − ρ)`.
- `grow_trade_bound`: the same bound holds for the actual shares of the stage-439 growing economy (409 market step with any inputs, then issuance). Here `e_t` is the change in a share caused by that date's market step.

So trade can keep a share away from equality by at most an amount proportional to the size of trade. With no trade (`E = 0`) this recovers the 439 convergence. Under pure pro rata issuance (`lam = 1`, `ρ = 1`) no such bound holds (stage 435 `pro_rata_fixed`).

## Not proved
- That trade in any real market is bounded by a given `E`.
- Exact convergence to `1/n` when trade does not die out.
