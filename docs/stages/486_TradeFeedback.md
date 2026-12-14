# Stage 486: secondary trade that responds to holdings

Status: PROVED

File: [`formal/TradeFeedback.lean`](../../formal/TradeFeedback.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 6 clean audits, no sorryAx).

## Setup
This is the stage 435/439 issuance law with secondary trade, as in stage 472: `y_{t+1} = step(γ, lam, n, y_t + e_t)`. Stage 472 took the trade `e_t` as a given sequence. Here trade depends on the household's own distance from the equal share, `d_t = y_t − 1/n`. Then `d_{t+1} = ρ(d_t + e_t)` with `ρ = (1 + γ lam)/(1 + γ)` (`dev_step`).

## Results
- `bounded_response`: if `|e_t| ≤ β|d_t|` with `β ≥ 0` and `ρ(1 + β) < 1`, then `y_t → 1/n`. Trade that is small relative to the distance from equality cannot stop equalisation, whatever its sign.
- `linear_closed`, `linear_iff`: for linear trade `e_t = β d_t`, `d_t = (ρ(1 + β))^t d_0`. So `y_t → 1/n` if and only if `d_0 = 0` or `|ρ(1 + β)| < 1`.
- `rebalancing_converges`: rebalancing trade (`−1 ≤ β ≤ 0`, where households above the equal share sell part of their excess) always gives convergence when `γ > 0` and `0 ≤ lam < 1`.
- `momentum_persists`: momentum trade with `β ≥ γ(1 − lam)/(1 + γ lam)` (households above the equal share buy more) prevents convergence from every unequal start.

## Reading
The long-run effect of secondary trade depends on how trade responds to holdings. Issuance-driven equalisation survives rebalancing and weak momentum. It does not survive momentum at or above the threshold `γ(1 − lam)/(1 + γ lam)`.

## Open
- The trade rule is assumed, not derived from household optimisation.
- Feasibility of the trades (shares staying in `[0, 1]`) is not checked.
- Nonlinear and market-wide trade rules (trade that depends on other households' holdings).
