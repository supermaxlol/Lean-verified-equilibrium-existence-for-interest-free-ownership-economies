# Stage 443: one composed stochastic multi-period run, compared under alternative rules

Status: PROVED

File: [`formal/StochasticGrowth.lean`](../../formal/StochasticGrowth.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 clean audits).

## Setup
A shock path `ω` (any set of states, any path) picks two things at each date:
- the stage-409 market inputs: losses (adverse events included), output, income, reserves, pool and distributions;
- the reinvestment rate, which is at least some `g0 > 0`.

`run ω` alternates the market step and paid issuance, as in the stage-439 growing economy.

## Proved on every path
- **Every date:**
  - the 409 equilibrium holds;
  - each loss is absorbed exactly by reserve, protection pool, owners (limited liability) and write-off;
  - shares sum to 1 and resources are positive;
  - units grow by `1 + rate`.
- **Non-anticipation:** the state at `t` depends only on shocks before `t`.
- **Alternative governance rules on the same path:**
  - pro rata (`lam = 1`), no secondary trade: initial shares are permanent;
  - mixed (`lam < 1`), no secondary trade: every share converges to `1/n`;
  - mixed with secondary trade of at most `E` per date: distance from `1/n` is at most `ρ^t·(initial) + Eρ/(1−ρ)`;
  - pro rata gives the stronger contribution incentive (stage 442), so the comparison is a trade-off, not a ranking.
- **Two-state instance:** rates 1 and 1/2 with `lam = 1/2` give `ρ = 5/6`.

## Not proved
- A probability law over paths. Results hold path by path, which says nothing about expected values.
- Evidence gating inside this growing run. Stage 430 gates the run with fixed units only.
