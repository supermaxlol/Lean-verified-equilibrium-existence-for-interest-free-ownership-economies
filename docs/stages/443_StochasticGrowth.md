# Stage 443: one composed stochastic multi-period run, compared under alternative rules

Status: PROVED

File: [`formal/StochasticGrowth.lean`](../../formal/StochasticGrowth.lean). Status: **proved** (10 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 12 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage443_witness_stoch_invariants_units` applies `stoch_invariants` and `stoch_units` to the shared model with rates `1`/`1/2`, `lam = 1/2`, constant good path: date-`2` shares/resources invariants hold and units double from `6` to `12`.
* NEGATIVE: `stage443_negative_drop_rate_bound` drops `hr` (`g0 ≤ rate s`, `g0 = 1/2`) in the same two-state model: rate `-2` would take units from `6` to `-6`.
* Hollow test: the witness conclusions are run invariants and unit growth, and the NEGATIVE is failure of unit positivity; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose the pathwise invariants with a probability law or expectations (stage 445) or with evidence gating (stage 444) in one statement. Label unchanged: PROVED.
