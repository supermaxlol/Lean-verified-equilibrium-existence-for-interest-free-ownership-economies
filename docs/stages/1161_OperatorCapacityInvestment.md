# Stage 1161 — OperatorCapacityInvestment

**Status: PARTIAL** (aligned to the formal header; no upgrade).
Symmetric equilibrium exact; asymmetric existence, dynamics and
welfare not claimed. Backfill witness/NEGATIVE below are not
compiled and no CI verdict is in evidence for them.

## What is proved

Operators simultaneously choose next-period serviceable capacity `K j`
against stated spending `M`. Price clears in Stage 1155's full regime at
`M / ∑ K`; payoff is the revenue share of spending net of unit capacity
cost `c + u` (operating cost plus holding/replacement charge, instantiated
as `q * δc + holding` so only capacity rent, not shared-input rent, is
operator income).

- `payoff_difference_factorisation` — exact identity
  `π(k) - π(k') = (k - k') * (M * R / ((k + R) * (k' + R)) - (c + u))`
  against rivals' total `R`. Best response is read off the sign of the
  bracket; no calculus.
- `best_response_iff` — best response iff corner
  (`K j = 0 ∧ M ≤ (c + u) * ∑ K`) or interior first-order condition
  (`M * (∑ i ≠ j, K i) = (c + u) * (∑ K)^2`). Necessity by explicit
  deviations.
- `symmetric_nash_exists` — for `n ≥ 2`, equal capacities
  `M (n-1) / (n^2 (c+u))` are Nash; total `M (n-1) / (n (c+u))`, price
  `n (c+u) / (n-1)`, per-operator profit `M / n^2`. Explicit construction,
  no fixed-point theorem.
- `nash_markup_and_underinvestment` — markup exactly `(c+u)/(n-1) > 0`;
  capacity is the fraction `(n-1)/n` of competitive `M/(c+u)`, strictly
  below. With `u = q * δc + holding` replacement is funded at Nash:
  strategic restraint, not scarcity of funds, holds capacity down.
- `nash_not_planner` (NEGATIVE) — joint profit is `M - (c+u) * ∑ K`,
  decreasing in total capacity, so a cartel restricts below Nash; Nash
  total is below competitive capacity, so buyers get less than Stage 1163.
  Nash is neither joint-profit- nor output-maximising.
- `entry_deterrence_boundary` — inactive operator stays out iff
  `M ≤ (c+u) * ∑ K`. Interface to Stages 1157/1163; entry not modelled.
- `investment_instantiation` — additions `K j - (1 - δc) * cap j`
  aggregate and price at `q` exactly, non-negative under irreversibility;
  payoff decomposition at `u = q * δc + holding`. Additions enter
  Stage 1147 `stock_flow` and Stage 1149 capex; dispatch at `M / ∑ K` is
  Stage 1155 full-regime clearing.
- `tied_input_blocks_investment` (NEGATIVE) — above a shared-input bound
  `B`, capped payoff is strictly decreasing in own capacity; no best
  response sits above `B`. Hardware investment alone cannot relax a grid
  bottleneck (Stages 1151/1160).
- `monopoly_degenerate` (NEGATIVE) — with no rivals there is no best
  response under fixed spending. The single-operator problem is bang-bang
  at a supplied price: Stage 1125's threshold, cited as
  `price_given_threshold`.

- `witness1161_symmetric_nash` — concrete witness (`Fin 2`,
  `M = 8`, `c = u = 1`) applying `symmetric_nash_exists` by name.
- `negative1161_dropping_hn` (NEGATIVE) — dropping named hypothesis
  `hn` (`2 ≤ Fintype.card J`): one operator, symmetric capacity `0`
  is not Nash. (13 audited declarations in total.)

## Supplied versus derived

Supplied: spending `M`, costs `c, u`, operator set, full-regime price
form, irreversibility convention. Derived: best-response characterisation,
symmetric Nash with exact price/capacity/profit, markup and
underinvestment fraction, cartel and competitive comparisons, entry
boundary, bottleneck blockage.

## Built on

Stage 1125 (`threshold_iff` — one operator, price given), Stage 1154/1155
(dispatch, full-regime price), Stage 1150 (required replacement),
Stage 1160 (only capacity rent funds replacement), Stage 1133
`long_run_iff` and Stage 1137 `zero_profits` (competitive benchmark).
Stage 1158 chose dispatched quantity given capacity under linear demand;
here capacity itself is chosen under spending demand — a different margin.

## Not claimed

Asymmetric-cost existence in general, repeated-game equilibria, entry
dynamics, welfare ranking (Stage 1166), demand feedback, any number about
a real economy. Numbering: this is plan Stage 1163 in PLAN_V2 Wave 2;
the renumbering must be resolved before integration.
