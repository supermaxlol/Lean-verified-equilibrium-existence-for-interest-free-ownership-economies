# Stage 1169: Firm optimal compute demand

**Module:** `formal/FirmOptimalComputeDemand.lean`
**Status: PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## What is proved

Goods firms choose compute. Given price `p > 0` and fixed `K`, `L`, profit
is `Y A α γ K L C - p * C - rent * K - wage * L` with Stage 1167 output
`Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`, `0 < γ < 1`. Derived demand is
`Cstar p = (γ * A * K ^ α * L ^ (1 - α - γ) / p) ^ (1 / (1 - γ))`.
No condition on `α` is needed: with `K`, `L` fixed, the non-compute factors
enter only as a positive constant.

- `cstar_pos`, `cstar_pow`: demand is positive and
  `Cstar ^ (1 - γ) = γ * A * K ^ α * L ^ (1 - α - γ) / p`.
- `demand_derived`: expenditure at the optimum is the compute share of
  output, `p * Cstar = γ * Y A α γ K L Cstar`: an optimum, not accounting.
- `marginal_at_cstar`: Stage 1167 marginal product at `Cstar` equals `p`.
- `profit_max`: `Cstar` is the unique global maximiser over `C ≥ 0`
  (weighted AM–GM / concavity of `C ^ γ`); every other feasible quantity
  earns strictly less.
- `optimal_iff_marginal`: for `C > 0`, optimality iff
  `γ * Y A α γ K L C / C = p`.
- `demand_strictAntiOn_price`, `output_strictAntiOn_price`: demand and
  optimal output strictly decreasing in price.
- `demand_scaling`, `price_output_tradeoff`: exact comparative statics;
  price elasticity `-1 / (1 - γ)`; doubling `p` scales demand by
  `2 ^ (-(1 / (1 - γ)))` and output by `2 ^ (-(γ / (1 - γ)))`.
- `theta_not_needed`: at `θ = 0` Stage 1146 taste spending is zero, yet
  productive derived demand is positive with expenditure `γ * Y`.
- `demand_vanishes_high_price` (NEGATIVE): `p → ∞` gives `Cstar → 0` and
  optimal output `→ 0` (essentiality). No positive-output optimum at
  arbitrarily expensive compute.
- `demand_unbounded_low_price` (NEGATIVE): `p → 0⁺` gives `Cstar → ∞`.
  The firm side alone does not pin the price; supply must.
- `witness1169_profit_max` — concrete witness
  (`A = K = L = p = rent = wage = 1`, `α = 1/4`, `γ = 1/2`)
  applying `profit_max` by name.
- `negative1169_dropping_hγ1` (NEGATIVE) — dropping named hypothesis
  `hγ1` (`γ < 1`): `γ = 2` with `0 < γ` retained, profit at
  `C = 10` exceeds profit at `Cstar`, so `Cstar` is not the global
  maximiser.

16 audited declarations, each with `#print axioms`.

## Supplied vs derived

Supplied: price `p`, fixed factors `K`, `L`, shares `α`, `γ`, productivity
`A`, fixed-factor prices `rent`, `wage`. Derived: `Cstar`, expenditure
share, price responses, both price boundaries.

## Built on

Stage 1167 (`ComputeAugmentedProduction.Y`, `rC`, `rC_eq`), Stage 1146
(`ComputationalOwnershipEquilibrium.no_compute_demand`). Stage 1168 is not
imported (integrated but not imported here; binding is OPEN); the expenditure-share identity is proved here
directly as an optimum. Stage 1136 is the supply-side mirror and is not
cited.

## Not claimed

`K` and `L` are given, not jointly chosen; `p` is given, not cleared
against operator supply; compute resource cost is not netted from goods
output here. One side of a market, not an equilibrium. No number about a
real economy.

## Compile status

Backfill witness/NEGATIVE not compiled; no CI verdict in evidence
for them.
