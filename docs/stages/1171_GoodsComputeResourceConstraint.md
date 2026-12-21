# Stage 1171: Goods–compute resource constraint

Module: `formal/GoodsComputeResourceConstraint.lean`
Namespace: `GoodsComputeResourceConstraint`
Status: **PARTIAL** (11 audited declarations)

Stage 1146 named its gap: compute was a consumption good and its resource
cost was not taken out of goods output. Stage 1167 made compute productive,
`Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`; Stage 1168 defined net output
with the cost deducted once. This stage states the resource constraint:
consumption + goods investment + compute's real resource cost exhaust
gross output.

## Results

- `resourceCostOf_eq_inputDiversion`: the resource cost `unitCost q a * C`
  is Stage 1168's priced input diversion.
- `resource_identity`: a feasible split (`ResourceFeasible`) divides net
  output between consumption and goods investment: Stage 1130's goods
  identity with gross output replaced by net.
- `resource_cost_identity_of_supplied_prices` (headline): with spending `M = p * C` booked inside
  consumption (Stage 1146) and `p = unitCost q a` (Stage 1137 zero profit),
  `cons + invG + M = Y`, the priced input bill equals `M` exactly, and
  deducting both overstates the deduction by exactly `M`. The money paid
  is the resource cost.
- `net_le_gross`: net ≤ gross at non-negative unit cost and quantity,
  strict exactly when the resource cost is positive.
- `gamma_zero_recovers`: at `γ = 0` net output is Stage 1005 two-factor
  output less the resource cost, recovered exactly at zero resource cost.
  The regression boundary is `γ = 0`, not `C = 0`: at `γ > 0` compute is
  essential (Stage 1167 `no_compute_no_output`), so the design's
  `C = 0` recovery does not hold and is not claimed.
- `resourceCost_1147_bridge`: Stage 1147's `(1 - λ) * M_t` equals the real
  resource cost iff `(1 - λ) * p = unitCost q a` (given `M_t = p * C`,
  `C ≠ 0`). `λ` is pinned by input prices.
- `feasible_iff_net_nonneg`: a non-negative split exists iff net output
  is non-negative.
- `net_at_optimal_demand`: at Stage 1169's derived demand and zero-profit
  price, the resource cost absorbs compute's Euler share `γ * Y`; a
  feasible split divides `(1 - γ) * Y`.
- `compute_not_free` (NEGATIVE): `C > 0`, `unitCost q a > 0` ⇒ every
  feasible split falls short of gross output by exactly
  `unitCost q a * C`; booking `cons + invG = Y` overstates available
  goods by that amount: the formal form of Stage 1146's gap.

- `resource_cost_identity_of_supplied_prices_witness`: headline applied by
  name at one input with unit cost `1 / 2`, `A = K = L = C = 1`,
  `α = 1 / 4`, `γ = 1 / 2`, `cons = invG = 1 / 4`, `p = M = 1 / 2`;
  `resource_cost_identity_of_supplied_prices_NEGATIVE_dropping_hp`
  (NEGATIVE) is the same feasible split with `p = M = 1` (so `hM` holds),
  dropping only `hp : p = unitCost q a`: booking full spending overstates
  output and the headline identities fail. Backfill pair not compiled in
  this round; no CI verdict in evidence.

## Supplied vs derived

Supplied: `A`, `α`, `γ`, `K`, `L`, `C`, input prices `q`, requirements
`a`, and the split itself. Derived: resource cost, net output, feasible
split characterisation, the `λ` pinning condition.

## Built on

Stage 1168 (`Ynet`, `inputDiversion`, `inputDiversion_eq`: cited, not
redefined), Stage 1167 (`Y`, `recovers_factor_prices`), Stage 1169
(`Cstar`, `demand_derived`), Stage 1147 (`resourceCost`), Stage 1136
(`unitCost`), Stage 1137 (zero-profit price), Stage 1130 (`goods_clear`),
Stage 1146 (spending inside consumption). Stage 1170 is not imported: no
substitution result is used here.

## Status and limits

PARTIAL: the identity and deducted-once headline are closed, but `C` and
`q` are supplied: no buyer demands `C` (Stages 1169/1172), no input
market clears `q`, and the consumption/investment split is not chosen.
Joint clearing is Stage 1174. No equilibrium is claimed.

Compile status: the witness/NEGATIVE backfill above is not compiled in
this round and has no CI verdict in evidence. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Batch F hollow audit

PARTIAL identity. Spending equals price times quantity and price equals unit cost are supplied hypotheses. The theorem rearranges them. Price and quantity choice are not derived here. Headline substitutes supplied price and spending equalities into assumed feasible split.
