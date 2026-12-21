# Stage 1158 — Strategic compute competition

**Status: PARTIAL.** Integrated in v2.31; compiled in the library (Stage 1154
must land first for `CostBasedComputeDispatch`). The module was checked
against stubbed signatures of the Stage 1154/1133 imports it cites and
compiled clean there; CI on the integrated tree is the real check. No
compiled claim is made here.

## What this stage does

Every clearing so far is competitive: Stage 1133/1137 price equals cost,
Stage 1154 dispatch minimises cost, Stage 1155 price is marginal cost or
spending over capacity, Stage 1157 entrants evaluate rent at clearing
prices. Nobody chooses quantity knowing their choice moves price. This
stage introduces strategic quantity-setting (Cournot form): each operator
chooses `x j ≤ cap j`, price is set by demand at total quantity, profit
is `(p(Q) - c j) * x j`.

Demand form is faced head-on. Headline results use linear inverse demand
`p(Q) = A - B * Q`, not Stage 1133's spending demand `p = M / Q`, because
under pure spending demand a single strategic operator has no
profit-maximising quantity at all (NEGATIVE below). Strategic analysis
needs demand elasticity or a reservation price; which form the programme
adopts generally is a later question and is not settled here. The bridge
to 1133's form is the share-markup identity.

Supplied: costs and capacities (Stage 1153), demand curve, active
operator set (Stage 1157; entry deterrence not claimed), shared inputs
only through `cap`. Derived: Nash definition, markup equations,
withholding, symmetric closed form and interior uniqueness, competitive
limit as finite bounds, binding-cap recovery, degeneracy NEGATIVE.

## Results (12 audited declarations)

- `stratProfit_update` — deviation profit as concave quadratic in own
  quantity against rival quantity.
- `markup_equation` — Nash iff first-order conditions: interior margin
  `A - B * Q - c j = B * x j`, priced-out boundary, capacity boundary
  (would expand if it could). Engine for the stage; both directions
  algebraic.
- `spending_demand_markup` — under `p = M / Q` with positive rival
  quantity, interior best response has margin `p * (x j / Q)`: price
  times market share.
- `interior_aggregate` — asymmetric interior Nash total pinned by costs,
  shares pinned by own cost; contrast Stage 1137 `split_free`.
- `symmetric_equilibrium` — closed form `(A - c₀) / (B * (n + 1))` is
  Nash (explicit witness) and the unique interior Nash. General
  existence with binding caps/arbitrary costs not claimed.
- `withholding` — strategic total strictly below competitive quantity
  `(A - c₀) / B`, price `(A + n * c₀) / (n + 1)` strictly above cost,
  excess capacity idle at above-cost price. Distinct from Stage 1151
  bottleneck idle and Stage 1155 scarcity.
- `competitive_limit` — share `≤ ε` bounds margin by `ε * p`; symmetric
  margin `≤ (A - c₀) / n` finite bound; zero margin recovers Stage 1133
  `long_run_iff`. No filter limit claimed.
- `binding_caps_competitive` — all at capacity: each would expand, and
  under the stated merit-order hypothesis dispatch is cost-minimal at
  its total (Stage 1154 `merit_order_optimal`). Exact hypothesis stated;
  high-cost operator at capacity is not merit order in general.
- `symmetric_equilibrium_witness` — `symmetric_equilibrium` applied by
  name at one operator, `A = 3`, `B = 1`, cost `1`, capacity `10`.
- `symmetric_equilibrium_NEGATIVE_dropping_hcA` (NEGATIVE) — cost `5`,
  dropping only the named hypothesis `hcA : c₀ < A`; closed-form
  quantity negative, not Nash.
- `spending_demand_monopoly_degenerate` (NEGATIVE) — profit `M - c₀ * Q`
  strictly decreasing in `Q`, supremum `M` unattained; strategic
  competition cannot be bolted onto 1133 demand unchanged.
- `strategic_not_cost_efficient` (NEGATIVE) — cheaper operator below
  capacity while dearer produces: not pairwise merit order, same-total
  dispatch with strictly lower cost exists (Stage 1154 exchange).

## Built on

Stage 1154 (`MeritOrder`, `PairwiseMerit`, `dispatchCost`,
`merit_order_optimal`, `exchange_improves`), Stage 1133 (`LongRunEq`,
`long_run_iff`), Stage 1153 costs/capacities, Stage 1155 competitive
benchmark, Stage 1157 active set. Stage 1136's price-taking best
response gains the `B * x j` term: the operator moves price.

## Not claimed

Bertrand/price competition, differentiated products, collusion/repeated
games, strategic entry deterrence, auctions, general Nash existence
(best-response correspondences are a later stage), welfare ranking
beyond quantity/price, demand foundations from households, strategic
investment. Markup rents feeding back into Stage 1157's entry threshold
and the joint entry-plus-conduct equilibrium are left to the long-run
industry stage.

Backfill evidence: `symmetric_equilibrium_witness` and
`symmetric_equilibrium_NEGATIVE_dropping_hcA` added in this round
(12 audited declarations in the formal file, up from 10); not compiled
and no CI verdict in this evidence. Label aligned to the formal header
(**PARTIAL**), no mismatch, no upgrade.
