# Stage 1154 — CostBasedComputeDispatch

**Status: PARTIAL.** Merit-order dispatch across heterogeneous operators: cheapest
first up to capacity, marginal cost sets the price, infra-marginal operators earn
rents, and the split is pinned exactly up to ties in unit cost.

## What is proved

- `exchange_improves`: moving output from a dearer to a cheaper operator with spare
  capacity keeps total output, respects bounds, lowers cost by `(c j - c i) * ε`, and
  moves shared-input use by `(a i k - a j k) * ε` per input.
- `merit_order_optimal` / `pairwise_merit_of_optimal` / `merit_order_of_optimal`: in
  the unconstrained regime (shared input constraints absent or slack), optimal
  dispatch is merit-order at some threshold `λ`, and merit-order dispatch is optimal.
  Sufficiency survives shared constraints, since they only shrink the comparison set.
- `dispatch_unique_of_distinct_costs`, `partial_unique`: distinct unit costs pin the
  dispatch exactly; two partial operators in a merit-order dispatch have equal cost.
  This is the precise sense in which heterogeneity resolves Stage 1137's `split_free`.
- `aggregate_identities`: demand met, shared-input slack non-negative, cost equals
  `λ * D - ∑ j, (λ - c j) * x j`; common requirements recover Stage 1137's
  `inputs_clear` with derived rather than supplied shares.
- `marginal_price_clearing`: at price `λ > 0` with demand `D = M / λ`, revenue is
  spending `M`, marginal operators earn zero, dispatched infra-marginal operators earn
  positive rent, no operator is dispatched at a loss, and aggregate rent is
  `M - dispatchCost c x ≥ 0`. Stage 1137's `zero_profits` is the equality case.
- `shadow_price_sufficient`: merit order in effective cost
  `c j + ∑ k, μ k * a j k` with non-negative multipliers and complementary slackness
  (the shape of Stage 1135 `slack_free`) is cost-minimal among all feasible
  dispatches. Weak duality, proved directly.
- `merit_order_can_be_infeasible` (NEGATIVE): cheapest-first dispatch can violate a
  shared grid constraint while a feasible dispatch exists at strictly higher cost
  (explicit two-operator instance). A rule looking only at `c j` and `cap j` can be
  infeasible; effective cost is the correct ordering when inputs bind.
- `ties_not_pinned` (NEGATIVE), `identical_costs_recover_1137`: equal marginal costs
  leave shares undetermined by cost minimisation; all costs equal recovers Stage
  1137's zero-profit, split-free industry. Heterogeneity pins the split exactly where
  costs differ and nowhere else.
- `infeasible_above_capacity`: demand above total capacity, or above what a shared
  input can support, admits no feasible dispatch.
- `merit_order_optimal_witness`: `merit_order_optimal` applied by name at
  costs `1, 2`, capacities `10, 10`, demand `12`, dispatch `(10, 2)` at
  threshold `2`; no feasible dispatch meeting demand is cheaper.
- `merit_order_optimal_NEGATIVE_dropping_hx` (NEGATIVE): same costs,
  capacities and demand with reversed dispatch `(2, 10)`, dropping only the
  named hypothesis `hx : MeritOrder c cap x lam`; cost `22` exceeds the
  merit-order cost `14`, so optimality fails.
- `dispatch_cost_is_input_bill`: at Stage 1153 unit costs `unitCostOp q a j`,
  dispatch cost is exactly the input bill at common prices `q`.

## Supplied versus derived

Supplied: operator costs and requirements (Stage 1153), capacities at the dispatch
date (Stage 1151 available capacity), shared input capacities (Stage 1135), demand
(Stage 1152 workload, or spending in `marginal_price_clearing`), shadow prices where
invoked, and existence of a minimiser where optimality is hypothesised. Derived: the
merit-order characterisation, threshold `λ`, aggregate identities, infra-marginal
rents, uniqueness under distinct costs, multiplicity under ties, infeasibility above
capacity.

## Not claimed

Existence of shadow prices for an optimal dispatch under binding shared inputs (LP
strong duality, not in the programme), rationing under excess demand (Stage 1159),
tied bottleneck rent split (Stage 1160), entry or capacity choice (Stages 1157/1163),
strategic bidding (Stage 1158), multi-date clearing (Stage 1155), real-economy
numbers.


Backfill evidence: `merit_order_optimal_witness` and `merit_order_optimal_NEGATIVE_dropping_hx` added in this round (16 audited declarations in the formal file, up from 14); not compiled and no CI verdict in this evidence. Label aligned to the formal header (**PARTIAL**), no mismatch, no upgrade.

## Built on

Stage 1153 (`unitCostOp`, `aggregate_cost`), Stage 1135 (shared capacities,
`slack_free` shape), Stage 1133 (demand shape `D = M / p`; `long_run_iff` needs a
single cost and does not apply), Stage 1137 (recovered as the all-tied case).
