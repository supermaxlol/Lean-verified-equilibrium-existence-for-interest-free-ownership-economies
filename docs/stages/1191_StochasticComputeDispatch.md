# Stage 1191 — Stochastic compute dispatch

Module: `formal/StochasticComputeDispatch.lean`
Namespace: `StochasticComputeDispatch`
Status: **PARTIAL**

Fifth stage of Wave 5 (stochastic ownership economy, milestone C).
Stage 1154 dispatched a given demand across heterogeneous operators
at least cost, one date at a time; Stages 1187–1189 put demand,
technology and their joint law under finite-state Markov shocks. This
stage joins them: costs, capacities and demand are state-contingent,
the merit order is chosen state by state, and the derived objects are
expected dispatch cost, the stationary mass of capacity-shortfall
states, the value of state-contingent dispatch over any fixed
priority, and the split of expected idle capacity by cause. Three
quantifiers are kept separate throughout, per wave discipline:
statewise, in expectation (Stage 1040 one-step `expect` or means
under a supplied law), stationary-law. No almost-sure claim anywhere.
No new kernel, expectation or admissibility definition (Stage 1040
language only). Capacity does not carry over between states (Stage
1152 `idle_capacity_cannot_be_banked`), so statewise optimality is
the whole story; there is no intertemporal trade-off to optimise.

**Supplied:** the joint law / kernel (Stage 1189; correlation is an
assumption about the world, listed as such), costs `c j s` and
capacities `cap j s` by operator and state, demand `M s` by state
(the Stage 1187 spending leg read in quantity units; Stage 1187 is
not imported, demand enters as the supplied quantity), the
marginal-cost threshold `lam s` by state, spending `Mspend s` for
the price result, the dated register quantities for the idle split.
**Derived:** statewise and expected cost optimality, the covariance
decomposition of expected revenue and cost, served quantity and
expected shortfall mass, statewise price clearing and its limit in
shortfall states, the flexibility gap, the expected idle split, the
degenerate-kernel regression to Stage 1154.

## Results

- `dispatchS`, `capTot`, `meanS`, `shortfallMass`: state-contingent
  merit-order dispatch serving `min (M s) (capTot cap s)` in every
  state, total capacity by state, mean under a supplied law,
  stationary expected shortfall `∑ s, μ s * max (M s - capTot s) 0`.
- `dispatch_optimal_statewise` (statewise, in expectation,
  stationary-law): merit order minimises dispatch cost in every
  state against any within-bounds dispatch serving the same quantity
  (Stage 1154 `merit_order_optimal` per state, section-implicit
  arguments supplied by name), hence minimises one-step expected
  cost under any stochastic kernel (Stage 1040 `expect_mono`) and
  mean cost under any non-negative law. Idle capacity cannot be
  banked across dates (Stage 1152) is carried as a conjunct.
- `expected_cost_decomposition` (stationary-law): mean dispatch
  cost is mean revenue at the marginal price minus mean
  infra-marginal rent (Stage 1154 `aggregate_identities` per state),
  and mean revenue is mean price times mean served quantity plus
  the Stage 1189 `cov` term (`cov_decomposition`). Non-negative
  price–quantity covariance raises mean revenue above the product
  of the means at equal marginals; adverse demand–capacity
  correlation acts through that signed term, never by assumption.
- `shortfall_states` (statewise, stationary-law): served quantity
  is `min (M s) (capTot cap s)`, unserved demand is
  `max (M s - capTot cap s) 0`, expected shortfall is
  `shortfallMass`, positive exactly when some positive-mass state
  has demand above total capacity. Unserved work is conserved into
  the backlog (Stage 1152 `backlog_accounting`) and class rationing
  conserves the same shortfall form (Stage 1159
  `shortfall_conservation`): rationing changes who is served, not
  how much is short.
- `price_state_contingent` (statewise): at spending `Mspend s` and
  price `lam s > 0` serving `Mspend s / lam s`, revenue exhausts
  spending and aggregate rent is spending minus dispatch cost,
  non-negative, in every state (Stage 1154
  `marginal_price_clearing`). In shortfall states no price clears
  demand above total capacity (Stage 1155
  `price_cannot_create_capacity`): price rations, it does not
  create capacity.
- `flexibility_value` (stationary-law): mean cost under
  state-contingent dispatch is at most mean cost under any fixed
  dispatch serving the same quantity in every state, strictly less
  when the fixed dispatch is strictly costlier in some
  positive-mass state. When two operators' cost order flips across
  states, neither is cheapest in both (Stage 1188
  `frontier_shifts`, costs read as Stage 1153 `unitCostOp`), which
  is the generic source of the strict gap. The gap is derived, not
  supplied.
- `idle_decomposition_stochastic` (stationary-law): mean total idle
  capacity is mean bottleneck idle plus mean demand idle, dated
  register quantities read at the date `t s` attached to each state
  (Stage 1151 `idle_decomposition_aggregate` per state, averaged).
  Which states each idle peaks in is a property of the supplied
  joint law and is not claimed.
- `degenerate_recovers` (regression): state-independent costs,
  capacities, demand, threshold and dispatch recover Stage 1154
  `MeritOrder` exactly, and mean cost under any law is the
  deterministic dispatch cost. The stochastic layer contains Stage
  1154, it does not merely resemble it.
- `expected_dispatch_not_feasible_dispatch` (NEGATIVE): two
  operators, two states, cost order flipped, demand and capacity
  `10` in both states. Statewise dispatch costs `10` in each state;
  the expected dispatch under the uniform law is `(5, 5)`, costing
  `50` in every realised state. Merit order is nonlinear in the
  state; planning on averages misallocates exactly when it matters.
- `ties_unpinned_statewise` (NEGATIVE, retained): tied operators
  with swap room give a distinct dispatch in that state with the
  same served quantity, cost and optimality (Stage 1154
  `ties_not_pinned`). Shocks do not pin what cost minimisation
  leaves free.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `dispatch_optimal_statewise` applied
  by name in the two-operator, two-state model of
  `expected_dispatch_not_feasible_dispatch` against the fixed
  dispatch `(5, 5)`; statewise optimality and strict mean optimality
  under the uniform law (`10 < 50`).
- `hyD_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same model, `dispatchS`
  retained, dropping the named hypothesis `hyD` (comparison dispatch
  serves the same quantity) at the zero dispatch; the statewise
  optimality leg fails. Third NEGATIVE in the module, after
  `expected_dispatch_not_feasible_dispatch` and
  `ties_unpinned_statewise`. Label remains **PARTIAL**, aligned with
  the formal header; manifest/axiom-log counts follow CI
  confirmation.

## Design corrections and honest restrictions

- The design's strict flexibility claim ("strict when cost order
  flips across positive-mass states") is proved in the form the
  mathematics supports directly: strictness from a strict cost gap
  in a positive-mass state, with the Stage 1188 `frontier_shifts`
  flip result carried as the conjunct showing a fixed priority is
  wrong somewhere when the order flips. Deriving the strict gap
  from the flip alone needs the fixed dispatch to be a strict
  priority rule with positive dispatch of the dearer operator,
  which is an extra hypothesis, not a theorem.
- The design's "two idles peak in opposite states under adverse
  correlation" is an interpretation of the supplied joint law, not
  a proved statement; the decomposition is proved, the peaking
  claim is not made.
- Shared-input constraints enter the price, decomposition and tie
  results through the Stage 1154 feasibility form with zero
  requirements. Binding shared inputs need the effective-cost
  ordering of Stage 1154 `shadow_price_sufficient`, state by state;
  not redone here.
- Existence of a merit-order dispatch in each state is assumed
  through `dispatchS`, not constructed from primitives; the law is
  supplied (Stage 1189), uniqueness and convergence not claimed.

## Limits

PARTIAL: dispatch characterised given the supplied joint law and
state-contingent costs, capacities and demand. Solvency of the
dispatched project under shocks is Stage 1192; equilibrium
formation is Stage 1193. No almost-sure statement; correlation
neither helps nor hurts in general — its sign is the covariance
term supplied by the joint law; expected dispatch is neither
feasible nor optimal in general. No number about a real economy.
