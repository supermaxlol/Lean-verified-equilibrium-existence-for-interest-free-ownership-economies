# Stage 1185: Compute transition stability


Status: **PARTIAL**. Goods convergence uses full depreciation and fixed labour. Goods output has no productive compute. Coupled partial depreciation convergence is OPEN.
**Module:** `formal/ComputeTransitionStability.lean`
**Label:** PARTIAL
**Declarations:** 10 theorems, each with `#print axioms`. Label PARTIAL
matches the formal header. Backfill additions (`witness_goods_log_gap`,
`goods_log_gap_NEGATIVE_dropping_hK0`) were not compiled in this round
and no CI verdict for them is in evidence; qualified `#print axioms`
lines are present, but their audit output is not in evidence.

## What is proved

- `transition_unique`: any goods path obeying Stage 1131's saving law and
  any compute path obeying Stage 1147's stock-flow recursion, from the same
  initial stocks, are `Kp` and `Kc` at every date.
- `transition_well_defined`: the aggregate path exists with dated accounts —
  both recursions, Stage 1147 `stock_flow`, shares on the simplex every date
  (Stage 1181 `share_dynamics`), labour aggregate the mass-weighted sum of
  chosen hours in `[0, ∑ μ]` (Stage 1179 `hours_path`).
- `dynamic_consistency`: every date, Stage 1177 `euler_partial` holds, an
  interior portfolio split is optimal exactly at return equalisation
  (Stage 1182 `portfolio_optimal`), and the Stage 1173 funding identity
  holds with no external term.
- `goods_log_gap`: exact log-linear contraction at rate `α`,
  `log (Kp t) - log Ks = α ^ t * (log K0 - log Ks)` (Stage 1131 `log_step`).
  The compute behavioural gap multiplier is `1 - δc - γ` (Stage 1162
  `gap_multiplier`); joint rate is the slower leg.
- `convergence`: goods capital → `Ks`, compute capital → investment over
  outflow (Stage 1175 `legs_converge`); ownership concentrates on a unique
  most patient type (Stage 1181 `patient_concentration`), a boundary limit.
- `stability_region`: goods leg converges for all `α ∈ (0, 1)`; behavioural
  compute capacity/price/additions converge iff `|1 - δc - γ| < 1`
  (Stage 1162 `stability_boundary`, cited).
- `stationary_path_included`: starting at `Ks` / at an exactly replaced
  compute stock, the path is constant (Stage 1131 `Kp_const`, Stage 1147
  `replacement_iff`).
- `clearing_not_stability` (NEGATIVE): at gain `γ = 2 - δc` every date's
  stock-flow accounts clear, yet the path is an exact two-cycle and does not
  converge from any other initial stock (Stage 1162 `persistent_cycle`).
  Dated clearing plus dated funding does not imply convergence.
- `witness_goods_log_gap`: `goods_log_gap` applied by name at
  `A = 2`, `α = β = 1 / 2`, `K0 = 1`, `t = 1`.
- `goods_log_gap_NEGATIVE_dropping_hK0` (NEGATIVE): same parameters
  except `K0 = 0`, dropping only the named hypothesis `hK0 : 0 < K0`;
  `Kp` at `t = 1` is `0` while `Ks = 1 / 4`, so the log-gap identity
  fails.

## Supplied vs derived

Supplied: initial stocks and shares, parameters, outflow-rate paths, dated
wage/income paths, dated funding splits. Derived: the unique path, dated
optimality margins, limits, rates, stability region.

## Deferred citations (flagged in module)

Stages 1183 (`NoBorrowingComputeEquilibrium`) and 1184
(`StationaryPartialDepreciationComputeGE`) had integrated but not imported here; binding is OPEN in `formal/` when
this stage was written. Consequences, stated rather than papered over:

- Convergence is to the integrated legs' own limits (`Ks`, investment over
  outflow, concentration boundary), not bound to Stage 1184's joint
  stationary tuple.
- `dynamic_consistency` contains the Euler, portfolio and funding margins;
  the Stage 1183 no-borrowing KKT wedge is the missing conjunct.
- Labour and price limits are not claimed (boundedness only); coupled
  partial-depreciation convergence beyond the inherited legs is not claimed.

## Imports

`StationaryProductiveComputePath` (1175, bringing 1131/1147),
`ComputeCapacityCycles` (1162), `TransitionDividendLabour` (1179),
`UnequalPatienceComputeGE` (1181), `HouseholdPortfolioComputeEquilibrium`
(1182, bringing 1177/1173). All section-implicit citations supply named
arguments explicitly.

## Not claimed

Any number about a real economy; stochastic stability (Stage 1187 onward).
