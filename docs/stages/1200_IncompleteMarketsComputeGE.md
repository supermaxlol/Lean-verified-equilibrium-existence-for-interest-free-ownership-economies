# Stage 1200: IncompleteMarketsComputeGE

Wave 6 (risk allocation, incomplete markets, viability). Stage 1193
cleared goods, labour and compute on every history; Stage 1197 showed the
traded claim span is proper and state prices are not unique. This stage
joins them: households optimise over the restricted claim set, claim
markets clear, spot markets clear as in Stage 1193, and the allocation is
constrained-inefficient against the Stage 1194 Borch benchmark with the
welfare gap signed.

**Status: PARTIAL** (per design). 1 structure + 13 theorems, each theorem
with `#print axioms`; no sorry/admit. Restricted existence by the
Negishi/payoff-clearing route on finite states; production-side claim
supply endogeneity is Wave 7 (Stages 1207–1208).

## Imports

`IncompleteNegishi` (`pay`, `cost`, `qp`, `EU`, `Mset`, `cost_qp`,
`exists_equilibrium_incomplete`), `IncompleteMarketsExistence`
(`isClosed_Mset`), `IncompleteExistence` (`dem`, `dem_spec`, `Feas`, `g`),
`DynamicIncomplete` (`span_mono`, `value_mono`, `closing_loses`), Stage
1197 `StateContingentComputeClaims` (`Span`, `priceOf`, `wageClaim`,
`span_characterisation`, `unspanned_wage_risk`,
`state_prices_not_unique_incomplete`), Stage 1193
`StochasticWorkerOwnerGEPartialDepreciation` (`StochGE`,
`clearing_every_history`, `outPath`), Stage 1194
`ComputeIncomeRiskSharing` (`nonlinear_dominates_linear_income`,
`aggregate_risk_unshareable`), Stage 1183
`NoBorrowingComputeEquilibrium` (`constrained_worker_hand_to_mouth`).
All section-implicit citations supply named arguments.

**Dependency note:** Stage 1197 is integrated-only at integrateding time
(`integrateds/1197/StateContingentComputeClaims.lean`, not in `formal/`).
This module imports it per the design's exact import list, so 1197 must
land in `formal/` before or with 1200.

## Definitions

- `IncompleteGE S ι J`: Stage 1193 economy `ge`, traded claim payoffs
  `d`, claim prices `q`, holdings `hold`. Clearing
  `∑ i, hold i = ∑ i, e i`; zero net supply when `∑ i, e i = 0`.

## Theorems

1. `equilibrium_exists_restricted`: positive state prices, clearing
   holdings optimal among affordable portfolios at `q = qp ψ d`, plus
   Stage 1193 spot clearing (rent + wage + compute = output) on every
   history. Incompleteness is in risk markets, not spot markets.
2. `zero_net_supply_clearing`: zero net supply clears claim by claim.
3. `state_prices_exist_not_unique`: `q j = ∑ s, ψ s * d j s`, cost is
   state-price value of payoff; extension non-unique (1197 exhibit).
4. `span_closed`: marketed payoff set closed; properness binds, not
   topology.
5. `constrained_inefficiency`: nonlinear default-free contract strictly
   Pareto-dominates linear equity sharing both sides; gap signed.
6. `span_expansion_value`: larger span weakly raises best value;
   closing a market can strictly lose a payoff.
7. `one_asset_regression`: single equity + safe claim recovers
   `dem_spec` (feasible, Euler zero); complete span implements the
   wage-floor claim.
8. `euler_inequality_form`: Stage 1183 KKT form: constrained worker
   hand-to-mouth in unspanned directions, inequality not equality.
9. `aggregate_risk_leg`: balanced transfers cannot remove aggregate
   risk (1194), even at the Borch benchmark.
10. `incomplete_not_complete_welfare` (NEGATIVE): equilibrium exists and
    clears, yet wage-floor claim outside the linear span with signed
    residual exactly the shortfall. Clearing ≠ completeness (extends
    Stage 1155 `clearing_not_reproduction` to risk markets).
11. `price_indeterminacy_real` (NEGATIVE): zero-priced perturbations
    leave traded prices unchanged; untraded claim outside the safe span.

## Corrections / honest scoping vs design

- Design theorem 1 says existence "by `equilibrium_of_payoff_clearing`";
  the integrated route with prices derived rather than supplied is
  `exists_equilibrium_incomplete` (Negishi weights + payoff clearing),
  which is what is cited. `equilibrium_of_payoff_clearing` remains the
  clearing step inside it.
- Design theorem 5's one-state regression to Stage 1186 aggregates is
  not restated (no integrated citation joins it without new work); the
  complete-span leg proves implementability of the wage-floor claim, and
  the Borch first-order condition under complete span is Stage 1197's
  `complete_span_recovers_borch`, not re-proved here.
- Design theorem 3's "whenever the Borch transfer is outside the span"
  is stated as domination of the linear-share allocation itself; the
  dominating contract's span membership is not asserted either way.
- `span_expansion_value` strictness when the new claim spans residual
  wage risk is carried by `incomplete_not_complete_welfare`'s signed
  residual plus `closing_loses`, not by a separate strict-value theorem.

## Not claimed

Uniqueness of equilibrium or state prices (opposite proved); efficiency
of the restricted allocation; costless span expansion; general fixed
point; any number about a real economy. Manifest/lakefile/axiom-log
entries follow CI confirmation.

## Backfill audit

Witness: `zero_net_supply_clearing_witness` applies
`zero_net_supply_clearing` by name at `ι = Fin 2`, `J = Unit`, holdings
and endowments `1`/`-1` in the single claim, so the claim clears at
`0`. NEGATIVE: `zero_net_supply_clearing_NEGATIVE` drops the single
named hypothesis `hzero` (zero net supply) in the same model; clearing
alone with constant holdings/endowments `1` leaves total holdings `2`,
not `0`. Both carry qualified `#print axioms`. Label: PARTIAL,
retained, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
