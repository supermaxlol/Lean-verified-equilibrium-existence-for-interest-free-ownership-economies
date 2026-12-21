# Stage 1242: ComputeMarketClearingMap: excess-demand correspondence; zero identified with integrated clearing

**Status: PARTIAL.** Fixed constitution/access rule and supplied
clearing context; the attainable-dispatch interface (shared-input
feasibility and merit order for supply best responses) and shadow
prices (Stage 1160, inherited from Stage 1239) are named
hypotheses, not proved; closed graph in the state is not claimed
(Stage 1238 gives budget/book/constitution no topology); existence
is Stage 1244, Walras Stage 1243. Integrated in v2.31, compiled in the library; CI is
the integrated library build. Manifest, lakefile and axiom-log entries
follow CI confirmation.

## What is proved

The clearing predicates existed (Stages 1174, 1155, 1173) and the
best-response correspondences existed (Stages 1239, 1240), but no
excess-demand map existed in the compute line. This stage builds
it: four components fixed against Stage 1174 `JointClearing`'s
fields: goods excess (Stage 1171 resource exhaustion rearranged),
household-versus-firm compute excess, firm-versus-supply compute
excess, funding excess (Stage 1173 identity rearranged, compute
allocation `funds - alloc` as compute investment cash). Labour and
capital prices enter via Stage 1167 `wageC`/`rentC` at
identification, not as free variables. No `SetValuedGND`-duplicating
module is imported; the GND engine enters at Stage 1244, one
lineage, chosen there.

- `ClearingContext` (operator cap/cost/requirements/input
  prices/inputs, labour, expenditure, goods investment, returns,
  funds, saving, retained: each field own line/type, all
  supplied and named), `excessDemand`, `ClearingSelection`
  (boxed price and zero in the map; truncation is part of the
  predicate so boundary zeros are visible).
- `excessDemand_nonempty_convex_closed`: on `PriceBox` with
  positive floor, interior taste, positive expenditure,
  non-negative capacities/funds: nonempty, convex-valued,
  sequential closed graph in price at fixed state/context.
  Household/firm components are Stage 1240/1239 singletons;
  convexity inherited from supply/portfolio values under the
  affine component map; closed graph by subsequence extraction
  from compact operator/portfolio boxes plus Stage 1239 supply
  closed graph and Stage 1240 portfolio closed graph. Every
  hypothesis traces to a Stage 1239/1240 boundary failure (empty
  best response at full taste, blow-up at price zero).
- `clearing_identification`: `ClearingSelection` iff a
  best-response tuple satisfies Stage 1174 `JointClearing` at
  state stocks (all six fields), Stage 1155 `ClearsAt`, and
  Stage 1173 `Funding`: field by field both directions. Forward
  uses the named attainable-dispatch interface; reverse recovers
  the supply best response from `ClearsAt` under
  `cost j = unitCostOp … j` (slack clause forces price = marginal
  cost, so cheaper-than-price operators are at capacity).
- `clearing_spending_share`: at a clearing selection,
  `θ * expenditure = γ * Y` at firm-optimal quantity: Stage 1174
  `existence_conditional`'s hypothesis `hMh` (at
  `Mh = θ * expenditure`) is the compute component of zero in the
  map, derived rather than assumed.
- `funding_component`: funding component zero iff Stage 1173
  `Funding`, in Stage 1209 residual-claimant `FundingClearing`
  form; Stage 1216 aggregate identity (subscribed = sought,
  secondary cash zero, no top-up); Stage 1213 secondary trades
  contribute zero at any volume: the map cannot be cleared by
  churn.
- `clearing_map_regressions`: log/singleton regime (interior
  taste, unequal returns, no operator cost inside the box): map
  is the explicit continuous function stated, function-valued GND
  route as special case with hypotheses checked; Stage 1184
  stationary aggregates (`uc * Cstar = γ * Ystar`, firm-optimality
  of stationary compute); Stage 1176 one-date equilibrium
  assembles into a clearing selection under named matching
  hypotheses (state/context fields identified with the
  equilibrium tuple, household/supply/portfolio witnesses named).
- `clearing_map_not_function` (NEGATIVE): equal portfolio returns
  give two funding-component values; an operator cost tie gives
  two compute-component values (explicit base/update supply pair,
  sums differing by the tied capacity). Function-valued excess
  demand is a selection, discontinuous there.
- `boundary_price_not_clearing` (NEGATIVE): boundary zero at
  price ≠ unit cost satisfies no Stage 1174 joint-clearing tuple
  (slack price pinned); below every operator cost supply is zero,
  compute excess strictly positive, no clearing selection; above
  every operator cost clearing forces firm demand = total
  capacity. Boundary zeros are free-disposal/capacity regimes;
  Stage 1244 must name its regime.

## Corrections to design, flagged

1. Four components, not the sketch's three: household-versus-firm
   and firm-versus-supply compute excess are separate components,
   since `JointClearing` identifies household spending, firm
   quantity and (via `ClearsAt`) dispatched supply as three
   objects; a single compute component would hide one equality.
2. `ClearingContext` added: expenditure, labour, returns, funds,
   saving/retained, operator data and goods investment are not
   fields of the Stage 1237 state/parameters, so they are supplied
   in one named structure rather than as loose hypotheses.
   `excessDemand` accordingly takes `(par, ctx, s, p)`;
   `ClearingSelection` takes `(par, tr, ctx, s, p)`.
3. Closed graph is sequential in price at fixed state/context,
   not in `(s, p)`: Stage 1238 explicitly gives budget/book/
   constitution no topology, so a state-space closed graph is not
   statable without inventing one. State variation enters through
   the supplied context, named.
4. Identification's dispatch leg carries the attainable-dispatch
   interface as a hypothesis (input feasibility + merit order for
   supply best responses). Supply profit-maximality implies
   neither; claiming the iff without it would be false.
5. Funding component's compute-investment cash is the portfolio
   compute allocation `funds - alloc`, not the service bill
   `p * C`: conflating the two would misstate Stage 1173.
6. Singleton-collapse continuity needs the regime hypothesis (no
   operator cost inside the box), not merely distinct costs: at a
   cost tie inside the box supply is genuinely set-valued
   (NEGATIVE), so no continuous function exists there.
7. Stage 1209 `funding_split_of_supplied_funds` is not restated; the
   residual-claimant form is constructed directly as a
   `FundingClearing` from the vanishing component. Stage 1241
   (integrated) is not cited; fixed rule is stated as supplied.

## Citations verified by grep in `formal/`

Stage 1239 `supplyBR`/`firmDemandBR`/`supplyBR_properties`/
`supplyBR_characterisation`/`firmDemandBR_singleton_continuous`;
Stage 1240 `householdDemandBR`/`portfolioBR`/
`householdDemandBR_singleton_continuous`/`portfolioBR_interval`/
`portfolio_split_unpinned_at_equal_returns`; Stage 1238
`Truncation`/`PriceBox`; Stage 1237 `ComputeEquilibriumParams`/
`DynamicState`; Stage 1174 `JointClearing` fields; Stage 1155
`ClearsAt`; Stage 1173 `Funding`; Stage 1209 `FundingClearing`;
Stage 1216 `MultiProjectGE`/`Clears` (qualified)/
`aggregate_funding_identity`; Stage 1213
`secondary_creates_no_funding`; Stage 1184
`stationary_aggregates`; Stage 1176 `ProductiveComputeEq`;
Stage 1167 `Y`/`wageC`/`rentC`; Stage 1171 `ResourceFeasible`/
`resourceCostOf`; Stage 1169 `Cstar`/`cstar_pos`/
`demand_derived`; Stage 1154 `FeasibleDispatch`/`MeritOrder`;
Stage 1153 `unitCostOp`. Named arguments supplied on
section-implicit citations (`θ`/`pmin`/`pmax` household legs,
`Rg`/`Rc`/`F` portfolio legs, `R`/`F` split leg, `θ`/`p`/`e`
demand leg).

## Risks

Not compiled (no oleans for the import chain locally; a Mathlib
stub compile of the topology lemma shapes timed out inconclusive
under local contention: CI compiles the integrated library). Main
fix-forward spots: anonymous-constructor flattening in the
nonempty/identification/regression witnesses; `Prod.ext` +
`dsimp only` component reduction and `linear_combination` closings
in convexity; subsequence extraction shapes
(`IsCompact.tendsto_subseq`, `IsClosed.mem_of_tendsto` argument
order, `Tendsto.prodMk_nhds`, `Tendsto.rpow_const`,
`tendsto_finsetSum`) in closed graph; `choose` splitting;
transitive name resolution (`ComputeAugmentedProduction`,
`GoodsComputeResourceConstraint`, `JointComputeFactorChoice`,
`HouseholdComputeDemand`, `FirmOptimalComputeDemand`,
`CostBasedComputeDispatch`, `HeterogeneousComputeOperators`: all
reachable via direct imports, standard in this repo);
unused-import lint if any of the 10 imports resolves only
transitively (all used by qualified name). Proofs otherwise direct
citations, elementary algebra and the stated subsequence argument;
no statement gaps known.

## Backfill witness/NEGATIVE (not compiled)

Check-first found NEGATIVEs but no concrete witness applying a
headline by name, so one pair was added, additions only:
`excessDemand_nonempty_convex_witness` applies
`excessDemand_nonempty_convex_closed` at the Stage 1237 witness
parameters/state, price box `Set.Icc (1 / 2) 2`, unit
labour/expenditure/capacities/funds and zero goods investment,
saving and retained cash (nonempty and convex at price `1`);
`excessDemand_full_taste_NEGATIVE` is the same model dropping
the named hypothesis `hθ1 : par.θ < 1` (`θ = 1`: excess demand
empty at price `1`). Corrected count: 12 declarations
(1 structure, 2 definitions, 9 theorems), 11 `#print axioms`
lines (the structure carries none). Status unchanged; no label
upgrade. These additions were not compiled in this round; the
CI verdict is still owed.
