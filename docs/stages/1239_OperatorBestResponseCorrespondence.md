# Stage 1239: OperatorBestResponseCorrespondence: dispatch, supply and firm demand as correspondences

**Status: PARTIAL.** The three operator/firm correspondences
carry the Kakutani properties where they are true, with
identifications. Shared-input shadow prices remain Stage 1160's
named interface (LP strong duality is not in the programme);
closed graph in demand is not claimed (lower hemicontinuity of
the feasible set in `D` fails at the capacity boundary);
strategic asymmetric existence is deferred to Stage 1244 under
its stated restrictions. Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

## What is proved

Wave 10 turns optimality predicates into correspondences. Ties
are the content: exactly where the correspondence is genuinely
set-valued, no continuous selection exists, and correspondence
methods are necessary rather than decorative. `dispatchBR` is
cost-minimal feasible dispatch (Stage 1154) encoded through
`MaximumTheorem.argmax`: that lineage only, no other `argmax`
convention imported. `supplyBR` is profit-maximal output at a
common price against Stage 1153 unit costs, one date.
`firmDemandBR` is Stage 1169 derived demand as a singleton. The
headline price truncation is `Set.Icc pmin pmax` with `0 < pmin`,
and `firmDemandBR_on_priceBox` binds it to Stage 1238's
`Truncation` and `PriceBox` by proof (see below).

- `dispatchBR_properties`: at non-negative capacities with
  attainable demand, the feasible polytope is compact (closed by
  sequences: bounds, total and shared inputs preserved under
  pointwise limits: inside the capacity box), so `dispatchBR`
  is nonempty (`argmax_nonempty`), convex-valued (linear
  objective; quasi-concavity proved as level-set convexity,
  including convexity of the feasible polytope), and
  closed-graph in the cost vector at fixed feasible set
  (`argmax_closedGraph`; the feasible correspondence is constant
  in costs, so lower hemicontinuity is exact).
- `dispatchBR_identification`: membership is feasibility plus
  cost-minimality; merit-order dispatch is a best response
  (`merit_order_optimal`); a best response also optimal over the
  box-and-total relaxation is pairwise merit-order at some
  threshold (`pairwise_merit_of_optimal`,
  `merit_order_of_optimal`); with binding shared inputs the
  shadow-price identification holds only under
  `ShadowPriceExistence` (`optimal_iff_shadow_prices`): LP
  duality is not smuggled in; demand above total capacity makes
  the value empty (`infeasible_above_capacity`); identical costs
  recover Stage 1137 (every feasible dispatch is a best
  response); distinct costs plus pairwise merit pin the dispatch
  (`dispatch_unique_of_distinct_costs`).
- `supplyBR_characterisation`: bounded output is a supply best
  response iff operators below price run at capacity and
  operators above price shut down; at price equal to unit cost
  the coordinate is free. Proved by single-coordinate deviation
  (Stage 1153 `supply_regimes` is the same economics in
  feasible-plan/profit form).
- `supplyBR_properties`: nonempty at every price, convex-valued
  through the characterisation (product of points and
  intervals), closed-graph in price by sequences (profit linear
  in price and quantity), and at a tie the value contains the
  full segment of the tied coordinate: convex-valuedness is
  tight, not an artifact.
- `firmDemandBR_singleton_continuous`: on the truncated domain
  demand is the singleton `{Cstar … p}`; `Cstar` is continuous
  in price there (new proof: constant-over-price to a real
  power at positive base, `ContinuousOn.rpow_const`); membership
  at non-negative quantity is exactly profit maximality
  (`profit_max`, uniqueness leg included), at positive quantity
  exactly the marginal condition (`optimal_iff_marginal`);
  expenditure `p * Cstar = γ * Y` (`demand_derived`) is the
  budget leg Stage 1243 consumes.
- `firmDemandBR_on_priceBox` (composition with Stage 1238): at one
  shared truncation `tr` with non-negative stock caps and
  `0 < pmin ≤ pmax`, Stage 1238
  `feasible_nonempty_compact_convex`, applied at its concrete
  valid witness parameters (validity discharged, not supplied),
  gives the nonempty, compact, convex stock/share/price
  projection ending in `PriceBox tr`; at every price in that same
  `PriceBox tr` firm demand is the `Cstar` singleton with
  `p * Cstar = γ * Y`, and `Cstar` is continuous on `PriceBox tr`.
  Satisfiable, for example `tr = ⟨8, 4, 1 / 2, 2⟩`, `A = K = L = 1`,
  `γ = 1 / 4`. Whether the box binds at a solution is not claimed.
- `strategic_identification`: Nash equilibrium is the markup
  membership conditions (`markup_equation`); capacity best
  response is the corner-or-marginal-revenue dichotomy
  (`best_response_iff`); the zero profile pays exactly zero at
  the `investPayoff` singularity `∑ K = 0`; the symmetric
  strategic equilibrium exists (`symmetric_equilibrium`).
  Asymmetric existence is not claimed.
- `supply_not_function` (NEGATIVE): at a tie the supply value
  contains two distinct points and every selection is
  discontinuous at the tie: capacity from above, zero from
  below, by one-sided limits: so no continuous-selection
  (Berge) route exists for the operator side. Dispatch ties
  contain two distinct best responses (`ties_not_pinned`), and
  identical unit costs make every split of a fixed total
  equally profitable (`equal_cost_split_free`).
- `demand_no_zero_price_extension` (NEGATIVE): firm demand
  tends to infinity as price tends to zero from above
  (`demand_unbounded_low_price`), is unbounded on every
  neighbourhood of zero, and has no finite limit there. The
  price floor is load-bearing; existence at price zero in this
  form is false.

## Design corrections and adaptations

1. The design's `dispatchBR` objective sketch ignored the
   parameter; the objective is `-dispatchCost pr.1 pr.2` with
   the cost vector as parameter, so `argmax_closedGraph` gives
   closed graph in costs with the feasible correspondence
   constant: lower hemicontinuity exact.
2. Closed graph jointly in `(c, D)` is not claimed: lower
   hemicontinuity of the feasible set in demand fails at the
   capacity boundary (demand above total capacity is
   infeasible), so Stage 1244 must carry the attainability
   restriction explicitly. Closed graph in costs at fixed
   feasible set is proved.
3. `supplyBR_characterisation` is proved directly by
   single-coordinate deviation rather than through Stage 1153
   `supply_regimes`, whose statement is about feasible plans and
   frontier profit, not the bounded-output profit sum defining
   `supplyBR`. Same economics, exact form.
4. Stage 1238's `PriceBox` is now imported and the binding is
   proved in `firmDemandBR_on_priceBox`: the headline truncation
   `Set.Icc tr.pmin tr.pmax` is the price coordinate of the Stage
   1238 feasible projection at the same `tr`, with the singleton,
   expenditure and continuity conclusions stated on `PriceBox tr`
   itself. Non-binding at a solution remains unclaimed.
5. Firm-demand membership-as-maximality carries `0 ≤ C`:
   `profit_max` uniqueness is over non-negative quantities, and
   negative-quantity profit (real power of a negative base) is
   not the economics. The marginal leg carries `0 < C` as in
   Stage 1169.
6. No per-operator strategic BR definitions are introduced;
   `strategic_identification` states the integrated membership
   characterisations (`markup_equation`, `best_response_iff`)
   in correspondence-consumable form, keeping 12 declarations
   with the Stage 1238 composition theorem.

## Citations verified

By grep/read in `formal/`: Stage 1154 `FeasibleDispatch`,
`dispatchCost`, `MeritOrder`, `PairwiseMerit`,
`merit_order_optimal`, `pairwise_merit_of_optimal`,
`merit_order_of_optimal`, `dispatch_unique_of_distinct_costs`,
`ties_not_pinned`, `infeasible_above_capacity`,
`identical_costs_recover_1137` (section variables `c cap a X D`
supplied by name where included); Stage 1153 `unitCostOp`,
`equal_cost_split_free` (`q`, `a` by name); Stage 1169 `Cstar`,
`base`, `base_pos`, `cstar_pos`, `profit`, `profit_max`,
`optimal_iff_marginal`, `demand_derived`,
`demand_unbounded_low_price`; Stage 257 `MaximumTheorem.argmax`,
`argmax_nonempty`, `argmax_convex`, `argmax_closedGraph` (this
lineage only: `HorizonOptimal` and `SetValuedGND`-duplicating
modules are not imported, directly or through the chosen
imports' heads); Stage 1160 `ShadowPriceExistence`,
`ShadowPrices`, `optimal_iff_shadow_prices`; Stage 1158
`NashEq`, `markup_equation`, `symmetric_equilibrium`; Stage
1161 `investPayoff`, `best_response_iff`. `ComputeAugmentedProduction`
is imported directly for the `Y` appearing in expenditure and
marginal statements. Stage 1238 `ComputeFeasibleStateInvariant`
(`Truncation`, `PriceBox`, `shareSet`,
`feasible_nonempty_compact_convex`) is imported and applied in
`firmDemandBR_on_priceBox` at the concrete valid witness
parameters `DynamicComputeEquilibriumState.witnessParamsFin1`
with `witnessParamsFin1_valid`.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
defeq unfolding of `dispatchBR`/`supplyBR` membership into
`argmax`/set-builder form for anonymous constructors and `.1`/`.2`
projections; `QuasiconcaveOn` level-set intro pattern;
`isCompact_univ_pi` subset goal shape; `ContinuousOn.rpow_const`
and `continuousOn_const.div continuousOn_id` forms; one-sided
limit uniqueness (`tendsto_nhds_unique` at `𝓝[>]`/`𝓝[<]`, NeBot
instances on ℝ); `let`-form conclusion of `ties_not_pinned`
under `obtain`; instance-binder handling in the symmetric
equilibrium leg; possible unused-import lint if any of the 9
imports resolves only transitively (all used by name). Proofs
are otherwise direct citations, sequential closedness, and
elementary sum arithmetic; no statement gaps known.

## Backfill witness/NEGATIVE (not compiled)

Added `witness_supplyBR_properties_backfill`, applying
`supplyBR_properties` by name at one operator with unit input
price, unit requirement and unit capacity, and
`negative_supplyBR_without_hcap_backfill`, the same one-operator
model with capacity `-1`, dropping the single named hypothesis
`hcap` so supply is empty at price `0`. Additions only, no
weakening and no label upgrade: status remains PARTIAL. Corrected
declaration count: 14 (12 before this backfill). Not compiled
locally; CI is the verdict.
