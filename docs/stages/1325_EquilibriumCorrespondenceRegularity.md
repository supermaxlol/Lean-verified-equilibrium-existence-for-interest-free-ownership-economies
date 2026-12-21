# Stage 1325: Equilibrium correspondence regularity

**Status: PARTIAL.** Milestone 2 of the closure programme
(1322--1326). Stages 1239--1241 proved regularity leg by leg and
Stage 1277 packaged the fixed-point toolkit; this stage assembles
the legs into the one correspondence of the canonical economy,
states exactly on which signal domain the assembled object is
regular, and marks where regularity stops. Draft, not yet
compiled; CI compiles the integrated library.

## The correspondence

`EquilibriumCorrespondenceRegularity.economicBR par s` is the
product, in order, of Stage 1239 `dispatchBR` in the cost vector,
Stage 1239 `supplyBR` in price, Stage 1239 `firmDemandBR` in
price, Stage 1240 `householdDemandBR` in price and expenditure,
Stage 1240 `portfolioBR` in the two returns, and Stage 1240
`savingBR` in the gross return. Signal
`(costs, price, expenditure, goods return, compute return, gross
return)`; requirements, capacities, dispatch demand, operator
inputs and all firm/household/portfolio/saving parameters are
fixed in `CanonicalParameters` (each field own line, own type),
because the base closed graphs hold only in the signal variables:
dispatch at fixed feasible set (jointly in dispatch demand is
not in Stage 1239, not claimed here), supply at fixed unit costs
and capacities, portfolio at fixed funds, household at fixed
taste, saving at fixed curvature and patience.

Regularity domain `SignalDomain trunc`: price, expenditure and
gross return in supplied compact intervals with positive floors
(`Truncation`); costs and portfolio returns unrestricted. The
domain is not compact, and that is stated, not hidden.

Supplied clauses are the fields of `SuppliedRegularity`, named:
non-negative capacities, `dispatch_attainable_supplied` (a
feasible dispatch exists), firm/household parameter restrictions,
non-negative portfolio funds, positive saving parameters, and the
truncation floors/ceilings. None is derived here.

## Results

- `economicBR_values_regular`: on the domain every value is
  nonempty, convex and compact. Compactness of dispatch and
  supply values is derived here (closed value inside the compact
  feasible polytope, resp. the capacity box); the base stages
  stated closed graph and convexity, not compact values.
  Singleton legs (firm, household, saving) enter by their
  singleton forms on the domain.
- `economicBR_domain_closedGraph`: closed graph on the domain
  subtype, by `closedGraph_prod_assembly` (Stage 1277's
  `closedGraph_prod` statement, proved locally; see lineage
  note below) over the six legs.
  Dispatch/supply/portfolio by pullback
  (`closedGraph_pullback`; portfolio sequential closed graph first
  put in graph form, `portfolio_closedGraph`); firm/household/
  saving as singleton correspondences of selections continuous on
  the truncation (`singleton_closedGraph_of_continuous`). No
  closed graph off the domain is claimed.
- `kakutani_ready_of_supplied_identification`: regularity alone
  is not a fixed point -- signals are not choices and the domain
  is not compact. Given a supplied compact convex container, a
  supplied continuous identification of choices with signals
  landing in the domain, and supplied value containment,
  `kakutani_fixed_point` (the theorem Stage 1277 wraps as
  `kakutani_interface`, cited directly) gives a choice that is a best
  response to its own identified signal. Deriving identification
  and containment is Stage 1326's work. The GND form is not used:
  signal/choice is not a price/excess-demand shape, and forcing
  it before identification would repeat the shape mismatch Stage
  1277 records. One lineage only, and it is not Stage 1277's:
  the correspondence imports reach `ArrowDebreuGeneral`, which
  carries its own copy of the `SetValuedGND` namespace, so
  importing Stage 1277 `FixedPointToolkit` (which imports the
  canonical `SetValuedGND` module) failed with a duplicate
  `SetValuedGND.priceAdjust` in draft-a. The draft now cites
  `FixedPointTheorems.kakutani` directly, the Stage 1287
  pattern, and proves the product assembly locally.
  `MaximumTheorem` enters through Stage 1239's dispatch
  encoding.
- `governance_leg_regular`: the Stage 1241 governance factor is
  finite-valued, nonempty exactly under a decisive menu item,
  closed in the discrete topology -- and that is all.

Excluded by name: governance as a factor of `economicBR` (see
NEGATIVE); CRRA demand `crraDemandBR` (Stage 1240 proved
membership of the explicit demand, no uniqueness/convexity/closed
graph -- open leg, not a silent assumption); strategic Nash and
capacity-investment best responses (membership characterisations,
no closed graph in a signal).

## Witness

`witnessPar`/`witnessTruncation`/`witnessSignal`/
`witness_supplied`/`witness_regular`: one operator, one input,
unit capacities/demand/funds, price, expenditure and returns `1`
inside `Set.Icc (1/2) 2`, every supplied clause discharged,
values nonempty/convex/compact, domain closed graph, an explicit
choice with household bundle `(1/2, 1/2)` and interior portfolio
split `1/2` (genuinely unpinned at equal returns), and the
conditional Kakutani statement instantiated at the constant
identification with container the witness value itself --
labelled as such; it is not an equilibrium and identifies no
signal endogenously.

## NEGATIVE

- `governedBR_empty_menu`: adjoining governance (`governedBR`)
  with an empty menu empties the governed product however regular
  the economic factor. Governed nonemptiness is agenda power,
  supplied.
- `governance_no_fake_convexity_governed`: Stage 1241's exhibit
  transported to the assembled object -- both endpoint
  constitutions reachable alongside any economic choice, the
  midpoint constitution alongside none, decisive families as
  stated. Convexifying the rule space proves existence for a
  different institution.
- `governance_weights_flip`: decisive amendment flips under
  arbitrarily small weight movements; no continuity in weights
  for the governance factor or the governed product.
- `economicBR_empty_of_household_full_taste`: taste `1` at
  positive price empties the product; `household_theta_lt_one`
  is load-bearing.
- `economicBR_empty_of_dispatch_above_capacity`: demand above
  total capacity empties the product;
  `dispatch_attainable_supplied` is load-bearing and not implied
  by non-negative capacities.
- `regularity_boundaries`: no continuous supply selection at a
  tie with positive capacity (correspondence route cannot be
  replaced by a continuous function); firm demand and household
  compute demand in best-response bundles unbounded at
  arbitrarily small positive prices. The price floor is
  load-bearing on both demand legs.

## Built on / supplied / not claimed

Built on Stage 1239 (`dispatchBR`, `supplyBR`, `firmDemandBR`,
`dispatchBR_properties`, `dispatchBR_identification`,
`supplyBR_properties`, `firmDemandBR_singleton_continuous`,
`supply_not_function`, `demand_no_zero_price_extension`), Stage
1240 (`householdDemandBR`, `portfolioBR`, `savingBR`,
`householdDemandBR_singleton_continuous`, `portfolioBR_interval`,
`savingBR_continuous`, `demandBR_empty_full_taste`,
`household_demand_no_zero_price_extension`,
`demandBR_corner_artefact`), Stage 1241 (`RuleSpace`,
`governanceBR`, `midpointConstitution`,
`governanceBR_finite_closed`, `restricted_rule_regressions`,
`no_fake_convexity`, `governance_not_continuous`),
`FixedPointTheorems.kakutani` (`kakutani_fixed_point`) --
signatures grep-verified against source.
Selection names in base statements (`Cstar`, `goodsDemand`,
`computeDemand`, `savingShare`, `FeasibleDispatch`) used
qualified as the base stages state them. Imports:
`OperatorBestResponseCorrespondence`,
`HouseholdBestResponseCorrespondence`,
`ContractGovernanceCorrespondence`,
`FixedPointTheorems.kakutani`.

Supplied: all `SuppliedRegularity` fields; in the Kakutani
statement the container, identification and containment, named
`_supplied`. Derived: assembly, value regularity including
compact values, domain closed graph, conditional fixed point,
transported boundaries.

Not claimed / open: any equilibrium or existence theorem for the
canonical economy (1326, from the characterised domain of
1322--1324, not a supplied good set); regularity including
governance, CRRA demand or strategic best responses; closed
graph jointly in dispatch demand, capacities, requirements,
funds, taste or saving parameters; continuity of any dispatch/
supply/portfolio selection; compactness of the signal domain;
uniqueness; anything at price zero, taste one or unattainable
demand; any number about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL (formal header and this note agree).
Declarations: 30, each with qualified `#print axioms`.
Not compiled in this round; CI compiles the integrated library.

Witness. `economicBR_values_regular_witness` applies the regularity headline at the concrete signal.

NEGATIVE. `negative_full_taste_no_choice` changes only the taste share to `1`. The values become empty.

OPEN remainder. Supplied regularity and signal identification remain supplied. No equilibrium is claimed.
