# Stage 1375: Demography and migration

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 12:
births, mortality, household formation, migration and
population transitions. The landed base carries population
only as fixed mass (`HouseholdState.Household.Valid.
mass_pos`; labour supply bounded by total mass,
`LabourAggregate.Lsup_bounds`/`Lsup_lt_total`; cohort tails
`CohortBox.T_pos`/`T_anti`; produced-stock reproduction
threshold `SelfReproduction.no_reproduction_one_good`/
`one_good_stock`). Grep of `formal/` for
demograph/fertility/mortality/migration/birthRate finds no
landed demography module (only incidental mentions inside
unrelated stages). This stage makes population a state
variable: three age stocks, Leslie transition, replacement
threshold, stationary age structure, dependency, household
formation, migration, demographic transition, dilution.
stage integrated in v2.32 only; integrated in v2.32, not compiled locally
(no local Lean toolchain/oleans), no compile claim.
Neighbouring Milestone 12 stages prose-cited only, not
imported.

## Model

`DemographicEconomy`: `fertilityRate` births per adult,
survival fractions `childSurvival`, `adultSurvival`,
`oldSurvival`, `householdFormationRate` per adult,
`householdDissolutionRate`, `netMigrationRate` per adult
(negative = net emigration), `migrationCost`,
`childRearingCost`, `fixedHouseholdCost`. Stocks children
C, adults A, old O; one period is one age step:
C′ = f·A, A′ = s_c·C (+ net migrants open),
O′ = s_a·A + s_o·O. Three stocks and constant rates chosen
for exact algebra; no empirical claim.

## Results

- `births_and_mortality_basics`: births positive, rising
  with fertility and adults; survivors ≤ source stocks at
  survival ≤ 1; deaths ≥ 0.
- `population_accounting`: next = current + births −
  deaths (closed), + net migrants (open), exactly; growth
  iff inflows exceed deaths; stationarity iff balance.
- `replacement_threshold`: R = f·s_c is adult children per
  adult; two-step adults = R·A; R<1 shrink, R=1 replace,
  R>1 grow; below replacement iff f < 1/s_c; R rises with
  f and s_c.
- `generation_dynamics`: adults after n generations
  Rⁿ·A; per-generation factor exactly R; sign by R vs 1;
  constant at R=1.
- `stationary_age_structure`: at R=1, C=f·A and
  O=(s_a/(1−s_o))·A fixed exactly by the transition; total
  (f+1+s_a/(1−s_o))·A; adult share its reciprocal;
  dependency = f + s_a/(1−s_o).
- `dependency_and_support`: dependency (C+O)/A and support
  A/(C+O) exact reciprocals, product 1; dependency rises
  in C, O, falls in A; burden per adult = child cost × f,
  total = burden × A = cost × births.
- `mortality_improvement`: s_c↑ ⇒ R↑, survivors↑, deaths↓;
  s_a↑ ⇒ old stock↑; s_o↑ ⇒ stationary old per adult↑.
  Growth first, ageing second.
- `fertility_decline`: f↓ ⇒ births, R, next generation,
  stationary dependency, burden all ↓; crossing R=1
  reverses generational direction.
- `household_formation_dynamics`: steady households
  h·A/d, fixed point, gap contracts by exactly 1−d per
  period; formation↑ ⇒ steady households↑, dissolution↑ ⇒
  ↓; steady average size P·d/(h·A); splitting fixed
  population raises total fixed costs, lowers size.
- `migration_flows`: gain = wage gap − cost; move iff gap
  exceeds cost; inaction band |gap| ≤ cost; two-region
  flow conserves population, destination gain = source
  loss; capital per person dilutes at destination,
  concentrates at source; net migrants carry rate's sign.
- `demographic_transition`: from fHigh·sLow=1, mortality
  fall gives fHigh·sHigh>1 (growth), fertility fall to
  fLow·sHigh<1 (decline); ordered threshold crossings.
- `capital_and_ownership_dilution`: population growth at
  fixed capital/shares lowers both per person; constancy
  iff stock grows in exact population proportion; factor
  growth cuts per-person capital by that factor.
- `cited_demography_legs_beside_headline`: `CohortBox.T_pos`/`T_anti`
  (named N/b/ρ), `HouseholdState` mass_pos (via Valid)/
  `wealth_sum`/`savingMass_pos`, `LabourAggregate.
  Lsup_bounds`/`Lsup_lt_total`, `SelfReproduction.
  no_reproduction_one_good`/`one_good_stock` (named c, a),
  cited whole.

## NEGATIVE

- `population_momentum_NEGATIVE`: R=1 exactly yet a child
  cohort above the adult stock gives next adults and next
  births strictly above today's. Replacement fertility
  does not stop growth already embodied in the cohort.
- `one_off_migration_NEGATIVE`: R<1, one-off inflow raises
  stock once; next generation still smaller; level effect
  contracts by exactly R per generation
  (stock = no-inflow stock + Rⁿ·inflow); only perpetual
  inflow holds stock, at inflow/(1−R).
- `longevity_dependency_NEGATIVE`: s_o↑ raises stationary
  old per adult, stationary dependency and total per
  adult, lowers support ratio. Longevity arrives as a
  support burden.

## Witness (concrete)

f=2, s_c=1/2, s_a=4/5, s_o=1/2, formation 1/10,
dissolution 1/20, net migration 1/20, migration cost 1,
child cost 3, fixed cost 2; stocks 200/100/160. R=1,
births=deaths=200, net migrants 5, next stocks 200/100/160
fixed closed, total 460 closed / 465 open, dependency
18/5, support 5/18, stationary old per adult 8/5, next
households 105 from 100, steady households 200, average
size 23/10, fixed costs 400, burden 6, migration gain 2
(10→13) and 0 (10→11), capital per person 2 at 920,
ownership per person 1, momentum cohort 300 → next adults
150, next births 300, s_o=3/4 → old per adult 16/5,
dependency 26/5, f=1 → R=1/2, next generation 50 from 100
and 60 from inflow-enlarged 120, doubled formation →
steady households 400. Headline hypotheses discharged in
the witness statement. `witness_concrete` exhibits all
44 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Three age stocks, one-period steps | Births, deaths, exact accounting |
| Vital rates f, s_c, s_a, s_o | R and replacement threshold |
| Formation/dissolution rates | Geometric generation dynamics |
| Net migration rate + cost | Stationary age structure, dependency |
| Child/fixed household costs | Dependency/support reciprocity, burden |
| Initial stocks where they appear | Mortality/fertility comparative statics |
| Landed mass/cohort/labour legs | Steady households, contraction, size |
| | Migration band, conservation, dilution |
| | Transition crossings; three NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `CohortBox`, `HouseholdState`, `LabourAggregate`,
`SelfReproduction` (landed, grep-verified in `formal/`),
cited as proved there. Not claimed / gaps: endogenous
fertility choice against income/costs/ownership; mortality
responding to income/health/environment; finer age
structure and stable-age eigenvalue analysis away from
replacement (only R=1 stationary structure and generation
map solved); two-sex household matching; migration in
equilibrium against wages/housing/congestion (sign and
conservation only); join to landed GE with moving masses;
optimal population/migration policy; empirical calibration.
Net migration proportional to adults; a constant absolute
inflow appears only in the one-off NEGATIVE fixed point.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check. Main risks:
`div_lt_div_iff`/`lt_div_iff₀`/`div_eq_iff` names and
argument order; structure-update projections in
`show` steps (fertility/survival/formation comparative
statics, stationary dependency invariance);
`field_simp`+`ring` on stationary old stock, household
steady state/contraction/average size, dilution identities
and the perpetual-inflow fixed point; cited-bundle
restatements matching sources exactly (especially
`CohortBox` section implicits N/b/ρ with implicit t/j
inferred from hypotheses, `HouseholdState.Economy.Valid`
projections, `LabourAggregate.Lsup` implicit w);
witness `norm_num` over structure updates.

Fix note. New `demography_headline` joins accounting, replacement and dependency legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive fertility. Status stays PARTIAL. OPEN: fertility and migration choice.
Composition OPEN: `cited_demography_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL. Count check (this backfill round, not compiled locally): 47 declarations, 47 qualified `#print axioms`, count-matched; `headline_witness` applies `demography_headline` by name and `headline_NEGATIVE` is the same witness model with `fertilityRate := -2`, dropping `0 < fertilityRate`.
