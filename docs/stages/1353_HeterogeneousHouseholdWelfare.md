# Stage 1353: Heterogeneous household welfare

**Status: PARTIAL.** Milestone 8. Map row: partial — 1178/1181
heterogeneity, draft 1299 no-ranking NEGATIVE; gap is welfare
comparison across types in the canonical economy, with P2
witnesses. This stage builds the comparison apparatus over a
finite type space (Pareto, weighted aggregate, compensation
test, utility floor), joins it to the landed curvature and
patience heterogeneity, and exhibits a two-type witness. The
canonical-economy join remains open: allocations here are
supplied, not delivered by the canonical equilibrium with its
prices, ownership path and issuance rule feeding type utilities.
Draft 1299 is context only and is not imported.

**Normative status.** Every criterion in this stage is a chosen
normative rule, not a derived truth. Pareto dominance, weighted
aggregate welfare, the compensation (potential Pareto) test and
a utility floor each encode a decision about whose utility
counts and how losses may be traded against gains. The weights
and the floor level are inputs. No result here derives a
criterion from efficiency, equilibrium or the type parameters,
and no ranking is presented as following from the economy
alone.

## Model

Finite types `I`, each with curvature and patience (the Stage
1178 and Stage 1181 parameters), a chosen welfare weight, and a
supplied utility function (`HouseholdTypes`, each field on its
own line). Allocations are consumption vectors `c : I → ℝ`.
`ParetoDominates` is weak improvement for every type with
strict improvement somewhere, in type utilities;
`aggregateWelfare w u c = ∑ i, w i * u i (c i)` at chosen
weights; `PotentialPareto` is the compensation test (some
Pareto-dominating allocation affordable at the reform's
aggregate consumption); `FloorAtLeast` is a utility floor met
by every type.

## Results

- `pareto_not_cycle`, `pareto_trans`: Pareto dominance is
  transitive and never cycles — a partial discipline, not a
  complete ranking.
- `pareto_implies_weighted_aggregate`: Pareto improvement
  raises every nonnegative-weighted aggregate, strictly when
  the gaining type has positive weight.
  `consumption_pareto_implies_aggregate`: consumption Pareto
  improvement strictly raises aggregate consumption.
- `compensation_exists_of_surplus`: strictly increasing type
  utilities, transferable consumption and a strict aggregate
  surplus give a compensated allocation Pareto-dominating the
  baseline at the reform's aggregate (surplus handed to one
  named type; recipient is a choice).
  `potential_pareto_asymmetric`: the compensation test cannot
  pass in both directions under those hypotheses — no
  Scitovsky reversal in this restricted setting.
- `pareto_preserves_floor`: weak Pareto moves preserve any
  floor the baseline met.
- `curvature_valuation_opposite_response`: curvatures on
  opposite sides of one give opposite saving-share responses
  to a return rise and opposite compute-share responses to a
  price rise (1178 `saving_elasticity_sign`,
  `compute_share_price_response`, cited with named arguments).
  Valuation signs are type-dependent; no representative type
  signs either movement.
- `share_weighted_welfare_concentrates`: welfare weights equal
  to Stage 1181 ownership shares under full sale tend to the
  uniquely most patient type's utility alone (1181
  `patient_concentration`, cited). Share-weighted welfare
  asymptotically counts one type.
- `cited_heterogeneity_bundle`: 1178 `crra_demand`,
  `euler_crra`, `log_not_generic`; 1181
  `aggregate_saving_heterogeneous` (bounds, vertex values,
  distribution dependence; the Euler leg of that theorem is
  not restated) and `no_interior_stationary_unequal`; 354
  `hetero_crra_debt_traded`, `issuer_and_holder`; 362
  `pigou_dalton`, `equal_maximises` under a common concave
  utility. Cited as proved there, signatures checked by grep
  against the landed modules.

## NEGATIVE

- `aggregate_improvement_not_pareto_NEGATIVE`: for all
  `0 < b < a`, reform `(1 + a, 1 - b)` beats `(1, 1)` on
  aggregate consumption and equal-weighted welfare while type
  two is strictly worse and Pareto dominance fails. Aggregate
  improvement does not imply Pareto improvement.
- `ranking_flips_with_weights_NEGATIVE`: whenever type one
  gains and type two loses, strictly positive weights exist
  ranking the reform above the baseline and strictly positive
  weights ranking it below. No type-independent aggregate
  ranking exists for a reform with a loser; the weights are
  the ranking.
- `compensation_possible_not_paid_NEGATIVE`: the same family
  passes the compensation test while the uncompensated reform
  leaves the loser strictly worse. Compensation possible in
  aggregate is not compensation paid.
- `aggregate_improvement_breaks_floor_NEGATIVE`: the same
  family breaks the floor of one the baseline met, while
  aggregate consumption rises.
- `zero_weight_type_invisible_NEGATIVE`: a strict Pareto
  improvement confined to a zero-weight type leaves weighted
  aggregate welfare exactly unchanged.
- `equal_not_optimal_heterogeneous_NEGATIVE`: type-dependent
  valuation `a > 1` makes `(2, 0)` beat `(1, 1)` under equal
  weights at equal aggregate. Equal-maximises (362) is a
  common-utility theorem, not a heterogeneous one.

## Witness (two types, P2-style)

Curvatures `(1/2, 2)` straddling one; patiences `(1/2, 3/4)`,
type two uniquely most patient; equal chosen weights; identity
utilities. Baseline `(1, 1)`, reform `(5/2, 1/2)`, compensated
`(1, 2)`. Reform aggregate `3` against `2`, equal-weighted
welfare higher, weights `(1, 4)` reverse it (`9/2` against
`5`), Pareto fails (type two at `1/2`), floor of one broken,
compensation test passed through `(1, 2)`. At discount factor
`3/4` a return rise `1 → 2` raises type one's saving share and
lowers type two's; at preference weight `1/2` a compute price
rise `1 → 2` lowers type one's expenditure share and raises
type two's. Aggregate patience at equal shares is `5/8`,
between the two patiences. `witness_two_types` discharges every
headline hypothesis at these numbers.

## Supplied vs derived

| Supplied | Derived |
|---|---|
| Type curvatures and patiences | Pareto order properties (transitivity, no cycles) |
| Type utility functions | Pareto ⇒ weighted aggregate and floor preservation |
| Welfare weights and floor level (normative choices) | Compensation existence under a strict surplus; test asymmetry |
| Allocations compared; criterion chosen | Opposite valuation responses across the curvature threshold |
| Canonical-economy consumption path (not derived here) | Share-weighted welfare concentrates on the most patient type |
| Recipient of compensation surplus | Six NEGATIVE results; two-type witness arithmetic |

## Built on / not claimed

Built on Stage 1178 (`CRRAComputeHouseholds`), Stage 1181
(`UnequalPatienceComputeGE`, with `VotedOwnership.Simplex` and
`ConstrainedShares.stepK` in the cited statements), Stage 354
(`HeteroCRRADebt`), Stage 362 (`DiminishingWelfare`). The
comparison legs are proved directly here because no landed
module states Pareto against aggregate against compensation
against floor in this type space; that is stated in the module
header rather than dressed as a citation.

Not claimed: any criterion derived or endorsed; interpersonal
comparability beyond a chosen criterion's assumptions; welfare
comparison inside the canonical economy (the map gap, narrowed
to the finite-type apparatus plus the share-weighted
concentration leg); a ranking of regimes (draft 1299's
exhibits, not imported); desirability or otherwise of
concentration; any number about a real economy.

CI risk: stage is integrated, integrated in v2.32; no local oleans,
so the integration build and axiom harvest are the first full
compiler check. Main risks are the cited-bundle restatements
matching their sources exactly (including instance-implicit
introductions in the bundle proof), `Finset.sum_lt_sum` /
`tendsto_finset_sum` argument shapes, defeq unfolding of
`aggregateWelfare`/`aggregateConsumption` against sum lemmas,
and the witness `norm_num`/`fin_cases` computations on matrix
allocations.

## Priority 1 and 3 audit

`pareto_headline_witness` now applies weighted aggregate agreement and compensation at the two type witness. The existing NEGATIVE results use the same type and allocation model.

## Backfill audit (2026-12-21)

Pair already present, so no Lean change in this round and no
`Witness1353` module exists or was added.
`pareto_headline_witness` applies
`pareto_implies_weighted_aggregate` and
`compensation_exists_of_surplus` by name at the two-type
witness, with `witness_two_types` discharging the headline
hypotheses at numbers; the same-model NEGATIVEs include
`aggregate_improvement_not_pareto_NEGATIVE`,
`ranking_flips_with_weights_NEGATIVE`,
`compensation_possible_not_paid_NEGATIVE`,
`aggregate_improvement_breaks_floor_NEGATIVE`,
`zero_weight_type_invisible_NEGATIVE` and
`equal_not_optimal_heterogeneous_NEGATIVE`. Label checked:
PARTIAL in both the formal header and this note, retained and
not upgraded. Count by plain read: 32 declarations, each with
a qualified `#print axioms` line. Not compiled in this round;
this audit is a plain-read check only and the CI/lane verdict
remains the compiler verdict.
