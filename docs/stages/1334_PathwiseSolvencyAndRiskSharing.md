# Stage 1334 — PathwiseSolvencyAndRiskSharing

**Label: PARTIAL.** Milestone 4 (stochastic closure), target
1334. Not compiled in this backfill pass; no compile verdict is claimed here — CI on the integrated library is the verdict.
Manifest, lakefile and axiom-log entries follow CI
confirmation. No local Lean compile is claimed.

## Gap addressed

The closure map records 1334 as covered: "1192 quantifier
separation, 1194 risk sharing, 1201 incidence, 1284 tags.
Cite; only canonical-state restatement if needed." This stage
therefore composes rather than rebuilds: it binds the covering
results at one state type, household type, bearer type and law,
states exactly what each covering stage discharges, proves the
small glue the separate statements do not contain, and carries
the canonical-state restatement as a named supplied interface
(Stage 1317 is a stage integrated in v2.32, not imported), following the
Stage 1331 pattern.

## Coverage audit

- **1192 StochasticComputeSolvency** discharges the quantifier
  separation: `implication_chain` (pathwise → law → expected
  solvency, zero insolvent mass), `reserve_sizing_worst_run`,
  `ownership_no_default_stochastic`, `degenerate_recovers`, and
  NEGATIVEs `expected_solvent_not_pathwise`,
  `law_solvent_not_pathwise`, `refill_reserve_strict`.
- **1194 ComputeIncomeRiskSharing** discharges the sharing
  characterisation: `wage_risk_insurable_only_contingently`,
  `floor_capacity`, `aggregate_risk_unshareable`,
  `linear_equity_not_insurance`, `constant_income_no_risk`.
  Borch / nonlinear dominance / convex order / log benchmark
  are optimal-contract legs, not restated.
- **1201 ComputeLossIncidence** discharges incidence
  accounting: `incidence_exhausts`,
  `equity_incidence_proportional`,
  `fixed_claim_incidence_concentrated`,
  `equal_expected_incidence_not_equal_risk`. Channel-specific
  legs (obsolescence, wage, rationing, reserve-intertemporal)
  and the leverage / low-high-state legs are not restated.
- **1284 StochasticCapstone** discharges the retained tags:
  the `boundaries_m6` leg with expected solvency, insolvent
  mass `1 / 2`, no law and no pathwise solvency is cited in
  `boundaries_negative`. The rest is equilibrium assembly for
  1335/1336, not restated.

## Declarations (19)

- `SolvencyRiskSharingPackage` — supplied binding data: law,
  cash path and state-cash link, income, balanced transfer,
  loss, exhausting incidence, Stage 1317 interface `Prop`
  field. Each field own line and type.
- `package_solvency_chain`, `supplied_package_accounting_bundle` — chain and
  accounting at one package.
- `supplied_package_solvency_and_accounting_bundle` (headline) — pathwise
  solvency implies law/expected solvency, zero insolvent mass,
  aggregate conservation with some-household form, statewise
  and expected incidence exhaustion, interface passed through.
- `reserve_sizing_binding`, `floor_capacity_binding`,
  `wage_risk_binding` — 1192/1194 cited at the common state
  type; wage leg adds solvency of constant consumption.
- `sharing_floor_solvency` (new glue) — statewise post-transfer
  floor gives law/expected solvency, zero insolvent mass, per
  household.
- `floor_shortfall_positive_mass` (new glue) — floor shortfall
  in a positive-mass state gives positive insolvent mass and
  failure of law solvency for payout-minus-floor cash.
- `incidence_capacity_covers`, `expected_loss_bound` (new
  glue) — bearer capacities covering exhausting incidence cover
  the loss; statewise loss bound bounds expected loss.
- `ownership_vs_fixed_claim`, `equity_incidence_binding` —
  1192 ownership legs with 1201 concentration legs at same
  revenue/face; proportional incidence with expected
  exhaustion.
- `boundaries_negative` (NEGATIVE bundle, retained) — expected
  ≠ law/pathwise, law ≠ pathwise, refill reserve strict,
  linear equity not insurance, equal expected incidence not
  equal risk, 1284 tag leg.
- `balanced_transfer_not_solvency` (NEGATIVE, new) — balanced
  `+2/-2` transfers, unit income, household consumes `-1`:
  balance is not solvency; floor hypothesis cannot be dropped.
- `degenerate_regression` — constant cash/income recover
  deterministic statements.
- `witnessPackage`, `witness_pathwise`,
  `pathwise_risk_sharing_witness` (non-vacuity) — two states,
  households, bearers; law `1/2` each; cash `3, 1`; income
  `2, 4`; balanced transfer `±1` against the state; loss
  `2, 4` split evenly; interface instantiated by concrete
  proved cash bound; headline applied.

## Supplied vs derived

Supplied: all package fields (law, cash path and link, income
process, balanced transfer, incidence assignment), pathwise
solvency as headline hypothesis, the Stage 1317 canonical
interface, floor/coverage/capacity hypotheses where stated.
Derived: the composition at one package and the four glue
results plus the new NEGATIVE. Nothing supplied is presented
as derived; the canonical interface is passed through, never
concluded, and at the witness it is a concrete numeric cash
bound, not Stage 1317 coherence.

## Not claimed

Expected/law solvency implying pathwise solvency; balanced
transfers, dividends or shares insuring any household;
aggregate risk removed by sharing or financing structure;
pathwise-solvent equilibrium or contract-market existence
(1335/1336); canonical-state coherence (1317 interface);
continuum capital state or invariant law (1332/1333);
almost-sure statements (no measure on histories); any number
about a real economy. Hence PARTIAL, not PROVED: the covered
legs are composed, but pathwise solvency and canonical
coherence remain supplied.

## Risks for CI

- `StochasticCapstone.boundaries_m6.2.2.1` projection: third
  component of the boundary bundle is the quantifier-tag leg,
  counted from the landed statement.
- `(StochasticComputeSolvency.budgetOf (f h) R0).Solvent`
  dot notation resolving to the Stage 1149 `Budget.Solvent`.
- Witness `fin_cases s <;> norm_num [Fin.sum_univ_two]` for
  balanced transfer and canonical bound; `dsimp only; ring`
  after `Fin.sum_univ_two` for witness incidence exhaustion;
  `show` unfolding `witnessPackage.cashPath` in
  `witness_pathwise`; `rfl` projections of `witnessPackage`.
- `floor_shortfall_positive_mass`: `Finset.single_le_sum`
  term typed against `insolventMass` unfolding, copied from
  the Stage 1192 pattern; `dsimp only at hge` beta reduction.
- Named arguments on section-implicit citations throughout
  (`S`, `ι`, `κ`, and `α D R μ` for
  `ownership_no_default_stochastic`); `floor_capacity` cited
  without an `ι` argument, as its statement mentions only `S`.
- Imports `ComputeLossIncidence` and `StochasticCapstone`
  only; all other names arrive transitively through them.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `pathwise_risk_sharing_witness` already applies the headline at the two state witness package.

NEGATIVE. `boundaries_negative` and `balanced_transfer_not_solvency` are the negatives.

OPEN remainder. The package fields remain supplied. Composition at one equilibrium tuple is not claimed.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
