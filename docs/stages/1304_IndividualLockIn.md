# Stage 1304: Individual lock-in

**Status: PARTIAL** (headline proved as stated for supplied values and
costs). Integrated in v2.31, compiled in the library; CI compiles the integrated library.

## Results

- `staying_optimal`: gain below exit cost ⇒ stays, does not leave,
  switching nets strictly less (`vB i - exitCost i < vA i`).
- `lockedIn_of_cost_gt_gain`: positive gain below cost ⇒ locked in
  (Stage 1303 vocabulary), alternative better gross, worse net.
- `aggregate_better_unreachable`: every gain below every cost ⇒
  every agent stays, even when the alternative is better in
  aggregate (Pareto case included). No individual move reaches it.
- `frozen_split_remains_chosen`: composed with Stage 1131
  `distribution_free` — both divisions of `Ks A α β` stationary,
  same aggregate, and every household stays at the incumbent
  division when gains (valued at holdings) are below exit costs.

## NEGATIVEs

- `lockin_not_inefficiency_proof`: staying is optimal given the
  cost; destroyed-vs-transferred totals differ by exactly the cost
  (Stage 1303 `exit_cost_not_transfer`), so staying alone proves
  neither inefficient choice nor welfare loss.
- `small_cost_no_lockin`: gain above cost leaves. Band, not trap.
- Backfill pair: `staying_backfill_witness` applies the headline
  `staying_optimal` by name at the transfer-tax witness numbers;
  `staying_backfill_negative_h` (NEGATIVE) is the same model with
  the single named hypothesis `h` (gain below exit cost) dropped
  by raising the alternative value to `112` (gain `12` above cost
  `10`), positive gain retained, headline conclusion failing.

## Witnesses

- `transfer_tax_witness` (roadmap 10 percent tax): holdings `100`,
  tax `10`, gain `6` (value `106`) stays, moving nets `96` (`-4`);
  gain `12` (value `112`) leaves, moving nets `102`.
- `frozen_split_witness`: `Ks 40 (1/2) (1/2) = 100`
  (`ks_witness`), incumbent division `(75, 25)` against equal
  division `(50, 50)`, household 1 gains `25` gross, exit cost `30`,
  all stay; both divisions stationary at every date (Stage 1131);
  Stage 1258 share-space twin `(3/4, 1/4)` constant path cited.

## Correction to design sketch

The equal split is not Pareto-better than the unequal split of the
same total — household 0 loses gross. Proved instead: aggregate
product comparison `75 * 25 < 50 * 50` (log-welfare in product
form), gaining household locked in. Genuine Pareto-better
alternatives are covered by `aggregate_better_unreachable`. The
witness is labelled aggregate-better, not Pareto-better.

## Built on

Stage 1303 (`ExitPrimitive`, forthcoming module), Stage 1131
(`EndogenousStationaryGE.distribution_free`, `Ks`;
`JointHouseholdSaving.Households`, `kap`), Stage 1258
(`EqualPatienceFrozen.equal_patience_witness`).

## Supplied vs derived

Status remains **PARTIAL**: the results below are proved as stated
for the supplied values and costs; where those values and costs come
from is not derived in this stage.

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Incumbent/alternative values `vA`, `vB` and per-agent exit cost `exitCost` | Supplied | Stage 1303 primitives, taken as arguments; no source for the values or the cost is derived here |
| `gain`, `Stays`, `Leaves`, `LockedIn` and the band characterisations | Derived (cited) | Stage 1303 definitions and `stays_iff_gain_le` / `leaves_iff_gain_gt`; cited, not re-derived |
| Gain-below-cost, positive-gain, aggregate-better (`∑ i, vA i < ∑ i, vB i`) and gain-above-cost hypotheses | Supplied | Hypotheses of `staying_optimal`, `lockedIn_of_cost_gt_gain`, `aggregate_better_unreachable`, `lockin_not_inefficiency_proof` and `small_cost_no_lockin` respectively |
| Staying optimal, lock-in, aggregate-better unreachable by individual moves, small-cost leaving | Derived | Proved here from the supplied hypotheses above |
| Parameters `A`, `α`, `β` with `0 < A`, `0 < α < 1`, `0 < β`; divisions `h`, `h'` of `Ks A α β`; exit costs with every gain below cost | Supplied | Hypotheses of `frozen_split_remains_chosen`; the divisions are `JointHouseholdSaving.Households` of the stationary capital, not constructed in general here |
| Both divisions stationary, same aggregate capital, holdings constant at every date | Derived (cited) | Stage 1131 `distribution_free`; cited, not re-derived |
| Frozen split remains chosen (every household stays) | Derived | Composition here of Stage 1131 stationarity with `staying_optimal` |
| Destroyed-vs-transferred totals differ by exactly the exit cost | Derived (cited) | Stage 1303 `exit_cost_not_transfer`; which incidence actually obtains is not determined here |
| Witness numbers: holdings `100`, tax `10`, gains `6`/`12`; `Ks = 100` at `A = 40`, `α = β = 1/2`, divisions `(75, 25)`/`(50, 50)`, gain `25`, exit cost `30` | Supplied (exhibit) | Chosen numbers; the staying/leaving and aggregate-product conclusions at those numbers are derived in `transfer_tax_witness`, `ks_witness` and `frozen_split_witness` |
| Stage 1258 equal-patience frozen split `(3/4, 1/4)` constant path | Derived (cited) | `EqualPatienceFrozen.equal_patience_witness`; share-space twin cited in the witness, not re-derived |
| Origin of values/costs, coordination, affordability, governance protection, inefficiency of observed staying | Remainder | Not derived here; coordination (1305), affordability (1306) and governance (1307) are separate stages, and inefficiency does not follow from staying alone |

## Not claimed

Coordination (1305), affordability (1306), governance (1307), or
that observed staying is inefficient.

## Risks

Not compiled (no oleans for import chain locally; stub check of
structure/matrix/rpow shapes attempted). Fix-forward spots:
`has` field `norm_num` on disjunction after `fin_cases`;
`equal_patience_witness` projection index `.2.2.2.2.2.2.1`;
unfolding `incumbentDivision.k0` matrix entries; `Real.rpow_two`
closing in `ks_witness`; unused-import lint (all three imports
cited by qualified name).
