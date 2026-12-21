# Stage 1368: Heterogeneous firm technology

**Status: PARTIAL.** Milestone 11 (general production theory),
Roadmap 1367–1416: different firms, productivity, cost structures,
technologies and capacities. stage integrated in v2.32 only -- integrated in v2.32, no
repo edits. Draft stages 1347–1350 are not imported; landed modules
only (1153, 1154, 1157, grep-verified in `lean-work/formal/`).

## Model

`FirmPopulation J`: per firm productivity `θ j`, fixed cost, capacity,
entry cost, salvage value — dispersion in all five at once. At output
price `p` and common input price `w`, unit variable cost is `w / θ j`
(Stage 1153's proportional-productivity slice), operating surplus at
capacity is `(p - w / θ j) * capacity j - fixedCost j`, and a firm is
`Active` when surplus is nonnegative. Aggregate productivity at
output shares `s` is `∑ j, s j * θ j`, against unweighted mean
productivity.

## Results

- `active_iff_margin`: active iff unit variable cost ≤ price net of
  fixed cost per unit capacity, `p - fixedCost j / capacity j`. Fixed
  cost and capacity enter selection only through that per-unit term.
- `active_iff_cutoff`: when the net margin is positive, active iff
  `θ j` clears the firm-specific cutoff
  `w / (p - fixedCost j / capacity j)`. No single industry cutoff
  unless fixed cost per unit capacity is common.
- `selection_upward_in_productivity`: at equal fixed cost and
  capacity, selection is upward closed in productivity.
- `entry_threshold_heterogeneity`: at equal productivity and
  capacity, strictly lower fixed cost is strictly separated by some
  price — low-fixed-cost firm active, high-fixed-cost firm inactive.
  Productivity alone does not determine who is in.
- `entry_exit_thresholds_differ`: Stage 1157 amortised thresholds
  `entryCost j / T`, `salvage j / T` differ across firms whenever
  entry costs / salvage values differ; the hysteresis band is a
  family of firm-specific bands.
- `aggregate_eq_mean_add_reallocation`: aggregate productivity =
  mean productivity + `∑ j, (s j - 1 / card J) * (θ j - mean)`, the
  share–productivity covariance (Olley–Pakes form). Aggregate beats
  mean exactly when output sits disproportionately with productive
  firms.
- `aggregate_bounds`: nonnegative shares summing to one put the
  aggregate between least and greatest firm productivity.
- `reallocation_gain`: shifting share `δ > 0` from firm `i` to a
  strictly more productive firm `j` preserves total shares and raises
  aggregate productivity by exactly `δ * (θ j - θ i)`.
- `cited_heterogeneous_base_beside_headline`: landed legs cited whole with named
  arguments — 1153 `proportional_productivity`, 1154
  `dispatch_cost_is_input_bill`, 1157 `hysteresis_band`.

## NEGATIVE

- `aggregate_not_pinned_by_mean_NEGATIVE`: mean productivity does not
  pin aggregate productivity. Productivities `1, 3` (mean `2`) give
  aggregate `2` at equal shares and `3 / 2` when 3/4 of output sits
  with the low-productivity firm. Dispersion with adverse allocation
  lowers the aggregate at fixed mean; the mean alone certifies
  nothing.
- `most_productive_need_not_be_largest_NEGATIVE`: a firm 4× as
  productive with 1/10 the capacity is active alongside its rival and
  produces 1/10 as much at capacity. Size is capacity, not
  productivity.

## Witness (two firms)

`witnessPopulation`: productivities `4, 1`; fixed costs `1, 2`;
capacities `1, 10`; entry costs `3, 5`; salvage `1, 2`.
`witness_two_firm` discharges the headline hypotheses: positive
productivity/capacity and salvage < entry cost for both firms; both
active at price `2`, input price `1`; productive firm clears cutoff
`1` with productivity `4`; mean productivity `5 / 2`, capacity-share
aggregate `14 / 11` (below the mean), reallocation term `-27 / 22`,
decomposition identity at those shares; most productive firm is the
smaller; entry/exit thresholds differ across firms; cited 1157
hysteresis band for firm 0 exhibited.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Firm population: productivities, fixed costs, capacities, entry costs, salvage values | Margin and cutoff characterisations of selection |
| Common output price `p`, input price `w` | Upward-closed selection in productivity at fixed cost structure |
| Output shares `s` where aggregate productivity is stated | Strict separation by fixed cost at fixed productivity |
| In cited legs: requirement matrices, input prices, dispatches, horizon (1153/1154/1157) | Firm-specificity of entry/exit thresholds |
|  | Mean + reallocation decomposition; aggregate bounds |
|  | Exact reallocation gains `δ * (θ j - θ i)` |
|  | Both NEGATIVEs |

## Built on / not claimed

Built on Stage 1153 (`HeterogeneousComputeOperators`: `unitCostOp`,
`proportional_productivity`, `aggregate_cost` behind the dispatch
bill), Stage 1154 (`CostBasedComputeDispatch`: `dispatchCost`,
`dispatch_cost_is_input_bill`), Stage 1157
(`ComputeOperatorEntryExit`: `hysteresis_band`). Cited as proved
there, not re-derived.

Not claimed: equilibrium existence for the heterogeneous population;
derivation of shares from merit order plus entry (aggregate
productivity as equilibrium object remains open); prices, capacities
or productivities derived; firm growth/learning/innovation (1370);
ownership or financing of entry cost; welfare ranking beyond the
aggregate arithmetic; any real-industry number. General
requirement-matrix technology is cited from 1153, not re-stated in
firm terms; surplus is evaluated at capacity; shares are supplied.

## CI risks

stage is integrated, integrated in v2.32; **not compiled** -- no local
oleans, so the integration build and axiom harvest are the first full
compiler check. Main risks: (1) cited-bundle restatements in
`cited_heterogeneous_base_beside_headline` matching 1153/1154/1157 signatures exactly
(named arguments used; `hysteresis_band` cast `(T : ℝ)` restated);
(2) Mathlib lemma names `div_le_iff₀`, `inv_le_inv_of_le₀`,
`mul_div_mul_right`, `mul_one_div_cancel`, `div_mul_cancel₀`,
`inv_mul_eq_div`; (3) witness/NEGATIVE `norm_num`/`fin_cases`/`simp`
computations on `Fin 2` if-then-else populations, including
projection reduction for the anonymous-constructor population in
`most_productive_need_not_be_largest_NEGATIVE`; (4) the
sum-splitting rewrites in `aggregate_eq_mean_add_reallocation` and
`reallocation_gain` (`Finset.sum_add_distrib`/`sum_sub_distrib`
occurrence order).

## Priority 1 and 3 audit

`witness_two_firm` already applies the cutoff and aggregate decomposition results at the two firm population. The existing NEGATIVE results use the same firm population model. No Lean change was needed.
Composition OPEN: `cited_heterogeneous_base_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1365–1369 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change: `witness_two_firm` applies `active_iff_cutoff` and
`aggregate_eq_mean_add_reallocation` by name at
`witnessPopulation`, and `aggregate_not_pinned_by_mean_NEGATIVE`
/ `most_productive_need_not_be_largest_NEGATIVE` are same-model
counterexamples at the same two-firm numbers. No separate
`Witness1368` module. Count checked against formal: 20
declarations, 20 qualified `#print axioms` lines. Label
remains PARTIAL, composition of the cited base into the
headline OPEN as flagged above; not upgraded. Not compiled in
this round — note-only alignment; CI is the verdict.
