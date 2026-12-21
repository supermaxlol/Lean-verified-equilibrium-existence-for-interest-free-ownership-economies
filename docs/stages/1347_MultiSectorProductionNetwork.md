# Stage 1347: MultiSectorProductionNetwork

**Status: PARTIAL.** Integrated in v2.32. Not compiled in this
backfill round (no local compile run); CI compiles the integrated
library. Historical note: an earlier local pass against locally built
Stage 876/1070 oleans surfaced five proof errors, fixed in place, but
its confirming recompile was interrupted before a verdict, so that
pass is not a compile verdict for the current file.

Milestone 7 (general productive economy), target 1347, verdict
new in the closure map. Base: Stages 1167-1171 single
compute-augmented production and Stage 1203 network shocks.
Gap: the multi-sector / intermediate-input model class itself —
sectors producing gross output from each other's output
(input-output matrix `A`, where `A i j` is sector `i` output per
unit of sector `j` gross output) and from primary factors
(requirements `B k j`, supplies), against a final demand vector.
The single-sector stages are the degenerate case
(`serves_zero_intermediate`: with no intermediate inputs, gross
output serving a demand is the demand itself), not the model.
Wave 3 unabsorbed input-output stage lands here.

## Built on

Stage 876 `SelfReproduction` (`Productive`, `mulVec`, `vecMul`,
`mulVec_smul`, `mulVec_mono`, `ownership_prices`,
`no_reproduction_one_good`); Stage 1070 `ProductiveNetwork`
(`network_output`, `leontief_unique`, `fixed_zero`,
`fixed_nonpos`, `mulVec_sub`, `value_added_identity`,
`valueAdded`), via `import ProductiveNetwork` (which also brings
Stage 876 in). Citations grep-verified in `formal/`;
section-implicit parameters supplied as named arguments.
Stages 1167-1171 and 1203 are generalised, not imported. No
draft module is imported; the cone is landed modules only.

## Results

- `Network` / `Admissible`: supplied data (coefficients, factor
  requirements, supplies, final demand) and supplied hypotheses
  (non-negativity, productivity of `A` in the Stage 876 sense),
  each field on its own line with its own type. `intermediate`,
  `ServesDemand`, `Serves`, `factorUse`, `Feasible`,
  `factorSlack`: the model's derived vocabulary.
- Gross output: existence and uniqueness of the non-negative
  vector serving final demand (`gross_exists_unique`,
  `gross_unique`), linearity in final demand
  (`servesDemand_add`, `servesDemand_smul`, `servesDemand_zero`),
  net output equals final demand (`net_eq_final`), gross
  dominates final sector by sector and in total
  (`gross_ge_final`, `total_gross_ge_total_final`), intermediate
  demand linear and monotone (`intermediate_add`,
  `intermediate_smul`, `intermediate_mono`, `intermediate_zero`,
  `intermediate_nonneg`).
- Comparative statics: `gross_mono_demand` (raising final demand
  sector by sector raises gross output sector by sector, via
  Stage 1070 `fixed_nonpos` on the difference) and
  `factorUse_mono_demand` (the same for every primary factor, so
  the feasibility gate of a larger demand is the stricter one).
- Primary factors: factor use monotone, linear, non-negative
  (`factorUse_mono`, `factorUse_add`, `factorUse_smul`,
  `factorUse_nonneg`, `factorUse_zero`); feasibility as
  non-negative slack (`slack_nonneg_of_feasible`,
  `feasible_iff_slack_nonneg`); the factor-supply gate
  (`feasible_iff_factor_gate`, `feasible_unique`) and its sharp
  form `feasible_iff_unique_gate`: feasibility holds if and only
  if the gate holds at every non-negative output serving final
  demand, and there is exactly one such vector, so feasibility
  is a check on that vector, not a search.
- Prices and value added: total value added equals
  final-demand value at any prices
  (`value_added_eq_final_value`); total factor payments equal
  final-demand value when unit value added is factor payments
  (`factor_payment_identity`, `factor_payment_of_prices`,
  `valueAdded_of_price`); existence and uniqueness of prices for
  a supplied non-negative unit value-added vector under supplied
  transposed productivity (`price_exists`, `price_unique`,
  `price_exists_unique`, with
  `productive_transpose_one_add_zero` bridging the plain and
  `(1 + 0)`-scaled forms of transposed productivity).
- `headline_package`: the joined statement at one pair `(x, p)`
  — feasibility and its uniqueness, gross dominating final
  demand sector by sector and in total, non-negative prices
  realising the supplied value added and unique in doing so,
  value added at those prices equal to the supplied vector, and
  total factor payments equal to the value of final demand.

## NEGATIVE results

- `negative_productive_not_feasible`: productivity plus
  non-negativity do not imply feasibility. `gateFailureNetwork`
  (one sector, no intermediate inputs, unit factor requirement,
  unit supply, final demand two) is admissible with a unique
  gross output, but no feasible one; the factor gate fails and
  the supply hypotheses cannot be dropped.
- `negative_unproductive_no_output`: `unproductiveNetwork c`, a
  sector using its whole output as its own intermediate input,
  serves no positive final demand at non-negative gross output
  (Stage 876 failure boundary).
- `negative_price_not_unique_without_productivity`: without
  transposed productivity prices are not unique; the same
  whole-output sector at zero unit value added allows both price
  zero and price one. The productivity hypothesis in the price
  results cannot be dropped.

## Witness

`witnessNetwork`: two sectors, two primary factors, each sector
using half a unit of the other sector's output per unit gross, a
quarter unit of each factor per unit gross, supplies three,
unit final demand per sector. `witness_two_sector` proves every
admissibility hypothesis, exhibits feasible gross output two per
sector, intermediate demand one (strictly positive) per sector,
factor use one against supply three, total gross four strictly
above total final two. `witness_transposed_productive` and
`witness_price` discharge the price-side supplied hypotheses
(constant price one, unit value added one half, unit factor
prices), and `witness_headline` instantiates `headline_package`
at the witness, so the joined statement is non-vacuous with all
supplied hypotheses jointly satisfied at a concrete network.

## Supplied vs derived

| Supplied | Derived here |
|---|---|
| Network data `A`, `B`, supplies, final demand | Unique non-negative gross output serving final demand |
| Admissibility, incl. productivity of `A` | Linearity and monotonicity in final demand; gross-final gap as intermediate demand |
| Transposed productivity for prices | Price existence and uniqueness for supplied unit value added |
| Unit value-added vector `v`, factor prices `w`, decomposition of `v` into factor payments | Value-added and factor-payment identities; value added at unit-cost prices is `v` |
| A feasible gross output (headline only) | Feasibility gate in both forms; uniqueness of any feasible output; joined headline package |

## Gaps / open remainders

Fixed coefficients: no substitution between intermediate inputs
and primary factors, no choice of technique. Productivity,
supplies and final demand are supplied, not derived. Prices
realise a supplied value-added vector, not shown to clear any
market; endogenous value-added/factor-price formation is Stage
1348, entry/exit/capacity Stage 1349, clearing with bottlenecks
and rents Stage 1350. Headline feasibility is supplied; the gate
theorems reduce it to a check on the unique gross output, not a
derivation from primitives. No empirical claim.

## CI risks

No local oleans and no local Lean toolchain, so nothing here has
been compiled; CI compiles the integrated library. Specific risks:
definitional unfolding where `Serves` / `ServesDemand` /
`intermediate` are passed to Stage 876/1070 lemmas stated with
`mulVec` (term-mode citations rely on defeq);
`productive_transpose_one_add_zero` closes by `simpa` over the
`(1 + 0)` factor inside `mulVec`; `simp` over `Unit` sums in the
two one-sector NEGATIVEs and the price NEGATIVE; `fin_cases`
plus `norm_num [witnessNetwork]` on `Fin 2` sums with `if i = j`
coefficients; Mathlib names from memory (`Fin.sum_univ_two`,
`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`,
`Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`,
`mul_le_mul_of_nonneg_left`). Import cone is `ProductiveNetwork`
(landed) only.

## Acceptance

Qualified `#print axioms` for every declaration (53, matching
the declaration count, structures and definitions included); no
no placeholder proofs; no variable named with the lambda glyph; three
NEGATIVEs and a non-vacuity witness with hypotheses proved,
including a headline instantiation; honest PARTIAL label.
Integration (manifest, root list, stage index) is separate work
and not done here.

## Priority 1 and 3 audit

`witness_headline` already applies `headline_package` at the two sector network. `negative_price_not_unique_without_productivity` drops transposed productivity in the same network model. No Lean change was needed.

## Backfill audit (2026-12-21)

Label PARTIAL, aligned with the formal header; not upgraded. Pair already
present, so no Lean change: `witness_headline` applies
`headline_package` by name at `witnessNetwork`, and
`negative_price_not_unique_without_productivity`,
`negative_productive_not_feasible` and
`negative_unproductive_no_output` are same-model NEGATIVEs (dropping
transposed productivity / factor-supply feasibility / productivity).
Count verified: 992 lines, 53 declarations, 53 qualified
`#print axioms` lines. Not compiled in this round. Stale/contradictory
header compiled claim flagged and corrected above: the old header's
"compiled locally" sat alongside the CI-risks section's "nothing here
has been compiled"; neither is a verdict for the current file.
