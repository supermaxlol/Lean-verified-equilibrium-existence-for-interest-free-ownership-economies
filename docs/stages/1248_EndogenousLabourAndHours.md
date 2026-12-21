# Stage 1248: EndogenousLabourAndHours — hours and labour at the joined wage

**Status: PARTIAL.** Wave 11, eliminating Stage 1244's supplied
`DateConsistency` clause by clause. This stage closes `labour_eq`
and `labour_pos` and the frozen-`ℓ` defect. Draft, not yet
compiled; CI compiles the integrated library. Manifest, lakefile and
axiom-log entries follow CI confirmation. No complete-economy
claim is made.

## Income concept

Non-labour income is dividend income: share `s.x i` of the rent
bill `rentC * K`, per unit mass `par.μ i`. It replaces the
supplied `par.m` of Stage 1024 in every theorem here; `par.m`
appears only in the labelled goods-only regression. The wage-only
type of `Valid.hm0` is therefore unavailable, and labour
positivity does not use it.

Named strengthenings of the landed hypotheses: every type has
positive mass (`∀ i, 0 < par.μ i`; `Valid` gives this only at
`par.i0`, and per-capita dividend income divides by mass), and
masses sum to one (`∑ i, par.μ i = 1`; `Valid` does not state
it). Shares are on the simplex; stocks `s.K` and compute quantity
`C` are positive and given.

## The sign check

The wage falls in aggregate labour `L` and dividend income rises
in `L`; output cancels in their ratio. Chosen hours are exactly

`max 0 ((1 - φ i * α * s.x i * L / (par.μ i * (1 - α - γ))) / (1 + φ i))`

for `L > 0` (`hoursOf_eq`). The labour map is therefore antitone
and continuous on `(0, ∞)`, bounded by the wage-only aggregate
`∑ i, par.μ i / (1 + φ i) < 1`, and bounded below near zero by
that aggregate minus a linear term. Interiority is not assumed:
at small aggregate labour the wage is large and dividend income
small, so some type always works. The design's interiority
hypothesis is discharged by the formula, not carried.

## What is proved

- `dividendIncome`, `hoursOf`, `labourMap`: definitions above.
- `dividendIncome_aggregate`: mass-weighted dividend income is
  exactly the rent bill `rentC * K`.
- `hoursOf_eq`: the explicit hours formula.
- `labourMap_antitone`: antitonicity on positive labour.
- `labourMap_continuousOn_bounds`: continuity on `(0, ∞)`,
  values in `[0, ∑ i, par.μ i / (1 + φ i)]`, bound below one.
- `labour_fixed_point_exists_unique`: unique `L ∈ (0, 1)` with
  `L = labourMap par s C L`, some type working a positive amount
  there. `labour_pos` derived.
- `hours_optimal`: at the fixed point, `HouseholdPlan.Intra` for
  every type at the wage and dividend income, aggregating to
  `L`. `labour_eq` derived; successor hours are `hoursOf` at
  the successor state (join consumed in Stage 1255).
- `wage_rent_consistency`: factor prices positive, factor bills
  exhaust output, aggregate dividend income is `α * Y`.
- `all_idle_labour_zero` (NEGATIVE): all types idle at a
  positive candidate labour implies chosen aggregate labour
  zero, the candidate is not a fixed point, and fixed labour
  overstates chosen labour by the whole unit.
- `labour_regressions`: Stage 1006 goods-only equilibrium at
  supplied `par.m`, Stage 1107 supplied-wage fixed point, and
  Stage 1179 fixed-labour overstatement, each in its own income
  concept. Unit labour `L = 1` (Stages 1184/1186) is identified
  as a parameter restriction, not recovered as a theorem.

## Imports

`DynamicComputeEquilibriumState` (1237), `LabourAllTypes`
(1003), `HouseholdPlan`, `ComputeAugmentedProduction` (1167),
`TransitionDividendLabour` (1179), `LabourEquilibrium` (1006),
`DividendHours` (1107). Section-implicit citations carry named
arguments (`lopt_mem`, `labour_fixed`, `fixed_labour_overstates`).

## Limits

Stocks, shares and compute quantity are given; expenditure,
saving, supply and the successor-hours transition join are
later Wave 11 stages. The fixed point is at one date. No claim
about a real economy.

## Priority 1 and 3 fix

Witness and NEGATIVE added. `labour_fixed_point_exists_unique_witness` applies the headline in the shared one-type economy. `mass_sum_necessary_NEGATIVE` drops only the mass-sum bound. Positive tastes alone do not bound aggregate hours. Status remains PARTIAL.

## Backfill check

Pair already present, checked by reading: witness
`labour_fixed_point_exists_unique_witness` applies the headline
by name in the shared one-type economy, and
`mass_sum_necessary_NEGATIVE` drops the single named mass-sum
hypothesis `hμsum`. No formal change in this round. Corrected
count: fourteen declarations (three definitions, eleven
theorems), unchanged. Status remains PARTIAL; no label upgrade.
Not compiled in this round; CI is the verdict.
