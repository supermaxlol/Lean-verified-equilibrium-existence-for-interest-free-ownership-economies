# Stage 1407: Observable implications of ownership economies

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 19
(1407–1411), Stage 1407, milestone opener: testable
implications for output, investment, ownership, risk and
distribution. Landed base: capital income = fraction α of
output (`FactorShares.capital_income`, 928); capital income
distributed in proportion to ownership, total wealth =
labour income + profit at shares summing to one
(`OwnershipDistribution.capital_income_share`,
`total_wealth`, 250); par claims above assets leave a holder
short, NAV payment pays exactly the assets, units recover
amount raised (`FinancingClaims.par_trilemma`, `nav_total`,
`units_value`) -- grep-verified in `formal/`. stage integrated in v2.32
only; integrated in v2.32. Neighbours
1408–1411 prose-cited only, not imported. **No data in hand
and none claimed**; implications are conditional arithmetic
stated before data are consulted.

## Model

One economy, one period, stated observables: output,
consumption, investment, public spending, wage bill, profit,
other income, broad/top ownership shares, capital,
depreciation rate, saving, assets, claims, reserves,
predicted output + tolerance, comparator output, downside
profit, population. Nothing estimated, sampled or fitted.

## Results

- `output_accounting_implication`: residual = output −
  consumption − investment − public spending; zero iff output
  = absorption; sign and extra-output forms exact.
- `income_split_implication`: income residual zero iff wage
  bill + profit + other income exhaust output; profit share
  of output below 1 iff profit below positive output.
- `investment_and_capital_implication`: next capital =
  undepreciated capital + investment; grows iff investment >
  depreciation; investment share = investment/output.
- `ownership_income_implication`: broad/top incomes =
  shares · profit; sum to profit at shares summing to 1;
  income share of profit = ownership share (profit ≠ 0).
- `distribution_implication`: income gap = share gap ·
  profit; sign = share-gap sign at positive profit; equal
  shares ⇒ equal incomes.
- `risk_sharing_implication`: downside losses = shares of
  profit fall; sum to whole fall at shares summing to 1.
- `saving_investment_implication`: saving − investment zero/
  positive/negative iff saving =/>/< investment.
- `reserve_and_claims_implication`: cover surplus = assets +
  reserves − claims; ≥ 0 iff claims within cover.
- `prediction_residual_implication`: residual = observed −
  predicted; within tolerance iff in [−tol, tol]; outside iff
  below −tol or above tol (`abs_le`/`lt_abs`).
- `comparative_implication`: difference vs comparator, sign
  and zero forms; per-capita output = output/population.
- `measurement_revision_implication`: revising observed value
  revises residual by exactly the revision; closing revision
  brings revised value to prediction.
- `breadth_concentration_implication`: shares summing to 1,
  profit > 0: broad share > 1/2 iff broad income > top
  income; gap = (2·topShare − 1)·profit.
- `joint_observable_conditions`: zero accounting residual +
  shares sum 1 + prediction in tolerance + claims in cover ⇒
  output = absorption, incomes sum to profit, residual in
  band, cover surplus ≥ 0.
- `scale_and_units_implication`: common scaling leaves
  investment and broad-income shares unchanged; per-capita ·
  population = output.
- `observable_implications_of_ownership_economies`
  (headline): under accounting/income/share/tolerance/cover
  conditions — output = absorption, income parts exhaust
  output, incomes sum to profit, broad share of profit =
  broad share, downside losses split by shares, residual in
  tolerance, claims covered, capital-growth iff.

## NEGATIVE

- `accounting_residual_NEGATIVE`: output 900 vs 600 + 250 +
  150 = 1000 ⇒ residual −100 ≠ 0.
- `shares_above_one_NEGATIVE`: shares 3/5 + 3/5 = 6/5;
  incomes at profit 300 sum to 360 > 300.
- `prediction_outside_tolerance_NEGATIVE`: observed 1040 vs
  predicted 980 ⇒ residual 60, outside tolerance 25 by 35.
- `claims_beyond_cover_NEGATIVE`: claims 900 vs assets 800 +
  reserves 50 = 850 ⇒ surplus −50, shortfall 50.

## Witness (concrete)

Output 1000 = 600 + 250 + 150 = 550 + 300 + 150, residuals
0. Broad share 3/5 income 180, top 2/5 income 120. Capital
2000, depreciation rate 1/20, depreciation 100, next capital
2150. Saving 400, saving − investment 150. Assets 800,
claims 750, reserves 100, cover surplus 150. Predicted 980,
residual 20, tolerance 25. Comparator 950, difference 50.
Downside profit 200, broad downside income 120, loss 60.
Population 50, per-capita 20. Profit share 3/10, investment
share 1/4. 21 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Output, consumption, investment, public spending | Accounting residual |
| Wage bill, profit, other income | Income residual, profit share |
| Broad/top shares | Ownership incomes, gap, downside losses |
| Capital, depreciation rate | Depreciation, next capital |
| Saving | Saving−investment surplus |
| Assets, claims, reserves | Cover surplus/shortfall |
| Predicted output, tolerance | Prediction residual, band position |
| Comparator, downside profit, population | Difference, downside incomes, per-capita |

No dataset supplied or claimed; supplied = observables a
dataset would have to report.

## Built on / not claimed / honest gaps

Built on `FactorShares` (928), `OwnershipDistribution`
(250), `FinancingClaims`, cited as proved there. Not claimed
/ gaps: no data in hand; supplied numbers ≠ measured
economies, estimates or forecasts; zero residual ≠ evidence
theory holds anywhere; within-tolerance at supplied numbers
≠ successful prediction; dataset/measurement/sampling
(1409); identification/calibration (1408); matched
architecture comparison (1410); out-of-sample testing
(1411); dynamics; within-group heterogeneity; join to landed
GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `OwnershipDistribution` citations
with implicit `{H}`/`[Fintype H]` variable inclusion (S
instance assumed not included) and `intro H _inst` instance
registration; `ModifiedGoldenRule.mpk` qualification through
`FactorShares` imports and rpow form `K ^ α`;
`mul_div_cancel_right₀`/`div_lt_one`/`abs_le`/`lt_abs`/
`mul_div_mul_left` forms; `linear_combination` in breadth
gap; tuple indices in joint/headline projections; import
weight of `FactorShares`; `norm_num` on `|residual|` witness
and NEGATIVE conjuncts; `noncomputable section` placement.
Audit: 1002 lines, 36 declarations, 36 qualified
`#print axioms` in declaration order, fields one per line,
clean token audit (no sorry/admit, no lambda, no tool
mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: `scale_and_units_implication` old zero output ratio leg. New leg needs output nonzero. Ratio times output returns investment.
Composition OPEN: `cited_observable_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill check (witness/NEGATIVE pair)

- Pair already present, no formal edit this round: `witness_concrete`
  plus `headline_witness`, which states all six hypotheses of the
  headline's first leg (accounting and income residuals zero, shares
  summing to one, profit nonzero, prediction residual within
  tolerance, claims within assets plus reserves) as conjuncts at
  `witnessSystem` and applies
  `observable_implications_of_ownership_economies` by name for the
  last leg. Four NEGATIVEs present: `accounting_residual_NEGATIVE`,
  `shares_above_one_NEGATIVE`, `prediction_outside_tolerance_NEGATIVE`,
  `claims_beyond_cover_NEGATIVE`.
- Label stays PARTIAL, not upgraded. This is an empirical-facing
  stage: the witness/NEGATIVE numbers are supplied concrete values,
  never proved observations, predictions tested on data, or evidence
  about any real ownership economy.
- Audit count corrected above to the current formal file
  (1002 lines, 36 declarations, 36 qualified `#print axioms`).
- Not compiled in this round: no local compile was run; compile/CI
  verdict remains with the integration build and axiom harvest.
