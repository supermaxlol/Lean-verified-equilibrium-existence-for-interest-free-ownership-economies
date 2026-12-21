# Stage 1372: Lifecycle household economy

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 12
(complete human economy): consumption, saving, labour and
ownership across the human lifecycle. The landed base has
the pieces separately — workers' saving along a wage path
(`WorkerSaving`), the CRRA saving rate
(`CRRAOverlapSaving`), optimal hours at a date
(`HouseholdPlan` / `LabourAllTypes`), and the
wage/ownership income split (`AutomationOwnership`) — but
no landed stage assembles one age-indexed household that is
young, then at peak earnings, then retired. This stage does
that assembly: three ages (young, peak, retired) over
general age-indexed wealth and ownership-share paths.
stage integrated in v2.32 only; integrated in v2.32, not compiled locally.

## Model

`LifecycleHousehold`: young/peak wages and hours, retirement
`pension`, `grossReturn` on carried wealth (1 is
interest-free storage; the dividend is the return to
ownership), `discount` and `leisureWeight` for the cited
saving/hours rules, `ownershipShare`, `revenue` and
`wageShare`, `consumptionFloor`, `initialWealth`,
`capitalValue`. Dividend `(1 - wageShare) * ownershipShare
* revenue` at every age; labour income young/peak then
exactly zero; pension in retirement. Wealth path
`wealth (t+1) = grossReturn * (wealth t + income t -
consumption t)`; share path rises by net saving over
capital value.

## Results

- `income_decomposition`: income by age (labour + pension +
  dividend), retirement labour income zero, assetless
  household gets no dividend, peak-above-young income iff
  peak labour income above young (dividend cancels).
- `budget_identity`: wealth recursion, saving definition,
  nonnegative next wealth iff consumption ≤ resources,
  exact three-age unrolling.
- `wealth_hump`: derived, not assumed — gross return ≥ 1
  and positive net saving young and at peak give wealth
  strictly rising into retirement; retirement consumption
  above income plus return-adjusted draw gives a strict
  fall. Wealth peaks at retirement under those conditions.
- `retirement_adequacy`: floor consumption debt-free iff
  floor ≤ retirement resources (accumulated wealth +
  pension + dividend), exact.
- `ownership_accumulation`: share path telescopes to
  initial share + cumulative net saving / capital value;
  share rises at an age iff net saving positive; target
  share iff exact cumulative-saving requirement.
- `consumption_smoothing`: at gross return 1, smoothed
  consumption (lifetime resources / 3) exactly exhausts
  the budget, ending at zero wealth.
- `labour_lifecycle`: hours in `[0, 1)` give labour income
  in `[0, full-time wage]`, retirement labour zero,
  replacement rate < 1 iff pension < peak labour income.
- `dividend_sustains_retirement`: retirement income reaches
  the floor iff dividend covers the floor–pension gap, i.e.
  exactly an ownership-share threshold
  `(floor - pension) / ((1 - wageShare) * revenue)`.
- `cited_household_legs_beside_headline`: `WorkerSaving.saves_iff /
  borrowing_needed / constant_saves_iff`,
  `CRRAOverlapSaving.saving_closed / srate_log /
  srate_strictMono / srate_strictAnti`,
  `HouseholdPlan.lopt_intra`, `LabourAllTypes.lopt_mem`,
  `AutomationOwnership.income_total / assetless_income /
  income_floor`, cited whole with named arguments.

## NEGATIVE

- `dilution_NEGATIVE`: positive saving does not guarantee
  ownership accumulation. Share after saving against
  capital growth is below the initial share iff saving <
  `ownershipShare * growth` — including at strictly
  positive saving. Saving ≠ ownership accumulation when
  capital grows faster.
- `borrowing_constraint_NEGATIVE`: smoothing need not be
  feasible. Smoothed consumption above young resources ⇒
  every no-borrowing young consumption falls strictly
  short, although lifetime resources exactly fund
  smoothing. Same for any floor above young resources.
  Timing, not lifetime poverty.
- `retirement_shortfall_NEGATIVE`: lifecycle saving need
  not fund retirement at the floor. Floor above retirement
  resources ⇒ consumption at/above floor ends in strict
  debt, debt-free consumption is strictly below floor.

## Witness (concrete)

Young wage 4 at hours 1/2, peak wage 6 at hours 3/4,
pension 1, gross return 1, discount 9/10, leisure weight 1,
ownership share 1/4, revenue 8, wage share 1/2, floor
13/4, initial wealth 0, capital value 10; consumption
2, 4, 9/2. Dividend 1, incomes 3, 11/2, 2, lifetime
resources 21/2, smoothed consumption 7/2 above young
resources 3 (floor 13/4 also above), wealth path
0, 1, 5/2, 0 (hump peaking at retirement), net saving 1
and 3/2, share 7/20 after youth and 1/2 after peak,
replacement rate 2/9, retirement resources 9/2 clearing
the floor but below 5, pension + dividend 2 below the
floor with accumulated wealth covering the gap, dividend
threshold share 9/16 above the actual 1/4, dilution:
saving 1 < 5/2 at capital growth 10 moves share 1/4 →
7/40. `witness_concrete` exhibits all of it, including
the headline hypotheses at these numbers.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Wage/hours profile, pension | Age income decomposition |
| Gross return, discount, leisure weight | Budget identities, unrolling |
| Ownership share, revenue, wage share | Wealth hump under stated conditions |
| Consumption floor, initial wealth | Exact retirement-adequacy inequality |
| Capital value, three-age timing | Ownership telescoping, target-share requirement |
| Consumption path where evaluated | Smoothing budget at gross return 1 |
| Landed saving/CRRA/hours/incidence statements | Replacement rate; dividend threshold share; all three NEGATIVEs |

## Built on / not claimed

Built on `WorkerSaving`, `CRRAOverlapSaving`,
`HouseholdPlan`, `LabourAllTypes`, `AutomationOwnership`
(all landed, grep-verified in `formal/`), cited as proved
there. Not claimed: consumption/hours optimised jointly
inside this lifecycle (landed rules cited, not solved over
the three ages); overlapping cohorts funding the capital
value/revenue taken as given; mortality, bequests,
household formation, health/care costs; equilibrium wage,
pension or revenue determination; that three ages or the
supplied profile describe any real household; that
smoothing is optimal (budget-exact, and shown sometimes
infeasible); any empirical number.

CI risk: stage is integrated, integrated in v2.32; no local
oleans, so the integration build and axiom harvest are the
first full compiler check. Main risks: definitional
unfolding of the recursive `wealthPath` / `sharePath`
(`rfl` and `show` steps, witness `norm_num` over the
recursions), the cited-bundle restatements in
`cited_household_legs_beside_headline` matching their sources exactly
(especially `HouseholdPlan.Intra` with
`LabourAllTypes.lopt`, and section-implicit parameters
supplied by named argument), `nonneg_of_mul_nonneg_left`
and `div_lt_iff₀` / `le_div_iff₀` spellings, and
`Finset.sum_range_succ` in the share telescoping.

Fix note. New `lifecycle_headline` joins budget, smoothing, dividend, labour and ownership legs. `headline_witness` applies it. `headline_NEGATIVE` drops gross return one. Status stays PARTIAL. OPEN: joint hours and saving choice. Pair already present on re-check (2026-12-21 backfill): no formal change this round, note only. Corrected count: 4 NEGATIVE theorems in total (3 stage NEGATIVEs above plus `headline_NEGATIVE`); 32 declarations, each with a qualified `#print axioms`. Not compiled locally this round; no compile claim — CI verdict is the parent's to obtain. Label remains PARTIAL, not upgraded.
Composition OPEN: `cited_household_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
