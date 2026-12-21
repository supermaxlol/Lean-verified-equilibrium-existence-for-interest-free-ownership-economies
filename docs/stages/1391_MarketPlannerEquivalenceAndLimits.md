# Stage 1391: Market–planner equivalence and its limits

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 15
(1387–1391), Stage 1391, milestone capstone: when
decentralised markets reproduce efficient allocations and
when institutional constraints prevent that. Landed base:
supporting prices from separation of a convex open
aggregate better set (`SecondWelfare`, Stage 237),
efficient allocations as ownership divisions under
homothetic utility (`EfficientIsOwnership`, Stage 268) —
both grep-verified in `formal/`, cited whole in
`cited_welfare_legs`. stage integrated in v2.32 only; integrated in v2.32,
Neighbouring stages 1387–1390
prose-cited only, not imported.

## Model

General layer: finite households ι, finite goods S,
utilities u, feasible set F, planner weights w; prices p,
endowments ω, allocation x, `value p z = ∑ s, p s * z s`;
Pareto domination/efficiency defined directly. Restricted
layer: `PlannerMarket` — benefit intercept a, cost
intercept c, externality e, wedge τ, price cap, total
output, incomes, planner consumption, transfer cap.
Planner quantity (a−c−e)/2, market quantity (a−c−τ)/2,
buyer price (a+c+τ)/2, seller price (a+c−τ)/2, welfare
loss = planner social welfare − market social welfare.
Third layer: fixed-cost welfare/profit with shutdown at 0.

## Results

- `weighted_planner_pareto`: positive-weight planner
  optimum over any feasible set is Pareto efficient.
- `first_welfare`: non-negative prices + budget
  feasibility + weakly preferred bundles cost ≥ endowment
  value + strictly preferred cost > endowment value ⇒ no
  aggregate-feasible rival Pareto dominates; total values
  bounded as stated.
- `second_welfare_decentralisation`: price support
  (strictly preferred costs more than the allocation)
  ⇒ budget-exact optimality at incomes = allocation
  value; transfers vs endowment values sum to 0 under
  exact aggregate feasibility.
- `planner_market_equivalence`: buyer−seller price = τ;
  demand/supply equations at market quantity;
  market−planner quantity = (e−τ)/2, equal iff τ=e;
  social welfare gap to planner quantity is exactly
  (q−q*)²; welfare loss = (e−τ)²/4, zero iff τ=e,
  positive otherwise.
- `externality_and_pigou`: e>0, τ=0 ⇒ overproduction
  e/2, loss e²/4; τ=e restores planner quantity, loss 0;
  τ>e underproduces (τ−e)/2. Sign of quantity error =
  sign of e−τ, both directions iff.
- `wedge_comparative_statics`: larger wedge ⇒ quantity
  down, buyer price up, seller price down, each by half
  the wedge change; loss symmetric around τ=e
  (over/under-correction by d both lose d²/4).
- `transfer_implementation`: second household's required
  transfer = −first's under exhaustion; implementable
  iff exhaustion + |required transfer| ≤ cap; zero cap
  iff planner consumption already equals income.
- `price_cap_limit`: demand−supply at cap = a+c−2·cap,
  positive iff cap < (a+c)/2, zero iff equal; binding
  cap ⇒ strict shortage, traded side is supply.
- `market_planner_equivalence_and_limits` (headline):
  planner Pareto + first/second welfare directions +
  equivalence iff τ=e with quadratic loss + transfer
  boundary + price-cap shortage.

## NEGATIVE

- `unpriced_externality_NEGATIVE`: every e>0, τ=0 market
  overproduces with positive loss; universals
  market=planner quantity and loss=0 both false
  (witness 4 vs 3, loss 1).
- `transfer_cap_NEGATIVE`: witness planner allocation
  exhausts output/incomes yet required transfer 3 > cap
  1, not implementable; exhaustion ⇏ implementability
  under any cap. Supported efficiency does not remove
  the redistribution requirement.
- `fixed_cost_no_support_NEGATIVE`: planner optimum
  q=2, welfare 1 > shutdown 0, all q welfare ≤1; no
  price induces demand 2 (forces p=2) with non-negative
  firm profit (profit −1 there). Non-convexity breaks
  linear price support itself.

## Witness (concrete)

a=10, c=2, e=2, τ=0, cap price 5, total 12, incomes
4/8, planner 7/5, transfer cap 1. Planner q=3, market
q=4, error 1, loss 1, buyer=seller price 6, social
welfare 9 vs 8, private surplus 16, demand at cap 5,
supply 3, shortage 2, required transfer 3, not
implementable. Pigouvian τ=2: q=3=planner, loss 0,
buyer 7, seller 5, wedge gap 2. Undistorted e=τ=0:
q=4 both, loss 0, prices 6, required transfer 0,
implementable at zero cap, demand=supply=4 at cap 6.
Fixed cost: welfare(2)=1, welfare(0)=0, profit(2,2)=−1.
35 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Utilities, feasible set, planner weights | Pareto efficiency of positive-weight optimum |
| Prices, endowments, preferred-bundle cost conditions | First/second welfare directions, transfer balance |
| a, c, externality e, wedge τ | Quantity error, Pigouvian restoration, loss (e−τ)²/4 |
| Price cap | Shortage a+c−2·cap and binding boundary |
| Total output, incomes, planner consumption, transfer cap | Implementation boundary, budget-balanced transfers |
| Fixed-cost numbers | Optimum q=2, no supporting price |
| Landed separation/ownership legs | Cited legs whole |

## Built on / not claimed / honest gaps

Built on `SecondWelfare` (237), `EfficientIsOwnership`
(268), cited as proved there. Not claimed / gaps: market
efficiency without the stated cost conditions
(NEGATIVEs); implementability without named transfers;
Pigouvian wedge as policy advice; deriving cost
conditions from continuity/convexity/local
non-satiation; production sets and firm ownership in the
general layer; incomplete markets; asymmetric
information wedges (1389); market-power markups; public
goods (1397); dynamic path equivalence; support
non-negativity/transfer construction from separation
inside this module; join to landed GE; no real-economy
numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check with
landed imports. Local Mathlib-only stripped-copy check
(landed imports and `cited_welfare_legs` removed for
that check only) was attempted but not completed:
shared-host CPU contention from parallel stage compiles
starved it (a Mathlib-only test file timed out at 300s
with ~17s CPU), so no compile verdict and no compile
claim for the module as written.
Main risks: `Finset.sum_comm`/`Finset.mul_sum` value-swap
in both welfare directions; `Finset.sum_lt_sum` witness
form; `pow_eq_zero_iff`/`sq_pos_of_ne_zero` names in
loss sign; `abs_nonpos_iff` in zero-cap case; `norm_num`
on negated `Implementable`; cited restatements matching
sources exactly (implicit ι/S and `Nonempty S` in
`efficient_is_ownership`, named-argument forms);
import weight of `EfficientIsOwnership`.
Audit: 1043 lines, 36 declarations, 36 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `market_planner_equivalence_and_limits` to two households, one good, unit price and `pigouMarket`. `headline_NEGATIVE` drops supporting prices. Changed statement: `second_welfare_decentralisation` loses its trivial value at most itself leg. Status stays PARTIAL. OPEN: supporting prices from convexity and nonsatiation in this module.
## Priority 4 composition update

The headline now derives a nonzero aggregate supporting price
in its proof by applying Stage 237
`SecondWelfare.supporting_prices_of_separation` to a convex
open aggregate better set not containing the aggregate
allocation. The trivial leg `value p (x i) <= value p (x i)`
was removed from `second_welfare_decentralisation`.
Per-household support at non-negative prices remains supplied;
deriving it from the aggregate separation price is OPEN.
`cited_welfare_legs` remains beside the headline, and joining
its ownership-division leg to the headline allocation is OPEN.
Label remains PARTIAL.

Backfill check (1390–1394 round): `headline_witness`
(applies `market_planner_equivalence_and_limits` by
name) and `headline_NEGATIVE` (drops the supporting
price hypothesis) already present; no formal change
this round. Label remains PARTIAL, not upgraded.
Audit count corrected above. Not compiled in this
round; no compile claim.
