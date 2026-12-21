# Stage 1323: Viability and domain bounds

File: [`formal/ViabilityAndDomainBounds.lean`](../../formal/ViabilityAndDomainBounds.lean) (31 audited declarations, matching 31 `#print axioms` lines; imports `ComputeProjectViabilityPath`, `ComputeSystemViability`, `ComputeEquilibriumViability`, `ViabilityForever`, `DynamicComputeEquilibriumState`, `ESCBookBudgetDynamics`). Label: **PARTIAL**, aligned with the formal header; not upgraded. The witness/NEGATIVE pair was already present, so no formal change was made in this backfill round; not compiled in this round and no CI verdict in evidence.

**Status: PARTIAL.** Milestone 2 of the closure programme
(1322--1326). Stages 1156, 1204, 1246 and 1275 characterised
viability cumulatively on supplied paths and budgets; no stage
read the bounds off the transition rules of one state. This
stage does that reading: positivity, capacity, cash, reserve
and solvency bounds derived from the Stage 1237 stock
transitions and the Stage 1252 dated-stock transition, with
each bound's exact hypothesis named. Not compiled in this backfill round; no CI verdict in evidence for this note alignment.

## The canonical-path interface

Stage 1317 is a draft and is not imported (nor is Stage 1322).
The canonical state enters through a named interface hypothesis,
`ViabilityAndDomainBounds.CanonicalPath par`: scalar readings
(goods stock, compute capacity, cash, reserve earmarking,
escrow, receivables), investment, net flow, earmarking/draw and
escrow in/out paths, the dated budget and the clearing
predicate, bound by exactly the transition equations the landed
rules imply -- Stage 1237 `StepWith` stock equations at
depreciation `par.δ` and total outflow `outflowRate par`, Stage
1252 `stepStocks` equations for the dated stocks, and the
budget cash/reserve/net identifications. Every structure field
carries its own type on its own line. Register, claims and date
are absent: no bound reads them and their successors are
unpinned.

`canonicalPath_of_steps` constructs the interface from landed
objects: an endogenous-state path stepping by `StepWith` and
`stepStocks` with budget identified as Stage 1252 `budgetOf`
is a canonical path, budget cash/reserve equal to the dated
stocks by `budgetOf_cash_reserve`, cited. The interface is
therefore the projection of the canonical transition onto the
quantities viability reads, not an invented dynamics.
`RateBounds` / `rateBounds_of_paramsValid` extract the rate
ranges from Stage 1237 `ParamsValid`.

## Bounds derived from the transitions

- `stock_path_bounds`, `flow_path_eq`: the two inductions --
  depreciating stock with dated investment; stock moving by a
  dated flow.
- `step_bounds`: one transition, exact bounds. Successor
  positivity, undepreciated-stock lower bound and
  stock-plus-investment upper bound for both stocks; and exact
  criteria: capacity floor iff investment covers floor less
  undepreciated capacity; solvency iff net flow covers cash;
  reserve inside cash iff earmarking less draws less net flow
  fits free cash; reserve/escrow non-negative iff draws/outflows
  are covered.
- `path_bounds`: positivity at every date, geometric decay
  lower bounds `(1 - δ) ^ t * K 0` and
  `(1 - outflowRate par) ^ t * Kc 0`, cumulative-investment
  upper bounds, both stocks. No domain cap is asserted.
- `cash_reserve_formulas`, `solvency_reserve_iff_cumulative`,
  `escrow_receivables_bounds`: dated stocks are opening stock
  plus cumulative flow; solvency plus reserve integrity to a
  horizon are exactly cumulative net flow against opening cash
  and cumulative earmarking-less-net-flow against opening free
  cash (the reserve-gap bound); escrow criterion and
  receivables monotonicity under non-negative unrecognised
  share. Escrow never enters a cash bound.

## Viability on the canonical path

- `ViableBounds`, `viableBounds_iff_viable`: clearing, capacity
  floor, solvency, reserve inside cash, in canonical readings,
  is Stage 1156 `Viable` at the path's own budget, capacity and
  investment paths, constant component rates and clearing
  predicate.
- `supplied_path_bounds_iff_cumulative` (headline; the supplied path is in the name): exactly clearing
  plus three cumulative bounds -- replacement shortfall against
  capacity slack (Stage 1156 `viable_iff_cumulative`, cited),
  net flow against opening cash, reserve gap against opening
  free cash.
- `ViableBoundsForever`, `viableBoundsForever_iff_cumulative`:
  the all-dates form. `opening_cash_exact_forever`: forever
  solvency iff prefix deficits of net flow are bounded and
  Stage 1275 `prefixDeficit` fits opening cash
  (`reserve_criterion`, cited) -- opening cash priced separately
  from the reserve earmarking inside it.
- `governance_cost_bound`: dated governance cost on maintenance
  preserves viability iff cumulative cost fits Stage 1246
  `viabilitySlack` at every date (Stage 1246, cited).
  `system_cash_reserve_bounds`: Stage 1204 aggregate cash and
  reserve bounds, shared reserve counted once.
  `equilibrium_viability_bounds`: cumulative bounds on a Stage
  1244 equilibrium path (Stage 1246, cited).
  `replacement_funded_bounds`: viability forces cumulative
  replacement paid for, finance-in explicit (Stage 1156, cited).
  `failure_date_bounds`: first failure date, binding constraint
  named in canonical readings (Stage 1156 `failure_date`,
  cited).

## Witness

`witnessPar` (depreciation `1 / 2`, outflow `1 / 4`),
`witnessBudget` (receipts `4`, four cost lines of `1`, net flow
zero, cash `5`, reserve `2`), `witnessPath` (goods `2` and
capacity `4` held by investment `1` exactly replacing
depreciation and outflow, cash `5`, reserve `2`, escrow
`3 / 2`, receivables `1`, clearing everywhere) with
`witness_viableBounds_and_values`: rate bounds, opening
positivity and non-negative investment proved, viable forever
at floor `3` strictly inside capacity, values non-degenerate
at every date, path bounds instantiated. No headline hypothesis
is vacuous.

## NEGATIVE

- `negative_positivity_not_bounds`: transitions plus positivity
  plus initial floor/solvency/reserve integrity imply none of
  the successor bounds. One explicit step (outflow `1 / 4`, all
  signs satisfied) breaks all three: zero investment decays
  capacity `4` to `3` below floor `7 / 2`; net flow `-6` takes
  cash `5` to `-1`; earmarking `1` takes reserve `2` to `3`,
  outside cash. No feasible or admissible path is forced viable
  by the transitions; each bound needs its named hypothesis.
- `negative_no_uniform_cap`: above any cap, non-negative
  investment, net flow and earmarking break cap, solvency and
  reserve integrity at one step from fixed opening stocks.
  Upper bounds are cumulative-investment bounds, not domain
  caps.
- `finite_reserve_negative_bounds`: permanently positive net
  upkeep defeats viability at a finite horizon from any opening
  cash, explicit bound pricing both legs (Stage 1156
  `finite_reserve_negative_upkeep`, cited on the canonical
  path).

## Built on / supplied / not claimed

Built on Stage 1156 (`Viable`, `viable_iff_cumulative`,
`replacement_funded_of_viable`, `failure_date`,
`finite_reserve_negative_upkeep`, `netUpkeep`), Stage 1204
(`SystemViable`, `system_viable_iff_cumulative`), Stage 1246
(`viabilitySlack`, `governanceBudget`,
`governance_decision_preserves_viability`,
`viable_iff_cumulative_of_supplied_equilibrium`), Stage 1275
(`prefixDeficit`, `reserve_criterion`), Stage 1237
(`ComputeEquilibriumParams`, `ParamsValid`, `outflowRate`,
`Selection`, `StepWith`), Stage 1252 (`EndogenousState`,
`DatedStocks`, `ClearingQuantities`, `stepStocks`,
`stocksPath`, `budgetOf`, `budgetLinesOf`, `netOf`,
`budgetOf_cash_reserve`), Stage 1149 `Budget`, Stage 1150
`shortfall`/`required` through Stage 1156 -- signatures
grep-verified against source, named arguments supplied for
section-implicit parameters. Imports are landed originals only:
`ComputeProjectViabilityPath`, `ComputeSystemViability`,
`ComputeEquilibriumViability`, `ViabilityForever`,
`DynamicComputeEquilibriumState`, `ESCBookBudgetDynamics`.
Stages 1317 and 1322 are drafts and are not imported.

Supplied: the path (or, in `canonicalPath_of_steps`, the
endogenous-state path, selections, recognition fractions,
clearing quantities, budget identification and clearing
predicate), the capacity floor, governance cost path, shared
reserve, and every sign hypothesis `step_bounds` names --
investment, net flow and earmarking are not chosen or derived.
Derived: exact one-step criteria, positivity, geometric lower
and cumulative-investment upper bounds, stock formulas,
cumulative viability characterisation at finite and infinite
horizon, exact opening-cash criterion, governance/system/
equilibrium/replacement-funding/failure-date bounds, and the
three NEGATIVEs.

Not claimed / open: successor closure of the admissible or
viable domain (Stage 1324, the core gap -- successor adequacy,
labour consistency and regime persistence unproved); register
and claims successors (unpinned in Stage 1317, unread here);
correspondence regularity (Stage 1325); existence from the
characterised domain rather than a supplied good set (Stage
1326); floors derived from primitives; endogenous investment,
finance-in or earmarking choice; stochastic or almost-sure
viability; welfare ranking; any number about a real economy.
Manifest, lakefile and axiom-log entries follow CI
confirmation.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `viableBoundsForever_iff_cumulative_witness` applies `viableBoundsForever_iff_cumulative` by name at the concrete path (capacity `4`, cash `5`, floor `3`). Flag: this is the forever form, not a direct application of the finite-horizon headline `supplied_path_bounds_iff_cumulative`; the path itself is supplied/constant, so the bounds are read off a supplied path, not derived dynamics.

NEGATIVE. Three NEGATIVE theorems are present: `finite_reserve_negative_bounds`, `negative_positivity_not_bounds` (dropping the named `step_bounds` cover hypotheses -- investment covering the floor, net flow covering cash, earmarking fitting free cash -- all three at once in one explicit step, not a single-hypothesis isolation), and `negative_no_uniform_cap`. Flag: the prose above still calls Stages 1317 and 1322 drafts; they are not imported by this module, but that description of the tree is stale.

OPEN remainder. The witness path is constant. Non-constant path bounds rest on the general theorems.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
