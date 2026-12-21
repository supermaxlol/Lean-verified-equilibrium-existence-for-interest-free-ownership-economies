# Stage 1365: End-to-end economic case study

**Label: PARTIAL.** Module:
`EndToEndEconomicCaseStudy.lean` (namespace
`EndToEndEconomicCaseStudy`). Milestone 10 (architecture and
release), row 1365 of `CLOSURE_1317_1366_MAP.md`: base is the
1186/1256/1290 worked examples and the 1290 joint witness; gap
is one economy through all subsystems with stress tests. This
stage builds that case at aggregate level. It does not join the
landed packages into one canonical economy, and does not claim
to. Draft only: integrated in v2.32, committed, not pushed.

## The position, plainly

The landed worked examples live in separate packages at richer
types: Stage 1186 carries compute capital and retained cash,
Stage 1256 a governed dated state, Stage 1290 a joint witness
whose packages remain separate instantiations. No landed tuple
realises every leg at one set of panel numbers, and this stage
does not override that record. What it adds is one explicit
aggregate economy — thirteen supplied fields — carried through
every aggregate subsystem at once: income exhaustion, goods
clearing, saving funding investment, capital reproduction,
ownership above a floor, no debt, no interest, with the
conclusions derived, the legs shown necessary, and stress
tests breaking readiness one shock at a time.

## Results

- `CaseEconomy` (thirteen data fields, each on its own line)
  and `CaseReady` (eighteen legs: positive capital, partial
  depreciation, positive output, non-negative wage bill and
  dividend pool, income exhaustion, goods clearing, saving
  funds investment, non-negative consumption and saving,
  reproduction, shares sum to one, both shares above a
  positive floor, zero debt, zero interest). `ready_iff`:
  readiness is exactly its legs.
- Derived: `dividend_eq` / `dividend_determined` (pool pinned
  by output and wages), `wage_le_output`, `investment_pos`,
  `saving_pos`, `consumption_lt_output`, `nextCapital_eq`
  (capital reproduces itself), `capital_iterate` (stationarity
  over any horizon), `household_budget` (consumption plus
  saving equals wages plus dividends),
  `dividends_exhaust_pool`, non-negative dividends, each share
  strictly below one, `floor_le_half`, `savingRate_eq`
  (replacement over output), `savingRate_pos`,
  `investment_determined` (same capital and depreciation, same
  investment and saving).
- `ready_case_field_projection_bundle` (headline): all subsystem conclusions
  simultaneously for one economy.
- NEGATIVE necessity: `income_not_exhausted_NEGATIVE`,
  `goods_not_clear_NEGATIVE`, `saving_shortfall_NEGATIVE`,
  `reproduction_fail_NEGATIVE`, `shares_not_sum_NEGATIVE`,
  `floor_breach_NEGATIVE`, `debt_positive_NEGATIVE`,
  `interest_positive_NEGATIVE`, `full_depreciation_NEGATIVE`.
- Capital boundary: `capital_declines` (NEGATIVE: below
  replacement the stock shrinks), `capital_grows`,
  `nextCapital_iff` (stationarity exactly at replacement).
- NEGATIVE stress tests on a ready case, one shock at a time:
  `output_shock_breaks_NEGATIVE`,
  `depreciation_rise_breaks_NEGATIVE`,
  `saving_cut_breaks_NEGATIVE`, `wage_rise_breaks_NEGATIVE`,
  `concentration_breaks_NEGATIVE`, `debt_breaks_NEGATIVE`.
  Each breaks a named leg; repair requires adjusting a real
  leg, not relabelling.
- `scaleEconomy` / `scale_ready`: positive rescaling preserves
  readiness; the witness numbers stand for the whole ray.
- Witness: `witnessEconomy` (capital 8, depreciation 1/2,
  output 16, wage bill 10, dividend pool 6, consumption 12,
  saving and investment 4, equal shares 1/2 above a 1/4 floor,
  no debt, no interest) discharges every leg
  (`witness_ready`), evaluates end to end (`witness_values`:
  next capital 8, dividends 3 each, saving rate 1/4,
  replacement 4), and `case_witness` applies the headline
  there with stationarity over every horizon and stress
  failures at the same numbers (non-vacuity).
- Landed panel, cited not re-derived: `landed_worked_example`
  (Stage 1186 `worked_example_wave4`: stationary capital 8,
  output 16 at its parameters — the numbers the witness is
  aligned to, capital and output only);
  `landed_funding_leg` (Stage 1186 `dynamic_leg` funding
  identity at the case numbers, named section-implicit
  arguments); `landed_no_borrowing_NEGATIVE` (Stage 1183
  boundary through Stage 1186 `no_borrowing_boundary`, holder
  type named: desired saving negative, no non-negative plan
  meets both budgets with the unconstrained Euler equality).

## Built on

Stage 1186 (`EndogenousReproducingEconomy.worked_example_wave4`,
`EndogenousReproducingEconomy.dynamic_leg`,
`EndogenousReproducingEconomy.no_borrowing_boundary`;
signatures grep-verified in
`formal/EndogenousReproducingEconomy.lean`, the only import;
`StationaryPartialDepreciationComputeGE.Kstar` / `Ystar` and
`FirmComputeInvestmentFunding.Funding` /
`NoBorrowingComputeEquilibrium.desiredSaving` named in the
cited statements). Stages 1256 and 1290 are prose context
only: their worked examples and joint witness are the panel
this case is measured against, and importing the final
capstone chain for a panel citation would bind this draft to
the heaviest dependency in the library for no derived leg. No
unintegrated draft (1291–1316 or 1317–1366) is imported.

## Assumptions supplied vs derived

| Supplied | Derived |
|---|---|
| Every field of a `CaseEconomy` record and every leg of `CaseReady` as hypothesis | Readiness is exactly its eighteen legs; headline conclusions hold simultaneously |
| Witness numbers (capital 8, output 16, and the rest), aligned to Stage 1186 on capital and output only | Witness discharges every leg; dividends 3 each, saving rate 1/4, capital stationary over any horizon |
| That aggregate fields faithfully summarise holder plans, prices and hours (not carried in the record) | Household budget, dividends exhaust pool, shares below concentration, floor at most 1/2 |
| Stage 1186 worked example, funding leg and no-borrowing boundary as landed panel | Necessity of the named legs; six stress tests break readiness; scale invariance |
| Identification of this tuple with the Stage 1184/1255 stationary tuple (not supplied, not claimed) | Capital stationarity exactly at replacement; decline below, growth above |

## Gaps and open items

- The canonical-economy join: this aggregate tuple is not
  identified with the Stage 1184/1255 stationary tuple, and
  holder-level plans, prices, hours, preferences and
  governance are not carried. Compute capital and retained
  cash are absent, so the Stage 1186 tuple is aligned on
  capital and output only.
- Stage 1256 existence and the Stage 1290 joint witness are
  context, not joined: no single landed economy realising
  every leg at panel numbers is claimed here or there.
- Stress tests are one-shock, other-fields-held: they show
  which leg breaks first, not equilibrium adjustment after a
  shock in the richer landed models.
- Compiler verification is pending integration; see Risks.

## Not claimed

That this aggregate economy is the landed stationary economy;
that prices, hours or governance clear here; empirical
validity of the numbers; generality beyond the stated legs;
that stress failures bound shocks in richer models.
Consistent with the closure map, the case and its stress
tests are closed at aggregate level and the join remains the
named gap.

## Risks

Not compiled locally (no Lean toolchain or oleans available in
this environment; the only import is the landed
`EndogenousReproducingEconomy`). CI at integration is the
integrated library build. Fix-forward spots: anonymous-constructor
flattening in `ready_iff`, `ready_case_field_projection_bundle`, `scale_ready`,
`witness_ready` and `case_witness` against the eighteen-field
`CaseReady` and the conjunctions; definitional projection
reduction in the stress tests (typed `have` lines reading legs
of structure-updated records) and in `scale_ready` (`show`
lines against `scaleEconomy` projections); `norm_num
[witnessEconomy]` closing the eighteen witness legs and
`witness_values`; higher-order inference of the constant
saving/retained/investment functions in `landed_funding_leg`
from the `Funding` hypothesis type, and beta reduction in its
`hF` argument and conclusion; beta reduction of the constant
wealth/income functions in `landed_no_borrowing_NEGATIVE`;
conjunction projection paths into `worked_example_wave4` and
`ready_case_field_projection_bundle`; `Function.iterate_succ_apply` form in
`capital_iterate`. Hygiene: no `sorry`/`admit`, no variable
named with the lambda glyph, structure fields each on their
own line, qualified `#print axioms` for every declaration
(55 declarations, 55 prints).

## Priority 1 and 3 audit

`case_witness` already applies `ready_case_field_projection_bundle` at the witness economy. The existing NEGATIVE results break one named leg of the same economy. No Lean change was needed.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill audit (1365–1369 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change: `case_witness` applies
`ready_case_field_projection_bundle` by name at
`witnessEconomy`/`witness_ready`, and the NEGATIVE legs and
stress tests (e.g. `output_shock_breaks_NEGATIVE`,
`concentration_breaks_NEGATIVE`) break one named leg of the
same economy. No separate `Witness1365` module. Count checked
against formal: 55 declarations, 55 qualified `#print axioms`
lines. Label remains PARTIAL (canonical-economy join OPEN, as
above); not upgraded. Not compiled in this round — note-only
alignment (stale headline name `end_to_end` corrected to
`ready_case_field_projection_bundle`); CI is the verdict.
