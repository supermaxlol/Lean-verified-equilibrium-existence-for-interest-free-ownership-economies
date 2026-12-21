# Stage 1252: ESCBookBudgetDynamics — dated-stock budget and book

**Status: PARTIAL.** Budget and book evolve as dated stocks
updated from clearing quantities; receipts are generated through
recognition gates with the haircut booked to receivables;
solvency is preserved by policy and proved cumulative by
induction, replacing the pre-assumed feasibility clause. Draft,
compiled in the library; CI compiles the integrated library. Manifest, lakefile
and axiom-log entries follow CI confirmation.

## Refactor decision (recorded, per design)

`EndogenousState` extends Stage 1237's `DynamicState` by
structure inheritance, so projection is `toDynamicState` and
1237/1238 statements about the parent apply verbatim. The
parent's path-valued `budget`/`book` fields are **derived
objects, not independent state**: the budget path is `budgetOf`
(initial stocks + clearing-quantity path), and
`budgetOf_cash_reserve` proves its Stage 1149 cash/reserve paths
equal the iterated dated stocks at every date — the
projection-compatibility proof. The register is a dated
serviceable slice `serviceable : J → ℝ`, not Stage 1148's
path-valued `Register` (whose fields are whole paths); the book
is the current history and dispute record, not `hist`/`state`
paths. `powers` (separation of powers) is **not** carried here;
it belongs to Stage 1253's governance state, decided once there.
Receipts identity and cumulative solvency are re-expressed in
stock form, with `budgetOf_cash_reserve` as the equivalence to
the retained path form.

## What is proved

- `GateParams` / `GateValid` / `recognitionFraction`: evidence
  quality, audit coverage, attestation coverage; `ψ` their
  product (multiplicative gates).
- `recognitionFraction_bounds`: `ψ ∈ [0, 1]`; `ψ = 1` iff every
  factor is one; any imperfect factor forces `ψ < 1`. Stage
  1218 `quality_not_truth` and Stage 1221 `quorum_not_truth`
  retained: perfect gates are neither free nor truth.
- `ClearingQuantities` / `BudgetLines` / `budgetLinesOf` /
  `netOf` / `retainedOfLines`: one date's interface quantities
  (Stages 1248–1251 generate them) and the derived Stage 1149
  lines; wages are the wage bill, receipts settled sales plus
  the priced false leg.
- `receipts_from_clearing`: receipts `= ψ * p * C +
  falseSettled`; receivables increment `= (1 - ψ) * p * C`;
  the two exhaust sales plus the false leg; at `ψ < 1`,
  positive sales, no false leg, receipts fall short of sales
  by exactly the receivables increment.
- `budget_lines_derived`: every derived budget line is the
  corresponding clearing bill, receipts in exact
  haircut-adjusted form (Stage 1243's clause restated; par form
  only at zero friction); retained residual is Stage 1173
  `retainedOf` of the derived budget; net = retained +
  finance-in − capex.
- `DatedStocks` / `EndogenousState` / `stepStocks` /
  `stocksPath` / `budgetOf`: the dated-stock state and its
  one-date update; escrow moves by its own in/out and never
  enters cash.
- `budgetOf_cash_reserve`: projection compatibility (above).
- `solvency_preserved`: reserve-first earmarking bound + draw
  bound + free-cash distribution cap + escrow coverage ⇒
  successor `0 ≤ reserve ≤ cash`, cash and escrow
  non-negative, successor cash independent of escrow stock
  (dated form of Stage 1223 `escrow_not_reserve`).
- `cumulative_solvency`: induction over iterated stocks;
  derived budget solvent through every horizon. Stage 1238's
  cumulative-solvency clause, derived not assumed.
- `financeability_from_activity_joined`: Stage B2
  `financeable_from_activity` buffer criterion; Stage 1225
  `haircut_cannot_be_waived`; at `ψ = 0`, no false leg,
  receipts are zero at any sales — unrecognised activity
  cannot fund.
- `book_update_coherence`: history appends the date's events,
  dispute record takes its successor, serviceable slice
  aggregates to successor compute capital, claims reconcile in
  aggregate at share vectors summing to one (aggregate form of
  Stage 1148 `claims_reconcile`), Stage 1237 `Coherent`
  transports to the successor projection.
- `recognition_gap_unfundable` (NEGATIVE): `ψ = 1/4`, price 8,
  quantity 1, operating bills 3, no finance-in/resale ⇒
  closing cash negative at every non-negative distribution;
  escrow of 10 held alongside changes closing cash not at
  all. ESC closure has a real boundary.
- `regressions`: `ψ = 1`, no false leg recovers Stage 1243's
  receipts clause `receipts = p * C` verbatim and receivables
  do not move; Stage B2 `esc_budget_identity` and Stage 1225
  `claims_financeable_iff` as cited legs.

## Supplied vs derived

Supplied: clearing quantities (interface for Stages
1248–1251), gate parameters (Stage 1253 wires them to
constitution fields: audit budget, attestation quorum), event
truth and dispute outcomes (metering truth open; the
false-settled leg is priced, not eliminated — Stage B1
`false_job_funds`), initial stocks, successor serviceable
slice (generation from dispatch/replacement is Stage
1250/1254 content), per-date policy bounds in the solvency
theorems (Stage B3 `distributions_only_free` is the policy
input; the cap is stated, not derived from a payout rule).

Derived: receipts, receivables increment, every budget line,
retained cash, dated stock successors, cumulative solvency,
projection compatibility with the Stage 1149 path budget.

## Not claimed

That recognition is truth; that `ψ` is derived from
constitution fields yet; that the distribution cap follows
from an optimal payout rule (Stage 1212 interface, Stage 1251
split); stochastic existence; the Stage B3 milestone / Stage
1226 assembly as formal special cases beyond the cited legs
(their supplied hypotheses are the policy inputs named above);
any number about a real economy.

## Duplication check

ESC accounting at supplied paths exists (B1–B3, 1217–1226);
dated-stock dynamics joined to clearing quantities, receipts
generated as `ψ * p * C`, and solvency-by-induction replacing
the feasibility pre-assumption do not. No landed theorem is
re-derived; B2/1225 results enter by citation with named
arguments (`b`, `lines`) where section implicits would
otherwise be unsynthesizable.

## Priority 1 and 3 fix

Witness added. `cumulative_solvency_witness` applies the solvency headline at zero stocks and zero clearing quantities. Serviceable stock is one. Status remains PARTIAL.

## Stricter audit fix

`solvency_hdraw_necessary` drops `hdraw`. Every other solvency hypothesis holds. Successor reserve is minus five. Status remains PARTIAL.

## Backfill check

Pair already present: `cumulative_solvency_witness` applies the headline by name and `solvency_hdraw_necessary` drops only `hdraw`. No formal change in this round. Corrected count: 25 axiom-printed declarations (13 theorems). Not compiled in this round; CI is the verdict. Status remains PARTIAL.
