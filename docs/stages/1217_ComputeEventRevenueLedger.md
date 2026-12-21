# Stage 1217: ComputeEventRevenueLedger — many contracts, one dated ledger

**Status: PARTIAL.** Accounting given supplied contract list, dated
histories and dispute states. Integrated in v2.31, compiled in the library; CI compiles the integrated library. This stage opens Wave 8 (ESC events to financeable cash flows)
and is the accounting spine Stages 1218–1226 price and gate. No release
gate follows it; the next gate is v2.35 after Stage 1236.

## What is proved

Stage B1 dated one book: one buyer, one operator, two contracts. This
stage generalises to a `RevenueLedger` over many contracts, buyers and
operators sharing one event history and one dispute record
(`DisputeFinality.St`) per date. Recognised, settled and cash remain
three different stocks: `owedAt` reads the recognised set, `settledAt`
reads the paid set, and only the increment of `settledAt`
(`ledgerReceipts`) is cash. Signed outage/penalty legs are contracts
with payer and payee swapped, as in B1; a named party's net position is
a fibre of the book (`netReceipts`: `right` fibre less `duty` fibre),
not a new primitive.

- `ledger_decomposition`: owed and settled totals are the sum over
  contracts of per-contract triggered totals; payee fibres and payer
  fibres of the recognised book both exhaust the owed total
  (`RightsObligations.total_fiber`, `duty_eq_right`). Aggregate
  recognised revenue equals aggregate recognised duty — the ledger
  creates no net claim.
- `ledger_telescope`: cumulative receipts over a horizon equal the
  change in the settled stock; at every date the owed increment splits
  into receipts plus the change in receivables, no other term
  (multi-contract `receipts_telescope` / `owed_increment_eq`).
- `settled_le_owed_ledger`: at a reachable dispute record, settled ≤
  final ≤ recognised (`EventEconomy.institutional_consistent`);
  receivables are exactly the recognised-unsettled gap, the cast of a
  natural-number difference, hence non-negative.
- `ledger_budget_join`: substituting `ledgerReceipts` for the receipts
  line of a Stage 1149 `Budget` gives the dated cash identity with
  ledger receipts in place of B2's single-book receipts; owed-but-
  unsettled amounts do not appear among the inflows. Regression: the
  two-contract `useContract`/`serviceContract` ledger of a B1
  `DatedBook` recovers B1 `receipts` as the operator's net fibre and
  B1 `receivables` as the operator's net recognised-unsettled fibre.
- `history_discipline`: under `EventHistory.WF`, each settled
  obligation traces to a contract and a unique event
  (`RightsObligations.book_source`, `EventHistory.id_determines`);
  appended events are dated no earlier than existing ones
  (`wf_time_mono`); appending unpaid-identifier events leaves the
  settled stock unchanged — append-only in its settled stock.
- `recognition_monotone_ledger`: enlarging the recognised set weakly
  raises owed in aggregate (`EventEconomy.payable_mono`) and contract
  by contract; reversal before payment (erasing one identifier from
  the recognised set) weakly lowers owed and leaves settled unchanged.
- `ledger_not_cash` (NEGATIVE): empty paid set at every date ⇒ settled
  stock `0` and receipts exactly `0` at every date, however positive
  recognised revenue and receivables; nothing ever recognised plus
  reachability ⇒ paid set empty ⇒ receipts `0`. A full ledger funds
  nothing until settlement moves.
- `duplicate_event_double_counts` (NEGATIVE): without `WF` identifier
  uniqueness, the same triggering event listed twice is owed twice
  (triggered-total and payable forms), and `[e, e]` is not
  well-formed. Whoever controls identifier assignment controls
  recognised revenue at the margin.

## Supplied vs derived

Supplied: contract list, dated histories, dispute states, prices and
penalties inside contracts, buyer solvency (the payer pays what
settles). Derived: owed, settled, receivables, dated receipts,
decomposition, telescoping, ordering, budget join, monotonicity,
regressions.

## Corrections to the design

- The design's regression "the two-contract ledger recovers B1
  `receipts`/`receivables` exactly" is not literal for the gross
  ledger: `ledgerReceipts` sums both legs, B1 `receipts` nets them.
  Stated exactly as the operator's net fibre (`netReceipts` and the
  net receivables fibre), which is the design's own fibre instruction;
  this needs `buyer ≠ op`, now an explicit hypothesis.
- `finalAt` is not a separate definition; the final stock appears as
  `EventEconomy.payable … (L.state t).fin` inside
  `settled_le_owed_ledger`.
- Declaration count is 14 (1 structure, 5 definitions, 8 theorems)
  against the design's 10–12, because `netReceipts` is a named
  definition rather than an inline fibre expression.

## Not claimed

Admission and dispute dynamics (1218/1219), buyer solvency, that
histories are complete or truthful, that recognition tracks work done
(a recognised false job enters `owedAt` exactly as a real one; B1
`false_job_funds`), or any number about a real economy. Manifest,
lakefile root and axiom-log entries follow CI confirmation.


## Backfill witness/NEGATIVE (not compiled locally)

Check-first found no witness/NEGATIVE pair in the formal module or
this note. Added `duplicate_event_double_counts_witness` (contract
party `0` to party `1`, trigger kind `0`, amount `5`; event
identifier/time/kind `0` listed twice; headline applied by name)
and `duplicate_event_double_counts_NEGATIVE_dropping_hkind` (same
contract and event with kind `1`, dropping the named hypothesis
`hkind : e.kind = c.trigger`; duplicated listing owed `0`, not
twice `5`), with qualified `#print axioms` for both. Declaration
count corrected to 16 (14 before: 1 structure, 5 definitions,
8 theorems; +2 theorems = 10 theorems). Status remains PARTIAL;
no label upgrade. These additions were not compiled locally; CI
is the verdict.
