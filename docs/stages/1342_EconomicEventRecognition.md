# Stage 1342: EconomicEventRecognition

**Status: PARTIAL.** Covered target, deepened as a
composition/citation stage: recognition content is cited from the
landed ESC work, not rebuilt. Present in `formal/` and listed as a
`lakefile.toml` root (integrated in v2.32). This backfill round
verified the existing witness+NEGATIVE pair by reading only, made
no formal change, and did not compile locally; CI (the integrated
library build) is the compile verdict.

## Coverage verdict

Per the closure map, 1342 is one of three covered targets
(1334, 1342, 1356): cite existing work, canonical-state port only.
The module's doc comment carries the full coverage audit table
(content → landed home → citation). In brief:

- Stage 1142 `ComputeEventStateContracts`: ESC contracts
  (`useContract`, `serviceContract`), `buyer_owes`,
  `operator_owes`, `nothing_unrecognised`,
  `more_recognised_more_owed`, `all_metered`,
  `recognised_job_done`, `certified_not_done` (NEGATIVE),
  `reach_consistent`.
- Stage B1 `RecognisedReceipts`: dated book, owed/settled/receipts/
  receivables, telescope and owed-increment split (landed form),
  NEGATIVEs `unrecognised_unpaid`,
  `recognised_unsettled_not_cash`, `false_job_funds`.
- Stage 1217 `ComputeEventRevenueLedger`: multi-contract ledger,
  `ledger_decomposition`, `ledger_telescope`,
  `settled_le_owed_ledger`, `ledger_budget_join`,
  `history_discipline` and `recognition_monotone_ledger` (landed
  forms), NEGATIVEs `ledger_not_cash`,
  `duplicate_event_double_counts`.
- Stage 1252 `ESCBookBudgetDynamics`: `GateParams`, `GateValid`,
  `recognitionFraction` and bounds, `receipts_from_clearing`,
  `budget_lines_derived`, `DatedStocks`/`stepStocks`, NEGATIVE
  `recognition_gap_unfundable`.

## What is new here

Only the composition and genuinely missing glue:

- `RecognitionPackage`: dated book + gate parameters + one date's
  clearing quantities + dated stocks in one object.
- `ledgerOf`: the Stage 1217 ledger derived from the book (use and
  service contracts over the book's history/records), so
  ledger-book coherence holds by construction, not by a supplied
  equality.
- Glue: `package_owed_eq`, `package_settled_eq`,
  `package_owed_count`, `package_receivables_eq` (ledger totals =
  two book legs, count form, receivables gap);
  `package_successor_coherence` (successor stocks against the book
  at the same date); `package_par_boundary` and
  `negative_imperfect_gates_shortfall` (derived boundaries).
- Headline `economic_event_recognition`: one package, one date, one
  hypothesis record joining contract, ledger, book and gate legs.
- Explicit non-vacuity witness (below).

## Supplied vs derived

| Supplied (not derived here) | Derived / cited |
|---|---|
| Metering history and dispute-record path (admission, dispute, settlement outcomes) | Owed/settled/receipts/receivables from the book (B1, cited) |
| Contract price and penalty; buyer/operator distinctness | Ledger owed/settled = book legs; count form; receivables gap (glue, new) |
| Gate parameters and `GateValid` | Fraction in `[0,1]`, `= 1` iff perfect gates (1252, cited) |
| Clearing quantities incl. priced `falseSettled` leg | Receipts split, budget lines, par boundary, shortfall NEGATIVE |
| Dated stocks; stock-book coherence at the date | Successor history/dispute coherence (glue, new) |
| Dispute-record reachability; history `WF` | Settled ≤ final ≤ recognised; decomposition; telescope (1217, cited) |
| Buyer solvency (settlement read from paid set) | Net ledger receipts = book receipts (1217, cited) |
| Honesty bound for attesters, where invoked | Recognised job was done, conditional on that bound (1142, cited) |

## NEGATIVEs

`negative_certified_not_done` and `negative_false_job_funds`
(certified/paid is not true), `negative_unrecognised_unpaid`,
`negative_recognised_unsettled_not_cash`,
`negative_ledger_not_cash`, `negative_duplicate_event`
(identifier discipline is a real hypothesis),
`negative_recognition_gap` (unfundable gap, escrow no rescue),
`negative_imperfect_gates_shortfall` (derived: imperfect gates
cannot yield par receipts).

## Witness

`witnessPackage` over `Fin 2` parties / `Fin 1` register: buyer
`0`, operator `1`, price `5`, penalty `2`; history one finished
job (id `0`) and one outage (id `1`); record recognised `{0,1}`,
final `{0}`, paid `{0}` (reachability proved by explicit steps in
`witness_reach`); gates quality `1/2`, audit `1`, attest `1`;
clearing price `8`, quantity `2`, no false leg; coherent stocks.
All headline hypotheses hold at date `0`; owed `7`, settled `5`,
receivables `2`, fraction `1/2`, recognised receipts `8` on sales
`16`.

## Supplied remainders / open gap

- Canonical-state port: the package is not yet a projection of the
  Stage 1317 canonical economic state.
- No identification of gate-fraction receipts with same-date
  ledger receipts; that is a supplied interface for integrated
  settlement (1346), not a consequence of recognition alone.
- Gates are not derived from any constitution (1253 territory);
  evidence quality/audit (1343) and contract formation from
  recognised states (1344) are later stages.

## Not claimed

Recognised events occurred; recognised receipts equal true
receipts or sales; metering is honest; the package is the
canonical state.

## CI risks (integrated library build)

- `package_net_receipts`: relies on definitional unfolding of
  `ledgerOf` to match `ledger_budget_join`'s constructed ledger.
- `package_owed_eq`/`package_settled_eq`: `simpa` over the
  two-contract map-sum from `ledger_decomposition`.
- `package_par_boundary`: `mul_right_cancel₀` name/argument order.
- Witness: `simp` evaluation of `countP` over the concrete history
  with Finset membership; `decide` for history nodup and party
  distinctness; record-update definitional equalities in
  `witness_reach` (insert/singleton), with the insert-commutation
  step made explicit.
- Section-implicit citations carry named arguments (`P`, `K`, `J`,
  `A`, `adm`/`upholds`/`closed`, gate/record implicits); a landed
  signature drift would surface here first.
- Imports `ComputeEventRevenueLedger` and `ESCBookBudgetDynamics`
  pull a large transitive cone; build time, not correctness, is
  the risk there.

## Counts

968 lines; 40 declarations (2 structures, 7 defs, 31 theorems);
40 namespace-qualified `#print axioms`, one per declaration;
8 `negative_*` theorems. No `sorry`/`admit` by text search.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `economic_event_recognition_witness` applies the headline at the concrete package. Owed is `7`. Settled is `5`.

NEGATIVE. Eight named negatives cover certification, false jobs, recognition, settlement, duplication, gaps, and gates.

OPEN remainder. Recognition hypotheses remain supplied as a package.
