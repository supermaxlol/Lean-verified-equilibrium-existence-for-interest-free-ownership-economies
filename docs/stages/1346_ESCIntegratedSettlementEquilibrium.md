# Stage 1346: ESCIntegratedSettlementEquilibrium

**Status: PARTIAL.** Milestone 6 institutional release point,
deepened from the 61-line stub to a full composition stage.
Not compiled in this backfill round (no local compile run) --
CI compiles the integrated library.

## What this stage does

The closure gap was recognition → contracts → finance → ownership
→ settlement in one transition, with 1226 (ESC equilibrium), 1252
(book/budget dynamics) and 1290 (separate packages) as base. The
module builds one `SettlementPackage` carrying all five legs —
1217 contract ledger, 1252 gates, clearing quantities and dated
stocks, 1226 equilibrium bundle — plus ownership shares and the
successor serviceable stock, derives the successor stocks
(`successorOf`) and budget lines (`linesOf`), and proves the
joined accounting at one date under one supplied hypothesis
record (`SettlementHypotheses`).

Headline `esc_integrated_settlement_equilibrium`: gate bounds,
receipts three ways (equilibrium = ledger = gate share of sales),
funding identity and distribution residual in clearing terms,
settled ≤ final ≤ owed, party-fibre decomposition, owed-increment
split, successor cash in clearing terms, one-date solvency,
ownership exhaustion of distribution and successor stock,
successor history/serviceable coherence, and the par boundary
(par ledger receipts exactly at perfect gates).

Stages 1342–1345 are stages integrated in v2.32 being deepened in parallel
and are **not** composed or imported here; only landed modules
are cited. Stage 1290 is not imported either — its packages stay
separate assemblies, which is part of the honest boundary.

## Built on

- Stage 1217 `ComputeEventRevenueLedger`: `RevenueLedger`,
  `owedAt`, `settledAt`, `ledgerReceipts`, `ledgerReceivables`,
  `settled_le_owed_ledger`, `ledger_decomposition`,
  `ledger_telescope`, NEGATIVEs `ledger_not_cash`,
  `duplicate_event_double_counts`.
- Stage 1226 `ESCDerivedComputeFinanceEquilibrium`:
  `EscFinanceEquilibrium`, `IsEscEquilibrium`,
  `equilibrium_accounting`, `institutionalCost`,
  `institutional_cost_share`.
- Stage 1252 `ESCBookBudgetDynamics`: `GateParams`, `GateValid`,
  `recognitionFraction_bounds`, `ClearingQuantities`,
  `budgetLinesOf`, `DatedStocks`, `stepStocks`,
  `receipts_from_clearing`, `solvency_preserved`, NEGATIVE
  `recognition_gap_unfundable`.
- Through them Stages 1060, 1142 and B1. Imports are exactly
  `ESCDerivedComputeFinanceEquilibrium` and
  `ESCBookBudgetDynamics`.

## Supplied vs derived

| Supplied (not derived here) | Derived / cited |
|---|---|
| Ledger: contracts, history path, dispute path, reachability, `history_wf` | Settled ≤ final ≤ owed; decomposition; telescope (1217, cited) |
| Gate parameters and `GateValid` | Fraction in `[0,1]`, `=1` iff perfect gates (1252, cited) |
| Clearing quantities; false leg `=0`, positive sales (named regime) | Receipts split, budget lines, successor stocks (1252, cited/derived) |
| Dated stocks; hist/dispute coherence with ledger | Successor coherence, solvency, escrow outside cash (derived/cited) |
| Equilibrium bundle and `IsEscEquilibrium` | Funding identity, residual, cost decomposition (1226, cited) |
| Interface equalities joining the legs (quality; equilibrium and ledger receipts vs derived lines; proceeds vs finance-in; distribution/operating/replacement vs bills) | Receipts three ways; funding identity and distribution residual in clearing terms; successor cash in clearing terms (derived from interfaces) |
| Ownership shares on the simplex; successor serviceable aggregate | Shares exhaust distribution and successor stock; holder distributions non-negative (derived) |
| Solvency policy bounds (earmark, draw, free-cash cap, escrow cover) | Successor reserve/cash/escrow solvency (1252, cited) |

## NEGATIVEs

`negative_imperfect_gates` (derived: imperfect gates cannot
settle at par, shortfall = receivables accrual),
`negative_ledger_not_cash` (recognised-but-unpaid funds nothing),
`negative_duplicate_event` (identifier discipline is real),
`negative_recognition_gap` (gap unfundable, escrow no rescue),
`negative_escrow_not_cash`, `negative_shares_not_all_above_one`,
and the boundary bundle `no_complete_esc_economy_claim`.

## Witness

`witnessPackage` over `Fin 2` parties/holders, `Fin 1` register:
use contract price `5`, service contract penalty `2`; history one
finished job and one outage; record at the date recognised
`{0,1}`, final `{0}`, paid `∅`, next date paid `{0}` (reachability
by explicit steps in `witness_reach`); gates quality `1/2`, audit
and attest `1`; sales `10`; equilibrium receipts `5`, proceeds
`4`, operating `2`, replacement `2`, distribution `1`,
institutional cost `4`, subscriptions `6`; half shares; successor
stock `4`. Every `SettlementHypotheses` field holds at date `0`;
owed `7`, settled `0 → 5`, ledger receipts `5`, receivables `7`,
successor cash `14`, successor receivables `12`, distributions
sum to `1`, claims to `4`, receipts strictly below sales.

## Open gaps (named, not hidden)

- The interface equalities are supplied. Deriving them — above
  all ledger receipts from gate receipts, the interface 1342
  leaves open — is the main remainder.
- Contract formation from recognised states (1344) and dispute
  resolution into the paid set inside the transition (1345) are
  not composed; the paid set moves by supplied record path.
- Gates are not derived from a constitution; shares are not
  derived from household choices or voting.
- Stocks receivables accrual and the ledger receivables gap are
  distinct stocks here and are not identified.
- Canonical-state port: not yet a projection of the Stage 1317
  canonical state. One transition only; no iteration to a path,
  no existence from primitives.

## Not claimed

No complete ESC economy: recognised events occurred, metering is
honest, gates are constitutionally set, shares are optimal, the
interfaces hold in any actual economy, separate packages (1290,
1342–1345) are one integrated economy, or this is the canonical
state.

## CI risks (integrated library build)

- `witness_owed`/`witness_settled0`/`witness_settled1`: `simp`
  evaluation of the two-contract map-sum via `buyer_owes` /
  `operator_owes` and `countP` over the concrete history with
  Finset membership and the `if s = 0` record path.
- `package_successor_cash` and witness `hnet`: `simp only` /
  `norm_num` unfolding of `netOf`/`linesOf`/`budgetLinesOf`
  structure projections before `ring`.
- Witness hypothesis fields discharged by
  `norm_num [witnessPackage]` (gate validity, equilibrium
  identity, policy bounds) and `Fin.sum_univ_two` for shares.
- Definitional `show` steps for successor cash/receivables and
  `rfl` interface fields at the witness.
- Section-implicit citations carry named arguments (`P`, `K`,
  `J`, `adm`/`upholds`/`closed`); landed signature drift would
  surface here first. Imports pull a large transitive cone;
  build time, not correctness, is the risk there.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `esc_integrated_settlement_equilibrium_witness` applies the headline at the concrete package. Ledger receipts are `5`. Owed is `7`.

NEGATIVE. Six named negatives cover gates, ledger cash, duplication, gaps, escrow, and shares.

OPEN remainder. Settlement hypotheses remain supplied. No complete economy claim is made.

## Backfill audit (2026-12-21)

Label PARTIAL, aligned with the formal header; not upgraded. Pair already
present, so no Lean change:
`esc_integrated_settlement_equilibrium_witness` applies
`esc_integrated_settlement_equilibrium` by name at `witnessPackage`, and
the six `negative_*` theorems plus `no_complete_esc_economy_claim` are
same-package NEGATIVE boundaries. Count verified: 1004 lines,
42 declarations, 42 qualified `#print axioms` lines. Not compiled in
this round. Stale header wording corrected above ("not integrated;
draft only, separate from the branch"); no compiled claim was present
in the formal header.
