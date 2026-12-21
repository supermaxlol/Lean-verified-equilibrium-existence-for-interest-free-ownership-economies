# Stage 1223: ComputeEscrowReserveWaterfall: three containers, one accounting

**Status: PARTIAL.** The join is proved for the stated containers: one
enterprise, supplied escrow terms, gate list, role holders, consent and
settled-transfer evidence predicates, dated budget lines, reserve-first
parameters, waterfall dues and priority order, and owner shares.
Custody and authentication of gate decisions are outside the model, as
the escrow headers state; who sets the gate list, quorum and deadlines,
and how those rules are amended, is Wave 9 governance. Integrated, not
compiled; CI compiles the integrated library.

## What is proved

Escrow (subscription cash locked until release gates pass), reserve (an
earmarking inside operating cash, Stage 1149) and waterfall (priority
distribution of one date's receipts, Stage 1214) are joined at the
release boundary with no double counting: escrowed cash is not reserve,
reserve is not distributable, waterfall payments exhaust receipts
exactly once.

- `EscrowReserveState` / `seedBudget`: the joined state: terms, initial
  cash, escrow state, post-release budget, escrow validity, and the join
  equations `budget.cash0 = operating`, `budget.reserve0 = operating`.
  Released operating cash seeds opening cash and opening reserve each
  exactly once; free cash at date zero is zero.
- `escrow_lifecycle_valid`: every reachable state is valid
  (`reachable_valid`); funding close, release and timeout cancellation
  are available under their guards (`funding_close_available`,
  `release_available`, `timeout_cancellation_available`); refunds are
  available and funded exactly from cancelled states with units held and
  are not repeatable (`refund_available_and_funded`,
  `refund_not_repeatable`).
- `release_join_identity`: at release, builder paid construction, escrow
  empty, operating cash `price * cap - construction` covering the reserve
  requirement, evidence complete before the deadline, active units
  reconcile to cap, budget seeded exactly once with zero free cash, and
  the certificate ledger carries ownership with zero vault/received cash
  (`no_double_counted_operating_cash`, `released_ledger_valid`).
  Formation-terms form: released operating cash is exactly the plan
  buffer (`released_reserve_exact`).
- `reserve_waterfall_join`: settled receipts enter the 1214 waterfall
  (supplier due = 1149 operating lines, replacement due = B3
  `replacementSpend`, owner due = distributions); exhaustion of receipts
  and shortfall (`waterfall_exhausts`); under `ReserveFirst` the
  replacement leg is the reserve earmarking and capex, paid in full when
  receipts cover supplier plus replacement; absolute priority
  (`absolute_priority_form`); top-up earmarks the smaller side
  (`topUp_bounds`); distributions only from free cash after reserve,
  split by shares, later bills affordable (`distributions_only_free`,
  1212 `reserve_first_constrains`); paying the whole surplus out unfunds
  replacement in finite time (`payout_before_reserve_unfunds` form).
- `gates_block_release`: before release operating cash and builder-paid
  are zero and no ownership is active whatever the escrow balance; a
  missing/revoked gate, paused release or passed deadline each falsify
  one release guard with funds and validity untouched
  (`governance_valid`). Solvent-but-illiquid in escrow form; 1211
  `solvent_but_illiquid` cited as the same shape after release.
- `many_buyer_regression`: constructed histories reach release with exact
  accounting (`ManyBuyerEscrow.release_many`) and seed the budget with
  zero free cash; one buyer recovers the single-project release form;
  zero subscribers can neither release nor close funding; formation
  proceeds are exactly construction quote plus buffer
  (`actual_issue_proceeds`).
- `conservation_across_containers`: escrow-phase conservation
  (`total_cash_conservation`) and operating-phase cash/reserve accounting
  (1149 `horizon_accounting`, `reserve_accounting`) become one statement
  across the release boundary via the join equations. Cash plus reserve
  is explicitly not a conserved quantity.
- `escrow_not_reserve` (NEGATIVE): before release the escrow balance is
  exactly the refund entitlement `price * totalUnits`, operating cash is
  zero, and the reserve seeded from operating cash is zero however large
  the locked balance. Booking escrow as both budget cash and reserve and
  distributing against the sum drives closing cash to minus the escrow
  balance and breaks solvency (1149 `reserve_double_count` at the join).
- `gates_are_vetoes` (NEGATIVE): one revocation falsifies the all-gates
  guard, one pause falsifies the unpaused guard, funds/phase/validity
  unchanged; pausing a different action does not block release;
  attestation restores the guard. Escrow safety is bought with
  concentrated blocking power, governed in Wave 9.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `gates_block_release` applied by name
  at `witnessTerms` (price `2`, cap `3`, construction `4`, reserve
  `1`, deadlines `5`/`10`, all roles the single subscriber), cash
  `10` and the initial collecting state; zero operating cash, zero
  builder-paid, no active ownership, missing-gate and pause legs
  stated.
- `hv_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this round,
  no CI verdict in evidence): same terms, cash and collecting phase,
  dropping the named hypothesis `hv`
  (`PrimaryEscrow.Valid T cash s`) at operating cash `5` before
  release; validity fails by cash conservation and the
  zero-operating-cash leg fails with it. Third NEGATIVE boundary,
  after `escrow_not_reserve` and `gates_are_vetoes`. Declaration
  count is now 13 (1 structure, 2 definitions including
  `witnessTerms`, 10 theorems). Label remains **PARTIAL**, aligned
  with the formal header; manifest/axiom-log counts follow CI
  confirmation.

## Assumptions and imports

Imports: `PrimaryEscrow`, `EscrowFundingBridge`, `ManyBuyerEscrow`,
`FormationEscrowConnection`, `VoluntaryPrimaryMarket`,
`PrimaryLogDemand`, `RecognisedReceipts`, `EscFinancedProject`,
`EscReplacementAndDistribution` (B3), `ComputeLifecycleFinance`,
`ComputeSupplierOwnerLossPriority` (1214), `ComputeFirmBudgetPath`
(1149), `OptimalComputeRetentionPayout` (1212),
`ComputeLiquidityCapitalCallEquilibrium` (1211),
`RiskAdjustedComputeEquityValuation` (1210), `FormationLedgerCore`.
Section-implicit citations supply named arguments (`distributions_only_free`
and `reserve_first_constrains` with `(b := b) (lines := lines)`,
`horizon_accounting`/`reserve_accounting`/`reserve_double_count` with
`(b := …)`, `certificateLedger` legs with `(R := Unit)`,
`solvent_but_illiquid` with `(S := S)`, `actual_issue_proceeds` with
`(I := I)`).

Supplied: escrow terms and role holders, gate list, evidence predicates,
budget lines, reserve-first parameters, waterfall priority and dues,
owner shares, and waterfall leg non-negativity (B1 receipts may be
negative at a date, so this is not derived). Derived: lifecycle
validity, release join, reserve/waterfall accounting, conservation,
gate blocking, and the three negative boundaries.

## Design corrections and limits

- The design's join equation seeds opening reserve with the whole
  released operating cash (`reserve0 = operating`, hence free cash zero
  at date zero), not only the terms reserve requirement; stated as
  designed and flagged in the module. The formation-terms case makes the
  two readings coincide (operating cash equals the buffer exactly).
  Whether full seeding is optimal retention is Stage 1212's question,
  not claimed here.
- The design's "budget cash + reserve is conserved" is not stated: it is
  false (earmarking moves the sum without moving cash) and is exactly
  the double count of `escrow_not_reserve`. Conservation is stated as
  cash accounting plus reserve accounting, joined across release.
- Gate blocking is stated at guard level (each release guard falsified
  by one revocation/pause/deadline, funds and validity unchanged), not
  as step inversion: a governance step on an already-released state can
  coincide with the release transition, so "every step landing on the
  release state came through the guards" is false as stated and is not
  claimed.
- Not claimed: escrow gating is welfare-superior, any particular gate
  list is right, release implies later solvency (that is the dated
  budget's cumulative condition), or custody/authentication of gate
  decisions. Manifest, lakefile and axiom log entries are integrated
  at the wave boundary.
