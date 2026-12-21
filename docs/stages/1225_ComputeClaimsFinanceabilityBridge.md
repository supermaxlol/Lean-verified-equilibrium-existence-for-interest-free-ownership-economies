# Stage 1225: ComputeClaimsFinanceabilityBridge: financeability from settled claims with a friction-priced haircut

**Status: PARTIAL.** The bridge equivalence, overstatement amount,
haircut monotonicities and frontier shift are proved for supplied
subscriptions, costs, settled flow process and friction parameters.
Integrated in v2.31, compiled in the library; CI compiles the integrated library. Wave 8 (ESC events
to financeable cash flows); no this stage is integrated and published in v2.33: the
next gate is v2.35 after Stage 1236, with manifest/axiom-log sync at
the wave boundary.

## What is proved

Stages 1217–1224 priced and gated the conversion layer: dated ledger
(1217), evidence quality (1218), appeals (1219), audit budget (1220),
attestation floor (1221), contingent rights (1222), escrow/reserve/
waterfall (1223), replayable settlement (1224). This stage is the
bridge Stage B2 built for one project, generalised and haircut:
recognised claims support financeability only through settled
receipts, and the buffer settled timing forces subscriptions to carry
increases in each recognition friction separately. The receivables gap
is a field of `ClaimsFinanceability` precisely so that its
irrelevance to the financeability test, except through dated settled
net flows, is proved rather than assumed. `financeable` is Stage 1140
cash safety of opening cash (subscriptions less construction and
reserve) on the settled net flow path; `haircut` is
`FormationLedgerCore.bufferNeeded` of that path.

- `claims_financeable_iff`: financeability exactly when construction
  plus reserve plus haircut fits inside subscriptions (Stage 1140
  `financeable_iff`); the Stage 1217 ledger telescope (cumulative
  ledger receipts are the settled-stock change, owed increments split
  into receipts plus receivables change); Stage B2
  `financeable_from_activity` for one book; the all-states form
  (`FormationLedgerCore.all_states_funding_iff`): financeable in every
  recognition state exactly when construction, reserve and each
  state's buffer fit; and the safe reserve window
  (`FinanceabilityFrontier.safe_reserve_window`) joining formation to
  per-state cash safety.
- `par_accounting_overstates`: booking owed increments instead of
  settled receipts overstates terminal cash by exactly the receivables
  change, and owed-basis cash below that change is settled insolvency
  (Stage B2 `receivables_overstate`, Stage B1 `owed_increment_eq`);
  exhibited parameters (subscriptions 1, construction and reserve 0,
  settled flows [-2, 2], gap 2) pass the par test, fail
  financeability, and carry signed shortfall exactly 1 with haircut
  exactly 2: stored loss as receivables gap; distributions are
  bounded by free cash after the buffer (Stage B3
  `distributions_only_free`), so the gap is recognised before
  distribution or not at all.
- `haircut_components`: admission lag weakly raises the buffer (Stage
  B2 `recognition_lag_costs_buffer`), strictly in the Stage 1219
  `appeal_delay_buffer` form with the maximal tolerable delay cost
  `S - (K + R + buffer)` derived with both signs; the buffer is
  antitone in the settled path, a first-date loss raises required
  subscriptions by the loss, and the exhibited lag strictly raises the
  buffer from [0, 0] to [-2, 2] (Stage 1218
  `quality_buffer_tradeoff`); the attestation floor bounds joint error
  below at every count with the exact excess form (Stage 1221
  `more_attesters_not_more_safety`) and a per-date loss floor forces a
  buffer at least linear in the horizon (Stage B2
  `bufferNeeded_ge_of_losses`). Non-additivity is exhibited: buffer
  [-2, 0] = 2, buffer [-2, 2] = 2, buffer [0, -2] = 2, buffer [0, 0]
  = 0, and the joint increase is strictly below the sum of the
  separate increases, so components must not be summed.
- `audit_budget_in_frontier`: formation is the exact frontier
  inequality, its reserve form separates buffer from physical cost and
  outside option, and above-frontier cost forms nothing
  (`FinanceabilityFrontier.exact_frontier`, `reserve_frontier`,
  `above_frontier_no_formation`); institutional spend shifts the
  frontier inequality and the bridge test (construction augmented) by
  exactly the spend; the Stage 1220 deterrence budget is exact
  (`deterrence_budget_exact`), its spend is positive and equal to the
  threshold amount (`audit_not_self_financing`), and underfunding
  leaves a job cheating profitably at scale with signed shortfall
  (`underfunded_audit_theatre`): the frontier does not shift back,
  the false-job channel reopens. Stage 1209 `frontier_form` and
  `insolvency_boundary` joins stated at the bridge.
- `rights_sale_bounded`: a contingent right prices strictly
  positively while settled receipts are zero and no positive spend is
  funded from them (Stage 1222 `contingent_right_not_cash`);
  subscriptions are bounded by saving plus retained cash, with
  non-clearing above that bound (Stage 1207
  `subscriptions_cannot_exceed_saving`), and a supplied subscription
  total overstates exactly at the signed shortfall
  (`supplied_S_overstates`); issue proceeds equal subscriber cash in
  the cash-short regime however high the value mark (Stage 1208
  `issue_price_not_funding`); secondary trade nets to zero cash and
  funds no top-up (Stage 1213 `secondary_creates_no_funding`); and
  testing at right prices instead of sale proceeds overstates by the
  signed price–cash gap, decomposed exactly.
- `regressions`: a non-negative settled path needs no haircut and the
  test collapses to construction plus reserve inside subscriptions;
  Stage 1140 `financeable_iff` and `start_loss_needs_buffer` verbatim;
  Stage B2 `competitive_receipts` competitive form (net path is the
  Stage 1126 cash flow; at the competitive price with zero operating
  cost the buffer vanishes and solvency is construction plus outside
  option inside subscriptions); one project at the escrow budget's net
  path recovers Stage B2 exactly: bridge financeability equivalent to
  dated solvency, receivables gap carried as the receivables change;
  Stage 1207 `financeable_iff_subscribed` at defined subscriptions
  with its gap decomposition.
- `recognised_not_financeable` (NEGATIVE): empty recognition under
  positive upkeep grows the buffer at least linearly in the horizon
  and breaks solvency in finite time (Stage B2
  `unrecognised_cannot_fund`); a constant loss date needs buffer
  exactly horizon times loss (`losses_unbounded`), no finite reserve
  survives it (`no_reserve_forever`), and overpaying past the buffer
  breaks cash safety (`overpay_unsafe`); at every receivables gap,
  however large, the exhibited project passes the par test and fails
  financeability with haircut exactly 2. Financeability is a property
  of settled cash timing, not of the recognised stock.
- `haircut_cannot_be_waived` (NEGATIVE): financeability implies the
  full test including the haircut; passing at par and failing
  financeability forces a strictly positive haircut and a signed
  shortfall, at the bridge and in Stage 1140 form; exhibited
  parameters (subscriptions 3, construction and reserve 1 each, flows
  [-2, 2]) pass at par, fail financeability, haircut exactly 2,
  shortfall exactly 1; the haircut is non-negative and vanishes only
  when the par test is already the whole test. Waiving the buffer
  term admits exactly the insolvent-at-settlement projects.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `claims_financeable_iff` applied by
  name at `witnessClaims` (subscriptions `3`, construction `1`,
  reserve `0`, flows `[-2, 2]`, gap `2`); haircut `2`, full test
  `1 + 0 + 2 ≤ 3`, financeable.
- `hle_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same project with
  subscriptions `2`, dropping the named hypothesis `hle`
  (`construction + reserve + haircut ≤ subscriptions`); par test
  passes, full test fails, not financeable. Third NEGATIVE
  boundary. Label remains **PARTIAL**; manifest/axiom-log counts
  follow CI confirmation.

## Supplied, derived, not claimed

Supplied: subscriptions, construction and reserve amounts, the dated
settled net flow process, the receivables gap, friction parameters
(lag, delay, loss floors, attestation regime, audit market), state
prices and right payoffs, frontier plans and equilibrium. Derived:
the financeability equivalence and all-states form, the exact
overstatement amount and exhibited shortfalls, haircut monotonicity in
each friction with non-additivity exhibited, the exact frontier shift
under institutional spend, the sale-proceeds bounds and price–cash
gap, and the three NEGATIVE boundaries. Not claimed: endogenous
subscriptions (Stage 1207's, joined not re-proved), the multi-project
joint form (named open; Stage 1216 not cited), governance of the
recognition rules (Wave 9), honesty of the underlying metering: a
falsely recognised job settles into the same flows and buffer
arithmetic as a true one: additivity of friction components, or any
number about a real economy.

## Design corrections and adaptations

- The design structure's joint field `subscriptions construction
  reserve : ℝ` is split into three fields, each on its own line with
  its own type (the joint-binder parse trap of Stages 1155/1188).
- `haircut_components` states the Stage 1218 false-reject leg through
  `quality_buffer_tradeoff`'s antitone, first-date-loss and exhibited
  strict-increase components, and the Stage 1221 attestation leg
  through the error floor at every count plus the linear buffer bound
  at a supplied per-date loss floor; deriving that loss path from the
  error floor itself is not claimed (Stage 1221's own boundary).
  Non-additivity is exhibited concretely (joint increase strictly
  below the sum of separate increases) rather than stated as a general
  subadditivity theorem, which no integrated module proves.
- `audit_budget_in_frontier` states the frontier shift as exact
  arithmetic on the frontier inequality and on the bridge test with
  construction augmented by the spend, joined to the Stage 1220 exact
  budget, threshold spend and underfunding NEGATIVE; no new plan with
  augmented physical cost is constructed, since `Plan` formation at a
  shifted cost is Stage 1209's `frontier_form` join, cited as such.
- `rights_sale_bounded` states the price–cash overstatement as the
  signed gap decomposition at supplied price, cash and requirement,
  joined to the Stage 1222/1207/1208/1213 bounds; no sale mechanism
  beyond those stages is introduced.
- The one-project regression carries the receivables gap as the
  receivables change over the horizon, making the gap's irrelevance
  to the equivalence explicit in the statement.

## Imports and declaration count

Imports: `EscFinancedProject`, `RecognisedReceipts`,
`ComputeEventRevenueLedger`, `DynamicComputeRecognitionAppeals`,
`EndogenousComputeEvidenceQuality`,
`ComputeCommonModeAttestationEquilibrium`,
`ComputeAuditBudgetEquilibrium`, `ComputeProjectFinanceability`,
`FinanceabilityFrontier`, `FormationLedgerCore`,
`EndogenousComputeSubscriptions`, `ComputeInvestmentFundingClearing`,
`ContingentComputePaymentRights`, `EscReplacementAndDistribution`,
`ComputeEquityIssueClearing`, `ComputeFirmBudgetPath`,
`ComputeSecondaryOwnershipMarket`, `FirmComputeInvestmentFunding`,
`VoluntaryPrimaryMarket`, `PrimaryCRRAFormation`, `ComputeClaims`,
`DisputeFinality`, `NoArbitrageIssue`: each used by name in the
module. 15 declarations (1 structure, 4 definitions, 10 theorems)
after the backfill pair; 11 before it (1 structure, 2 definitions,
8 theorems),
`#print axioms` on each. Manifest, lakefile and axiom-log entries
follow CI confirmation at the wave boundary.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
defeq unfolding of `financeable`/`haircut` against Stage 1140
`financeable_iff` at the bridge and at anonymous-constructor exhibits;
`norm_num [haircut, FormationLedgerCore.bufferNeeded]` reducing
structure projections and the buffer recursion on the concrete flow
lists, including the non-additivity exhibit; anonymous-constructor
flattening in the multi-leg conjunctions and in the `obtain` patterns
against Stages 1218/1221/1207/1213 conclusions; transcription of the
Stage 1219 delay-buffer, Stage 1222 right, Stage 1209 frontier and
Stage B2 competitive statements (signatures verified by grep, named
arguments supplied on section-implicit citations: B2/B3 `b`/`lines`,
Stage 1207/1213/1220 `ι`, Stage 1222 `P`/`S`, frontier `I`/`S`/`q`/`a`,
competitive price/cost parameters); instance-binder introduction in
the quantified legs; possible unused-import lint if any import's
names resolve only transitively. Proofs are otherwise direct
citations, `linarith`, and elementary arithmetic; no statement gaps
known.
