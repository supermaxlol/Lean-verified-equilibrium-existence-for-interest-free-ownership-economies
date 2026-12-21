# Stage 1214: ComputeSupplierOwnerLossPriority — who is not paid

**Status: PARTIAL.** Priority consequences given the rule: one enterprise,
one date (statewise where stated), three legs. The priority order, dues
and receipts process are supplied; rule choice/governance is Wave 9,
enforcement/appeals Wave 8, resolution of the failed enterprise Stage
1215. Integrated in v2.31, compiled in the library; CI compiles the integrated library.

## What is proved

When receipts fall short of dues, a waterfall decides who is not paid in
full: operating claimants (suppliers, workers, maintenance — Stage 1149's
`inputCost + wages + maintenance`), the replacement reserve (Stage 1150's
required replacement in money terms), or owners. This stage states the
waterfall accounting and derives each ordering's consequences. Fixed/
senior claims appear only as boundary comparisons, as in Stage 1201; no
debt instrument or interest payment is introduced as a financing leg.

- `waterfall_exhausts`: payments under supplier–replacement–owner order
  sum to `min receipts totalDues` (`CreditorPriority.total_paid` applied
  twice); the three shortfalls sum to `max (totalDues - receipts) 0`;
  statewise, shortfall incidence across the three legs exhausts in Stage
  1201's sense (`ComputeLossIncidence.Exhausts`). Order assigns; total
  conserved.
- `absolute_priority_form`: a junior leg paid anything implies every
  senior leg paid in full (`CreditorPriority.absolute_priority`); below
  supplier dues, replacement and owners get nothing — owner residual is
  first-loss under supplier seniority.
- `supplier_seniority_continuity`: receipts covering supplier dues but
  not dues plus the owner claim — supplier seniority pays operating
  claimants in full, owner-first leaves a positive operating shortfall
  (inputs starved on the 1149 budget lines). Price: owner concentration.
- `replacement_priority_tradeoff`: replacement seniority funds required
  replacement where distributions-first leaves a positive replacement
  shortfall; distributions seniority liquidates capacity slowly.
- `fee_form`: break-even supplier fee exists iff full pass-through beats
  the status quo (`SupplierFee.fee_exists`/`fee_needs`, both directions).
  Pure fixed fee: positive shortfall below the fee. Pure share: zero
  shortfall everywhere (`ShockIncidence.own_shortfall_zero`). The hybrid
  is the spectrum between 1201's polar structures.
- `optimal_priority_boundary`: under stated concavity/homogeneity/budget
  conditions the optimal share/fixed mix is uniquely zero fixed claim
  (`EquityDebt.debt_zero_unique`, `equity_debt_optimal`) — interest-free
  as optimum of the stated problem, failure modes named (participation,
  continuity).
- `senior_fixed_claim_reintroduces_default` (NEGATIVE): senior fixed due
  above some state's receipts creates a default state (positive
  shortfall, in `ShockIncidence.defaults`, some claimant unpaid by
  `SolvencyByConstruction.fixed_claims_exceed`) that pure shares do not
  have (`own_shortfall_zero`, `share_solvent`).
- `priority_not_elimination` (NEGATIVE): total shortfall is
  order-invariant; paying everyone in full below total dues violates
  exhaustion (`ComputeLossIncidence.incidence_not_elimination` exhibited
  on the waterfall incidence).

- Backfill witness/NEGATIVE (added in this round, not compiled here;
  CI confirmation pending): `supplier_seniority_continuity_witness`
  applies `supplier_seniority_continuity` by name at receipts `6`,
  supplier due `4`, replacement due `3`, owner due `5`, with all three
  hypotheses checked;
  `supplier_seniority_continuity_NEGATIVE_dropping_hcover` drops the
  named hypothesis `hcover` in the same waterfall with receipts `3`,
  where supplier seniority pays `3`, not the supplier due in full.
  Status stays PARTIAL; no label upgrade. 19 declarations, each with
  `#print axioms`.

## Assumptions and imports

Imports: `CreditorPriority`, `ComputeLossIncidence` (1201),
`ComputeFirmBudgetPath` (1149), `ComputeReplacementPolicy` (1150),
`SupplierFee`, `EquityDebt`; `ShockIncidence` and
`SolvencyByConstruction` cited through 1201's imports. Named arguments on
all section-implicit citations. Supplied: priority order, three dues,
receipts process, fee/optimality conditions. Derived: payments,
exhaustion, tradeoffs, fee existence criterion, default criterion.

## Limits

Not claimed: supplier seniority welfare-superior in general (continuity
vs concentration is a supplied objective); fee condition holding for any
particular supplier; zero-fixed-claim optimum surviving participation
constraints outside its conditions; multi-date waterfall dynamics or
enforcement. Manifest/axiom-log entries follow CI confirmation.
