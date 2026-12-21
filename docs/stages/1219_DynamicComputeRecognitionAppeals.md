# Stage 1219: DynamicComputeRecognitionAppeals: appeal rounds, delay priced, finality bounds correction

**Status: PARTIAL.** Error technology and appeal rule supplied; strategic
appeal filing and rule governance are Wave 9. Integrated in v2.31, compiled in the library; CI
compiles the integrated library. Requires Stage 1217 (`ComputeEventRevenueLedger`)
integrated first: it is cited for the correctable-stock identity. No release
gate follows this stage; the next gate is v2.35 after Stage 1236.

## What is proved

Recognition over time. Disputed events enter appeal rounds; each round
multiplies residual error by a survival factor, delays settlement, and
moves the funding buffer; finality (paid is final, reversal only before
payment) bounds what appeals can correct. Stages B1/B2 took the
recognition lag as supplied; this stage prices the delay due process
itself creates. Recognised, settled and cash remain three different
stocks throughout: appeals act on the recognised stock, settlement moves
cash, and the recognised-but-unpaid receivables of Stage 1217 are the
maximal correctable amount.

- `appeal_error_decay`: residual error after `r` rounds is `e₁ * e₂ ^ r`
  (`AppealsCorrection.rounds_error`), antitone in `r` for `e₂ ≤ 1`,
  vanishing as rounds grow for `e₂ < 1`
  (`AppealsCorrection.rounds_vanish`), and exactly `e₁` at every round
  count for `e₂ = 1`: stated, not assumed away.
- `appeal_delay_buffer`: delaying a settled receipt by one date weakly
  raises the required buffer (`recognition_lag_costs_buffer`), strictly
  by exactly the delayed amount at a binding deficit date
  (`recognition_lag_strict`); against `financeable_from_activity`,
  subscriptions `S` tolerate delay cost at most
  `S - (K + R + buffer)`, with both signs derived.
- `finality_bounds_correction`: paid events are admitted, final and
  never reversed (`paid_final`); reversal requires not-yet-final
  (`reverse_needs_open`); on the Stage 1217 ledger settled ≤ final ≤
  recognised and receivables are exactly the recognised-unsettled gap
  (`settled_le_owed_ledger`).
- `appeal_path_consistency`: along any dispute run the settled total is
  monotone, the final set grows, reversed events are never paid
  (`DynamicSettlement.settlement_path`); the dispute fund is conserved
  (`DisputeAudit.conservation`); a disputed claim that was paid was
  upheld (`paid_disputed_upheld`); no payment step applies while
  disputed (`no_pay_while_disputed`).
- `optimal_appeal_length`: with non-negative error-loss value, survival
  factor below one, and delay cost growing without bound, total cost
  (residual error loss plus delay buffer cost) attains a minimum at a
  finite round count; zero delay cost makes more rounds weakly better;
  zero error value with monotone delay cost makes zero rounds optimal.
  No uniqueness claimed.
- `regressions`: zero rounds recover `e₁` and B1 `receipts_telescope`
  unchanged; priced error form is Stage 1143 `appeals_clear_errors`;
  honest-quorum admission (`recognised_happened`) makes appeals vacuous
  on the recognised and paid stock.
- `appeals_delay_funding` (NEGATIVE): exhibited path `[-1, 2]` needs
  buffer exactly `1` (financeable at subscriptions `1`); delaying the
  receipt by `1` gives `[-2, 3]`, buffer exactly `2`, not financeable
  at the same subscriptions. Due process has a funding price.
- `late_truth_unpaid` (NEGATIVE): a certified false job paid before the
  appeal concludes contributes exactly `price` to receipts
  (`false_job_funds`) and is never in the reversed set at a reachable
  record (`paid_final`). Correctness after finality has zero cash value.

## Supplied vs derived

Supplied: appeal rule (rounds, who may appeal), error factors `e₁`,
`e₂`, per-round delay cost, error-loss value, dispute predicates `adm`,
`upholds`, `closed`. Derived: error decay, delay-buffer bound and
maximal tolerable delay, correctable-stock bound, finite optimal round
count existence and its corners.

## Built on

`AppealsCorrection` (`rounds_error`, `rounds_vanish`), Stage 1143
`AdversarialComputeEvidence` (`appeals_clear_errors`), Stage 1068
`DisputeFinality` (`St`, `Step`, `Reach`, `Run`, `paid_final`,
`reverse_needs_open`), `DynamicSettlement` (`settlement_path`),
`EventsToStates` (`recognised_happened`), `DisputeAudit`
(`conservation`, `paid_disputed_upheld`, `no_pay_while_disputed`),
Stage B1 `RecognisedReceipts` (`receipts_telescope`,
`false_job_funds`), Stage B2 `EscFinancedProject`
(`financeable_from_activity`, `recognition_lag_costs_buffer`,
`recognition_lag_strict`), Stage 1217 `ComputeEventRevenueLedger`
(`settled_le_owed_ledger`, `ledgerReceivables`).

## Corrections and adaptations to the design

- `AppealProcess` fields `e₁` and `e₂` are separate fields with separate
  types (the design's joint binder `e₁ e₂ : ℝ` is the structure-field
  parse trap).
- `totalAppealCost` is a named definition (error loss plus delay cost),
  keeping the declaration count at 11.
- `appeals_delay_funding` is exhibited at buffer level (`[-1, 2]` vs
  `[-2, 3]`, subscriptions `1`) rather than by constructing a dated
  book whose net path is that list; the financeability reading is
  `appeal_delay_buffer`'s `financeable_from_activity` leg. Flagged
  here rather than silently weakened.
- `authorised_threshold_admits_and_pays`, `state_valid`, `reach_run`, `reach_inv`,
  `reversed_unpaid` and B1 `reversal_before_payment` are cited in prose
  only; their forms are not needed for the statements proved
  (`settlement_path` already packages the reversed-unpaid leg).
- The one-round regression is stated as the priced form for every round
  count (Stage 1143 `appeals_clear_errors`), which contains the
  one-round case; zero rounds recover `e₁` and the B1 telescope.

## Limits

PARTIAL: supplied error technology and appeal rule; who appeals and
whether delay is used strategically is Wave 9. Residual false
recognition remains open at every finite round count with `e₂ > 0`;
buyer solvency still supplied. Not claimed: appeals reach truth,
optimal round count unique or implementable, any number about a real
economy.

## Risks (not compiled)

CI compiles the integrated library. Main fix-forward spots: `Finset.exists_min_image`
argument order and `Filter.Tendsto.eventually_ge_atTop` name/form in
`optimal_appeal_length`; `pow_le_one₀` name; `simpa only [residualError]`
unfolding in the limit legs; `show` defeq steps unfolding
`bufferNeeded` on literal lists and `norm_num at h` reducing
`(-1 - 1) :: (2 + 1) :: []` to `[-2, 3]` in `appeals_delay_funding`;
transcription of the `recognised_happened` signature in `regressions`
(instance binders `DecidablePred`); transitive name resolution for
`EscTransition.admRule`, `EvidenceAdmission.Admits`/`authYes`,
`ComputeEventStateContracts.JobKind`, `EventEconomy.payable`,
`FormationLedgerCore.bufferNeeded` (all reachable via direct imports);
possible unused-import lint if any import's names resolve only
transitively. Proofs are otherwise direct citations and elementary
arithmetic. Manifest, lakefile and axiom log entries are integrated.


## Backfill witness/NEGATIVE (not compiled locally)

Check-first found no witness/NEGATIVE pair in the formal module or
this note. Added `appeal_error_decay_witness` (initial error `8`,
survival factor `1 / 2`, `3` rounds, zero delay cost; all three
hypotheses checked, headline applied by name) and
`appeal_error_decay_NEGATIVE_dropping_h2` (same process with
survival factor `2`, dropping the named hypothesis
`h2 : p.e₂ ≤ 1`; `h1`/`h0` retained, residual error grows
`8` to `16` so the antitone leg fails), with qualified
`#print axioms` for both. Declaration count corrected to 13
(11 before, +2). Status remains PARTIAL; no label upgrade. These
additions were not compiled locally; CI is the verdict.
