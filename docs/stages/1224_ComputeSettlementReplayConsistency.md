# Stage 1224: ComputeSettlementReplayConsistency: replayable settlement, consistency separated from truth

**Status: PARTIAL.** Consistency of the specified settlement machine,
given supplied log, gate and dispatch rules, snapshot context, and check
functions with soundness hypotheses. Integrated in v2.31, compiled in the library; CI is the
integrated library build. Wave 8 (ESC events to financeable cash flows); no
this stage is integrated and published in v2.33: the next gate is v2.35 after Stage
1236, with manifest/axiom-log sync at the wave boundary.

## What is proved

Stages 1217–1223 priced and gated the conversion layer: dated ledger
(1217), evidence quality (1218), appeals (1219), audit budget (1220),
attestation floor (1221), contingent rights (1222), escrow/reserve/
waterfall join (1223). This stage states the machine underneath as a
deterministic, replayable computation and separates its consistency
from truth and from liveness. Recognised, settled and cash remain three
different stocks: `replaySettled` reads a contract list and admitted
history at a paid (or recognised) identifier set and returns the Stage
1100 payable total; replay creates no recognition, settlement or cash
the log does not already contain.

- `replay_deterministic`: replaying the admitted record from the
  initial state reproduces the gated run at every date
  (`EvidenceGate.replay_log`); the record is append-only
  (`EvidenceGate.log_prefix`, `RecognitionTransitions.reach_prefix`), so
  prefixes replay to prefix states; every executed step was certified
  (`EvidenceGate.gated_executed_certified`) and a certified date
  executes exactly the canonical step (`EvidenceGate.gated_step`);
  reachable recognition records are duplicate-free
  (`RecognitionTransitions.reach_nodup`) and each recognition step adds
  exactly one identifier (`RecognitionTransitions.step_card`).
- `retry_idempotent`: commit exactly when context matches, request
  identifier is fresh and expected revision is current
  (`AtomicEscrow.committed_iff`); non-committing submissions leave the
  store unchanged (`AtomicEscrow.noncommit_unchanged`); resubmitting a
  committed request replays the cached outcome
  (`AtomicEscrow.cached_retry`) and still does so after later
  transactions under changed check functions
  (`AtomicEscrow.fresh_retry`): the retry does not rerun evidence
  checks; conflicting identifier reuse and stale revisions are rejected
  unchanged (`AtomicEscrow.conflicting_retry`,
  `AtomicEscrow.stale_unchanged`); journal entries are retained and
  journal identifiers stay duplicate-free
  (`AtomicEscrow.journal_retained`, `AtomicEscrow.journal_ids_nodup`).
- `snapshot_roundtrip`: decode after encode is the identity
  (`EscrowSnapshot.decode_encode`); every accepted wire form is the
  canonical encoding of the snapshot it decodes to
  (`EscrowSnapshot.accepted_canonical`), so noncanonical rows, lengths,
  flags and receipt duplicates/order are rejected rather than silently
  read; encoding is injective (`EscrowSnapshot.encode_injective`);
  mismatched context is rejected
  (`EscrowSnapshot.mismatched_context_rejected`); a saved post-run
  snapshot restores the exact state
  (`EscrowSnapshot.saved_run_restores`) and, from an initial state, its
  real-valued validity (`EscrowSnapshot.restored_initial_valid`).
- `dispatch_soundness`: accepted events are exactly the guarded steps
  (`EscrowDispatcher.accepted_iff_guard`,
  `EscrowDispatcher.accepted_sound`); rejected events leave the state
  unchanged (`EscrowDispatcher.rejected_unchanged`); runs preserve
  reachability, cash conservation and receipt monotonicity
  (`EscrowDispatcher.run_reachable`,
  `EscrowDispatcher.run_cash_conservation`,
  `EscrowDispatcher.run_receipts_monotone`); integer minor-unit
  settlement refines real-valued settlement step by step and over whole
  histories (`IntegerEscrow.step_refines`,
  `IntegerEscrow.reachable_refines`, `IntegerEscrow.reachable_valid`,
  `IntegerEscrow.total_cash_conservation`,
  `IntegerEscrow.released_accounting`).
- `ledger_replay_join`: replayed settled total at the paid set equals
  the Stage 1217 ledger settled stock, and at the recognised set the
  owed stock (definitional join, stated as equality); under
  `EventHistory.WF` each identifier determines its event and is found
  uniquely (`EventHistory.id_determines`, `EventHistory.find_id`);
  journal identifiers are retained and duplicate-free through
  submissions and whole runs (`AtomicEscrow.journal_retained`,
  `AtomicEscrow.journal_ids_nodup`, `AtomicEscrow.run_ids_nodup`), and
  stored event rows identify their events
  (`AtomicEscrow.eventRow_injective`). Replay cannot double-settle an
  event: the Stage 1217 `duplicate_event_double_counts` failure is
  exhibited alongside its non-well-formedness, so it is excluded by
  construction here.
- `regressions`: empty log settles to zero at every recognised set; one
  admitted done-event settles to Stage B1 single-job receipts
  (`RecognisedReceipts.false_job_funds` form, admission hypotheses
  explicit); every finished job paid recovers Stage B1 `all_settled`;
  empty record replays to the initial state; empty submission and
  dispatch runs are the identity.
- `replay_not_truth` (NEGATIVE): a certified quorum is compatible with
  a false reported figure (`EvidenceGate.certified_not_true`); a
  concrete admitted done-event at price 5 pays exactly `price` in
  receipts, with nothing in the log recording whether the work was
  done; replay still reproduces the resulting state exactly.
  Consistency certifies the computation, never the inputs: marketing
  determinism as correctness is the conversion-layer version of booking
  receivables at par (Stage 1225 prices that gap).
- `consistency_not_liveness` (NEGATIVE): a gate that never certifies
  holds the gated run at the initial state, keeps the record empty and
  replays to the initial state at every date, while remaining
  append-only and exactly replayable. Safety without liveness is a
  frozen ledger; who controls certification controls whether settlement
  happens at all. Liveness is claimed neither here nor in
  `EvidenceSafety`; it is a governance property (Wave 9, Stages
  1227–1236).
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `ledger_replay_join` applied by name
  at `witnessLedger` (one contract of amount `5`, one admitted event
  with identifier `0`, recognised and paid sets `{0}`) and date `0`;
  settled-stock, owed-stock, identifier-determines-event and find
  legs stated.
- `hwf_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same contract and paid set,
  dropping the named hypothesis `hwf`
  (`EventHistory.WF (L.hist t)`) by duplicating the event in the
  history; replay double-settles, paying `10` rather than the single
  amount `5`. Third NEGATIVE boundary, after `replay_not_truth` and
  `consistency_not_liveness`. Label remains **PARTIAL**, aligned with
  the formal header; manifest/axiom-log counts follow CI
  confirmation.

## Supplied, derived, not claimed

Supplied: admitted log and contract list, gate and dispatch rules,
snapshot context, check functions `cc`/`sc` with soundness hypotheses
(`cc`/`sc` true implies consent/settlement). Derived: determinism,
idempotence, canonical round-trip, dispatch soundness, integer-to-real
refinement, the ledger join, and the truth/liveness boundaries. Not
claimed: that the admitted log is true, complete or live; storage
backend, transport and external check soundness (outside the model, per
the machinery modules' headers); admission truth (Stages 1218–1221);
who sets gate, quorum and check rules (Wave 9).

## Design corrections and adaptations

- The design's `SettlementLog` comment field (settlement state as a
  fold) is not a field: the gated-run/dispatch state and the ledger
  settled stock are different state types, joined by theorem
  (`ledger_replay_join`), not by construction. Structure fields are
  `contracts` and `events`, each on its own line with its own type.
- Theorem 5's "replay cannot double-settle" is stated as its proved
  components (well-formed identifiers determine events; journal
  identifiers retained and duplicate-free through runs; stored rows
  injective; duplicated history pays twice and is not well-formed)
  rather than as a single new no-double-settlement predicate, which no
  integrated module defines.
- `replay_not_truth` exhibits the false-job leg concretely (one
  attester, quorum 1, price 5, paid at date 1) instead of restating the
  quantified Stage B1 form already used in `regressions`; whether the
  job was done is not in the log, which is the point: the
  `certified_not_true` leg carries the reported-versus-truth gap.
- `AtomicEscrow.run_reachable`/`run_valid` are not restated:
  reachability and validity of runs are carried by the dispatcher and
  snapshot legs (`EscrowDispatcher.run_reachable`,
  `EscrowSnapshot.restored_initial_valid`) at the same hypotheses.
  Stage 1216 is not cited.

## Imports and declaration count

Imports: `EvidenceGate`, `RecognitionTransitions`, `EventHistory`,
`AtomicEscrow`, `EscrowDispatcher`, `EscrowSnapshot`,
`IntegerEscrowRefinement`, `ComputeEventRevenueLedger`,
`RecognisedReceipts`, `EventEconomy`, `EscPrimitives`,
`CanonicalState`, `EvidenceAdmission`, `ComputeEventStateContracts`,
`RightsObligations`, `PrimaryEscrow`: each used by name in the module.
13 declarations (1 structure, 2 definitions including
`witnessLedger`, 10 theorems) after the backfill witness/NEGATIVE
pair; 10 declarations (1 structure, 1 definition, 8 theorems) before
it. `#print axioms` on the definitions and every theorem. Manifest,
lakefile and axiom-log entries follow CI confirmation at the wave
boundary.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
anonymous-constructor flattening in the multi-leg conjunctions and the
concrete `DatedBook` exhibit; projection reduction in the exhibit's
`rfl` hypotheses (history, paid sets) and in
`simp [RecognisedReceipts.settledOutage_eq]` /
`simp [EvidenceAdmission.authYes]`; the `show` unfoldings of
`gatedRun`/`log` in `consistency_not_liveness` (copied from
`EvidenceGate.gated_step`/`log_prefix` proof shapes); `let`-form
matching in the snapshot and cash-conservation legs; transitive name
resolution for `IntegerEscrow.Terms`/`State`/`initial`/`totalUnits`
(defined in `IntegerEscrowCore`, reached via
`IntegerEscrowRefinement`). Proofs are otherwise direct citations;
no statement gaps known.
