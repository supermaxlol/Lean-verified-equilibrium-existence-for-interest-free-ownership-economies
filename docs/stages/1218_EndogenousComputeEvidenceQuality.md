# Stage 1218: EndogenousComputeEvidenceQuality: evidence quality as a choice

**Status: PARTIAL.** One test, supplied cost schedule and linear error
technology; multi-test design and strategic metering named open (Stage
1221 covers attester correlation, not meter design). Integrated, not
compiled; CI compiles the integrated library.

## What is proved

Stage B1 derived dated receipts from recognised-and-settled activity,
but the metering deciding recognition was supplied. Here quality `σq`
(renamed at the boundary: not CRRA `σ`) is chosen at a supplied cost
schedule, moving Stage 821's false-accept rate `al a σq = a (1 - σq)`
and false-reject rate `be b σq = b σq`. Main receipts results use
B1's single-book `RecognisedReceipts.receipts`. The composition
theorem binds evidence cost to Stage 1217 ledger receipts in the
same dated budget. Recognised ≠ settled ≠ cash; recognition is not
truth.

- `quality_moves_receipts`: expected accepted claims fall in `σq`,
  exactly `Eacc b σq m = m - b σq m` (821 `accepted_claims`), while
  false-accept exposure `price * al a σq` falls (`rates`); accuracy
  monotone in each error rate separately (`accuracy_mono_alpha/beta`),
  perfect only at zero rates (`perfect_test`). Opposite signs on
  receipts: quality is not "more revenue".
- `optimal_quality_exists`: Stage 824 `best_exists` at the linear
  family (feasible = deterring tests have a floor-numerator
  maximiser); net evidence value attains its maximum on `[0, 1]`
  under continuous cost; Stage 821 closed form is a corner: `sstar`
  is `1` or the IC floor `s0 a B k`, deterring and floor-maximal
  (`evidence_equilibrium`). No interior claim in general.
- `quality_deterrence_joint`: at/above `s0 a B k` false-job gain
  nonpositive (`ic_of_strict`); below the floor strictly positive;
  least deterring penalty `al a σq * B / (1 - al a σq)`
  (`least_penalty_eq`) rises as quality falls: exact exchange rate.
  Undeterred dishonest excess positive (`dishonest_excess`).
- `quality_buffer_tradeoff`: smaller/later net receipts need weakly
  larger buffer (`bufferNeeded_antitone`,
  `recognition_lag_costs_buffer`); B2 `financeable_from_activity`
  restated as the buffer criterion; exhibited parameters financeable
  on time, not delayed (`[0,0]` vs `[-2,2]` at `S = 1`), and
  financeable with no cost line, not with it booked (`[0]` vs `[-2]`).
  First-date loss raises subscriptions by exactly the loss
  (`start_loss_needs_buffer`). Financeability-relevant quality is the
  optimum, not maximal quality.
- `evidence_cost_incidence`: cost on the 1149 input-cost line cuts B3
  `operatingSurplus` and dated net one-for-one (operator pays);
  receipts line raised by the same amount restores net exactly (buyer
  pays); cost against the first date weakly raises the buffer
  (subscribers pay). Three signed identities, never netted.
- `degenerate_regressions`: zero error scales recover perfect
  recognition and B1 `all_settled`; zero cost at the 821 optimum
  recovers deterrence with net value = expected accepted claims;
  constant cost recovers the corner (net value antitone in quality).
- `ledger_evidence_cost_composition`: Stage 1217 ledger receipts on
  the receipts line, evidence cost on the input-cost line. Dated net
  falls by exactly the cost. The operator net fibre of the
  two-contract ledger is B1 receipts (`ledger_budget_join`). The
  first-date buffer leg is retained.
- `quality_not_truth` (NEGATIVE): every `σq < 1` with `a > 0` leaves
  strictly positive false-accept rate, and a certified false job
  admitted and paid funds exactly like a real one (B1
  `false_job_funds`; Stage 428 `certified_not_true`). Optimal
  evidence prices error, it does not eliminate it.
- `perfect_evidence_not_free` (NEGATIVE): zero false accepts iff
  `σq = 1`, zero false rejects iff `σq = 0`, both impossible at
  positive base rates; at the corner false rejects are maximal and
  net value is strictly below any lower quality of no higher cost.

## Assumptions and imports

Imports: `EvidenceMechanism` (821), `GeneralEvidence` (824),
`EvidenceEconomy` (1050), `ClaimsIncentive` (805),
`RecognisedReceipts` (B1), `EscFinancedProject` (B2),
`ComputeProjectFinanceability` (1140),
`EscReplacementAndDistribution` (B3), `ComputeFirmBudgetPath` (1149),
`ComputeEventRevenueLedger` (1217).
`EvidenceAdmission`, `EvidenceGate`, `EscPrimitives`,
`ComputeEventStateContracts`, `FormationLedgerCore` names resolve
transitively through B1/B2. All section-implicit citations supply
named arguments.

Supplied: base error scales, cost schedule, claim benefit, penalty,
claim mass, price, cost-incidence assignment. Derived: receipt/buffer
dependence on quality, optimal quality (existence + 821 corner form),
quality–penalty exchange rate, financeability dependence, incidence.

## Limits

- Buffer/financeability exhibits are exact parameter instances of the
  general antitone/lag results, not a solved joint optimisation over
  quality, penalty and subscriptions.
- Interior optimum only under stated curvature of `cost`; not claimed.
- Who should pay for evidence is governance (Wave 9); incidence given
  the assignment is what is proved.
- Manifest, lakefile and axiom log entries are integrated.


## Backfill witness/NEGATIVE (not compiled locally)

Check-first found no witness/NEGATIVE pair in the formal module or
this note. Added `perfect_evidence_not_free_witness` (error scales
`1 / 2`, zero cost schedule, price `1`, claim mass `10`, quality
`1 / 2`; all five hypotheses checked, headline applied by name)
and `perfect_evidence_not_free_NEGATIVE_dropping_hm` (same choice
with claim mass `0`, dropping the named hypothesis
`hm : 0 < e.m`; other hypotheses retained, net value `0` at both
qualities so the strict leg fails), with qualified
`#print axioms` for both. Declaration count corrected to 13
(11 before, +2). Status remains PARTIAL; no label upgrade. These
additions were not compiled locally; CI is the verdict.
