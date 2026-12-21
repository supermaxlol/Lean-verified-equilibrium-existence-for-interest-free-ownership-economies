# Stage 1343: AdversarialEvidenceAndTruth

**Status: PARTIAL.** Present in `formal/` and listed as a
`lakefile.toml` root (integrated in v2.32). This backfill round
verified the existing witness+NEGATIVE pair by reading only, made
no formal change, and did not compile locally; CI (the integrated
library build) is the compile verdict.

## Target

Closure map (Milestone 6, ESC finance): 1343 AdversarialEvidenceAndTruth,
partial — base 1143 adversarial evidence, 1218–1221 quality/appeals/audit/
attestation, draft 1301 audit bound. Gap: metering truth boundary stated in
the canonical economy; audit-bound proof (paper track P3). This draft states
the boundary at one package over the landed subsystem records and proves the
audit bound. Binding to the Stage 1317 canonical state awaits its integration
(1317 is itself a stage integrated in v2.32 and is not imported).

## Module

`AdversarialEvidenceAndTruth.lean`, 977 lines, 33 declarations
(1 structure, 6 defs, 26 theorems), 33 qualified
`#print axioms` lines matching the declarations in order.
No `sorry`/`admit` by text search. Imports only landed
modules: `AdversarialComputeEvidence` (1143),
`EndogenousComputeEvidenceQuality` (1218),
`DynamicComputeRecognitionAppeals` (1219), `ComputeAuditBudgetEquilibrium`
(1220), `ComputeCommonModeAttestationEquilibrium` (1221),
`EvidenceMechanism` (821), `ClaimsIncentive` (805), `EvidenceGate` (428).
Every cited name and signature was checked against the landed files; legs
compose the landed theorems rather than restating their proofs.

## Headline

`truth_boundary_one_package`: at one `TruthPackage` tuple (1218
`EvidenceChoice`, 1219 `AppealProcess`, 1220 `AuditMarket`, 1221
`AttestationRegime`, read at one quality/benefit/penalty/allocation/counts) —
accepted claims and false-accept exposure fall as quality rises, false-claim
gain at the chosen quality is nonpositive, an optimal quality exists, residual
appeal error is antitone and vanishes in rounds, deterrence spend is exact,
least-cost and inside budget with leakage zero at required rates, joint error
floors at the common-mode mass, converges to it and does not vanish,
false-accept rate is strictly positive below the corner, and total error mass
(joint error + false-accept rate + residual error) is at or above the
common-mode mass and strictly positive. Deterrence is bought; truth is not.

Audit bound (P3): `audit_bound_iff` (single-job deterrence iff audit rate
≥ `price / F`), `below_audit_bound_leaks` (sharpness, scalable leakage),
`audit_bound_monotone`, `audit_bound_exact_at_package` (required rate = bound
job by job, leakage form, exact budget threshold).

## Supplied vs derived

| Supplied (not derived here) | Derived here |
|---|---|
| Error technology: base rates `a`, `b`, cost schedule, common-mode mass, idiosyncratic rate, appeal survival factor and delay cost | Joint boundary at one package joining all four landed records |
| Gains, penalty, unit cost, budget, allocation | Audit-bound equivalence, sharpness and monotonicity |
| Quorum, authorised set, reward, slash, attester gain | Error-mass floor, antitonicity in attesters/rounds, both limits |
| Quality and lower quality, benefit, quality penalty, counts | Leakage zero at required rates; witness values |
| Landed legs 1143, 1218–1221, 821, 805, 428 | Composition only; no landed proof duplicated |

## NEGATIVE

- `quality_not_truth_at_package` — false-accept rate positive below the
  corner; certification without an honest quorum is not truth.
- `perfect_evidence_not_free_at_package` — zero false accepts and zero false
  rejects cannot hold together; corner net value strictly lower.
- `more_attesters_not_truth` — error mass converges to a positive limit.
- `short_budget_cheats_at_package` — profitable cheating at unbounded scale
  under a short budget, spend still incurred.
- `audit_not_self_financing_at_package` — spend positive, nothing collected.
- `recognition_not_truth_at_package` — colluding quorum gets an undone job
  recognised and paid.
- `appeals_delay_and_uncorrecting_rounds` — delay breaks financeability at
  fixed subscriptions; uncorrecting rounds leave residual error unchanged.

## Witness

`witnessPackage` (Fin 2 jobs, Fin 3 attesters) with
`witness_values_and_hypotheses`: quality `3/4`, false-accept `1/8`,
false-reject `3/16`, net evidence value `257/40`, false-claim gain `-3/2`,
joint error `17/80` at 3 attesters, residual `1/40` after 3 rounds, error
mass `29/80` above floor `1/10`, required rate and audit bound `1/2` per job,
leakage zero, spend `1/2` inside budget `1`. The headline is applied to the
witness in the proof, so every headline hypothesis is discharged with numbers.

## Open remainders

- Canonical-state binding: package is over landed subsystem records; reading
  it off the Stage 1317 state awaits 1317 integration.
- Metering truth: error technology is supplied, not derived from physical
  metering.
- Endogenous attester entry, correlation formation, strategic meter design:
  not derived (correlation and payoffs supplied, as in 1221).
- Collectability of fines/slashes: not addressed (as in 1143/1220).
- Draft 1301 is not imported (stage integrated in v2.32); its audit-bound content is
  proved here directly from 1143/1220 instead.

## Not claimed

Recognition is truth at any quality, quorum size or appeal length; more
attesters of the same kind give safety; optimal evidence eliminates error;
any number about a real meter, audit market or attester set.

## CI risks (first compile is CI)

- Transitive names relied on without direct import: `EvidenceEconomy`
  (via 1218), `FormationLedgerCore` (via 1219), `EscPrimitives`,
  `EvidenceAdmission`, `RightsObligations`, `ComputeEventStateContracts`
  (via 1143), `AdversarialEvidenceGE`, `ChallengeRound`,
  `CoalitionChallenge` (via 1221). If any is not re-exported transitively,
  add the direct import.
- Witness `norm_num [witnessPackage, …]` unfolding of nested structure
  projections, and `continuous_id.div_const 10` accepted definitionally as
  continuity of the witness cost schedule.
- `simpa [jointError]` limit transport in `errorMass_floor_and_limits`;
  `Tendsto.add_const` / `tendsto_const_nhds.add` limit shapes.
- Mathlib lemma names: `div_le_iff₀`, `div_le_div_iff₀`, `div_mul_cancel₀`,
  `pow_le_one₀`, `Fin.sum_univ_two`, `tendsto_nhds_unique`.
- Anonymous-constructor obtain patterns against the landed conjunctions
  (component counts checked against landed signatures by reading, not by
  compiling).
- Possible unused-variable linter warnings on headline hypotheses consumed
  only through legs.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `witness_values_and_hypotheses` already applies `truth_boundary_one_package` at the concrete package.

NEGATIVE. Seven package negatives are listed above, covering quality, cost, attesters, audit finance, recognition, and appeals.

OPEN remainder. Evidence hypotheses remain supplied as a package.
