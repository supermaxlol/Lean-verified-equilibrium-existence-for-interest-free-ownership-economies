# Stage 1236: SeparationOfComputePowers: no single participant controls evidence, payment, audit, appeal and amendment

**Status: PARTIAL.** Restricted assembly in the Stage 1216/1226
form. Separation is proved as a property of a supplied role
assignment, with each gate leg carried in quantified form; it is
not a general equilibrium existence theorem with endogenous rules
(Wave 10, Stage 1244), and it does not prove that separated
assignments arise or persist. Integrated in v2.31, compiled in the library; CI is the
integrated library build. Manifest, lakefile and axiom-log entries follow CI
confirmation at the v2.35 gate.

## What is proved

Stages 1227–1235 endogenised rule-setting across dates. Each stage
priced one gate; this stage separates the gatekeepers. Role
distinctness previously existed only constructively, and
`PrimaryEscrow.Terms` allows full coincidence of issuer, custodian,
verifier and resolver. `Powers` makes the assignment an object —
evidence as an attester set, payment, audit and appeal as single
holders, amendment as a coalition: and `Separated` is the
conjunction that the payment, audit and appeal holders sit outside
the evidence set and are pairwise distinct. Amendment separation
is stated through decisiveness (no singleton decisive at the
amendment quota), not set disjointness, because amendment power is
a coalition. Every clause of `Separated` is used; there is no
decorative separation.

- `separated_assignment_consequences_and_gate_legs`: under `Separated`, no single
  actor holds evidence, payment, audit and appeal together; every
  attester differs from the other three holders; no holder amends
  alone when no singleton is decisive at the amendment quota
  (Stage 1230 `Amends`, entrenched form); and each leg's gate is
  carried quantified: attestation floor at every attester count
  (Stage 1221 `attestation_floor`), escrow gates blocking release
  before the released phase (Stage 1223 `gates_block_release`),
  the exact deterrence budget (Stage 1220
  `deterrence_budget_exact`), and the arbiter honesty threshold
  `wrong ≤ honest ↔ b ≤ q * S` (Stage 418 `honest_iff`). The
  bribery cost of capturing the separated powers is the sum of the
  leg bounds (`briberyCost`), exact: capturing all costs at least
  the sum of capturing each.
- `coincidence_costs`: each pairwise coincidence with its channel.
  Escrow terms with issuer, custodian, verifier and resolver all
  one actor are valid terms: coincidence is permitted by the
  type; gate revocation and release pause are payment vetoes with
  funds and validity untouched (Stage 1223 `gates_are_vetoes`);
  refunds are not repeatable and disputes do not block them
  (`EscrowFundingBridge`); an auditor-arbiter at zero audit
  probability strictly prefers the wrong ruling at any positive
  bribe (`flat_fee_corruptible`: audit suppression plus appeal
  denial in one actor); certified evidence need not be true
  (`EvidenceGate.certified_not_true`, retained metering boundary);
  an attester inside an amendment-decisive coalition amends the
  gate rules entrenched, exhibited at weights `![3/5, 1/5, 1/5]`;
  a controller with stake `1 / 10` and benefit `1` extracts
  against a value loss of `5` at every date (Stage 1232).
- `separation_cost_incidence`: separation is not free. Stage 1226
  integrated since design time, so its cost-share form is used
  directly: institutional cost is evidence plus audit budget plus
  delay buffer plus attestation buffer, booked once; its share of
  receipts is stated; the audit budget sits inside it under
  non-negative components; zero cost gives zero share; and any
  holder/operator split at share `s` exhausts it exactly,
  `s * cost + (1 - s) * cost = cost`, with larger shares bearing
  weakly more. Who pays is a choice with named incidence; that
  someone pays is not.
- `acceptance_tests_wave9`: nine quantified legs, table below.
- `worked_example_governance`: patience `![1, 1, 3]`, `γ = 1`,
  `lo = 0`, shares `![3/10, 3/10, 2/5]`; grant at date `0`,
  shares `![1/4, 1/4, 1/2]` at date `1`, pro rata from date `1`;
  cap `2 / 5` at quota `1 / 2` holds on `![3/5, 1/5, 1/5]` with
  no decisive singleton; the large holder amends entrenched alone
  at amendment quota `1 / 2`, version `0 → 1`; required audit
  `1 / 4` and deterrence spend `1 / 4` on the one-job market
  (gain `1`, penalty `4`, unit cost `1`); separated assignment
  over five actors (evidence `{0, 1}`, payment `2`, audit `3`,
  appeal `4`, amendment `{0, 1, 2}`); bribery sum
  `2 * (1 + 2) + 1 / 4 + (1 / 4) * 8 = 33 / 4`; arbiter honest at
  bribe `2`, audit probability `1 / 4`, stake `8`. Computed by
  unfolding and `norm_num`, with capture and cap legs cited.
- `regressions`: equal patience with separated roles recovers the
  frozen voted rule (Stages 1127/1145 through Stage 1228
  `equal_patience_regression`); a single actor with all powers
  recovers `uncapped_dictator` and `fee_capture`; zero
  institutional cost recovers the Wave 8 supplied-rule assembly
  form through the Stage 1226 cost share, arbiter honest at the
  threshold.
- `boundaries_wave9` (NEGATIVE): the nine wave boundaries in
  quantified headline form: retaken vote flips forever (1227),
  patience captures the rule (1228), blocking minority veto at
  `![2, 2, 3]`, quota `2 / 3` (1229), amendment capture with
  audit budget halving to zero (1230), splitting evades the cap
  exactly (1231), extraction persists at stake `1 / 10` (1232),
  access control is control under a holding cap (1233), appeal
  theatre (1234), contingency is not commitment (1235).
- `separation_not_stability` (NEGATIVE): a separated assignment
  over four actors today, alongside Stage 1228 dynamics where the
  most patient type's share tends to `1`, the rule is pro rata
  from date `1`, and the patient type eventually decides alone at
  quota `2 / 3` (Stage 1229 `coalition_dynamics`). Separation of
  powers today does not separate tomorrow's.

## Acceptance table

| Stage | Leg in `acceptance_tests_wave9` | Source |
|---|---|---|
| 1227 | Retaken path on the simplex, rule on the ballot `{lo, 1}` at every date | `vote_path_simplex` |
| 1228 | Capture/floor dichotomy: crossing `1 / 2` absorbs into pro rata; grant-floor region keeps `lo` every date | `eventual_rule_capture`, `grant_floor_protects_rule` |
| 1229 | Blocking iff weight at least `(1 - q)` of total; minimal winning coalition inside any decisive set | `blocking_characterisation`, `minimal_winning_exists` |
| 1230 | Amendment increments version by exactly one | `amendment_validity` |
| 1231 | Cap holds along the capped-weight path, no decisive singleton at any date | `cap_holds_along_path` |
| 1232 | Extraction profitable iff audit below required rate; deterrence spend exact | `extraction_equilibrium` |
| 1233 | Excluded holder's share diluted geometrically, `(κ / (1 + g)) ^ n` bound | `exclusion_incidence` |
| 1234 | Arbiter honest iff bribe at most audit probability times stake | `arbiter_incentives_governance` |
| 1235 | Statewise-optimal contingent constitution weakly dominates every constant at state prices | `value_of_contingency` |

## Assumptions, supplied objects, limits

Supplied: the role assignment, quotas, parameters, prices, the
ballot `{lo, 1}`, the identity assignment, and the agenda (which
amendments and actions are proposed). Derived: single-actor
impossibility under separation, coincidence channels, cost
incidence, acceptance, the worked example.

Not claimed, retained open: agenda-setting power; strategic voting
over the future rule; identity uniqueness in the world (splitting
results are given an identity assignment; no Sybil machinery
exists in the repo); power indices (decisive and blocking sets are
characterised, no Shapley/Banzhaf index is computed); general
equilibrium existence with production and endogenous rules (Stage
1244, expected PARTIAL); metering truth (`certified_not_true`,
Stage 1221 `quorum_not_truth` retained); role rotation and capture
of the assignment itself over dates (`separation_not_stability`
exhibits the failure, no stability theorem is claimed); a.s. ruin.
Interest-free discipline throughout: separation allocates
recognition, payment, audit, appeal and amendment power; no fixed
interest-bearing claim is introduced, and controller fees and
private benefits are transfers with named incidence.

## Design corrections and adaptations

- Stages 1225/1226 are integrated in `formal/` since design time, so
  `separation_cost_incidence` uses the Stage 1226
  `institutionalCost` / `costShare` form directly rather than
  Stage 1149 lines, and the zero-cost regression runs through
  `institutional_cost_share`.
- The bribery sum is stated as `briberyCost`, the sum of the three
  leg bounds with the exact lower-bound form (capturing all costs
  at least the sum of the leg bounds), rather than a single
  capture-price theorem no integrated stage states; the attestation
  leg bound itself is Stage 1221 `bribery_bound`, carried in the
  Stage 1226 acceptance form in the design and priced concretely
  in the worked example (`2 * (1 + 2)`).
- Amendment separation is the no-singleton-decisive hypothesis at
  the amendment quota, named in the theorem, since amendment
  power is a coalition; `Separated` itself carries only the
  evidence/payment/audit/appeal clauses, each used.
- Acceptance and boundary legs are headline quantified forms the
  assembly consumes, in the Stage 1216/1226 precedent, not
  transcriptions of every conjunct of the cited theorems.

## Imports

Stages 1227–1235 (`RepeatedComputeIssuanceVoting`,
`UnequalPatienceComputeVoting`, `ComputeGovernanceCoalitions`,
`ComputeConstitutionalAmendments`, `DynamicOwnershipVoteCaps`,
`ComputeControllerPrivateBenefits`,
`ComputeParticipationAccessGovernance`, `ComputeGovernanceAppeals`,
`StateContingentComputeGovernance`), Stages 1220–1223 and 1226
(`ComputeAuditBudgetEquilibrium`,
`ComputeCommonModeAttestationEquilibrium`,
`ComputeEscrowReserveWaterfall`,
`ESCDerivedComputeFinanceEquilibrium`), `PrimaryEscrow`,
`EscrowFundingBridge`, `ArbiterIncentives`, `EvidenceGate`
(`EvidenceGate.Gate` qualified against `PrimaryEscrow.Gate`),
`ComputeGovernance`, `ControlRights`, `VotingPower`,
`VotedOwnership`, `HeterogeneousIssuance`,
`StateContingentComputeClaims`. All citations verified by grep
against `formal/`; named arguments supplied on section-implicit
citations throughout.

13 declarations: `Powers`, `Separated`, `briberyCost`, and ten
theorems, each with `#print axioms`. No sorry/admit, no variable
named with the lambda symbol, structure fields each on their own
line with their own type.

## Batch F hollow audit

PARTIAL supplied-assignment result. Separation is a property of a supplied role assignment. Arising or persistence of separated assignments in equilibrium is OPEN. Exact hollow legs: distinctness conjuncts project the supplied Separated definition. Gate legs do not mention the assignment. Bribery cost is defined as sum of supplied leg bounds. Capture cost theorem is OPEN.

## Backfill witness/NEGATIVE (not compiled)

Added `witness_separated_assignment_backfill`, applying
`separated_assignment_consequences_and_gate_legs` by name at a
concrete separated assignment over four actors with equal weights,
entrenched amendment and no singleton decisive, and
`negative_separated_assignment_without_hsep_backfill`, the same
model with one actor holding every power, dropping the single
named hypothesis `hsep` (entrenched amendment and no-dictator kept)
so the single-actor conclusion fails. Additions only, no weakening
and no label upgrade: status remains PARTIAL. Corrected
declaration count: 13 (11 before this backfill). Not compiled
locally; CI is the verdict.
