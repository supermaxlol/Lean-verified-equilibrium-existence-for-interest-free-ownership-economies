# Stage 1221: ComputeCommonModeAttestationEquilibrium — attestation safety under correlation

**Status: PARTIAL.** Floor, quorum boundary, equilibrium multiplicity,
bribery bound, reputation threshold and buffer consequence proved for a
supplied attestation regime. Integrated in v2.31, compiled in the library; CI compiles the integrated library. Wave 8 (ESC events to financeable cash flows); no release gate
follows this stage — the next gate is v2.35 after Stage 1236.

## What is proved

Stages 1218–1220 priced evidence quality, appeals and audit. This stage
prices the attesters. An `AttestationRegime` carries the authorised set,
quorum `k`, common-mode failure mass `c`, idiosyncratic error rate `e`,
and reward/slash/gain of the stake-slash reporting game;
`jointError r n = c + (1 - c) e^n`. Recognised is not settled and settled
is not truth; every gate is costed with incidence (reward and slash are
paid by someone, stake is locked up, challenge delay is priced in
Stage 1219, and the bribery bound names who can buy recognition and at
what price). Who sets quorum, reward and slash is Wave 9 governance.

- `attestation_floor`: joint error is at least `c` at every attester
  count and converges to `c` (Stage 1143 `common_mode_floor`); at `c = 0`
  it recovers vanishing independent error (`independent_meters`,
  `all_wrong_vanishes`, `independent_all_wrong`); in finite state form
  the common-shock mass lower-bounds the wrong-recognition mass
  (`CorrelatedAttesters.common_error_floor`).
- `quorum_truth_conditions`: fewer dishonest authorised attesters than
  the quorum makes a certified figure true (`EvidenceGate.quorum_truth`)
  and an admitted event happened (`EvidenceAdmission.honest_quorum_true`);
  contradictory quorums are impossible only above half
  (`QuorumConsistency.no_contradiction`) and exist whenever `2k ≤ card`
  (`contradiction_possible`) — a hard combinatorial boundary.
- `attester_equilibrium`: truthful and collusive reporting are both
  equilibria (`StakeSlash.truthful_equilibrium`,
  `collusive_equilibrium`) — multiplicity stated, selection supplied.
  A pivotal attester's payoff difference is exactly the private gain
  (`PivotalAttester.pivotal_diff`); negative gain breaks truth at
  unanimity (`truth_fails`). Challenge rounds restore strict truth
  dominance (`ChallengeRound.truth_dominant`) and coalition-proofness
  (`CoalitionChallenge.coalition_proof`), at the Stage 1219 delay cost.
- `bribery_bound`: bribing a dishonest quorum of size `k` costs at least
  `k * (reward + slash)` in aggregate, and any budget strictly above
  that bound funds an explicit profitable bribe (Stage 855
  `bribe_proof_iff` at liar count `k`). Unchallenged collusion persists
  when the challenger reward does not cover bond plus cost, at any stake
  (`unchallenged_collusion_persists`); the challenge pays exactly when it
  does (`ChallengeRound.challenge_pays`). Recognition is secure only up
  to `k * (reward + slash)` of extractable value.
- `reputation_leg`: reputation value `δg / (1 - δ)`
  (`ReputationAttestation.honest_value`) deters exactly when it covers
  the one-shot gain (`reputation_deters`), grows with patience
  (`patience_helps`), and is worth nothing to the myopic
  (`myopic_fails`). Reputation substitutes for stake only for the
  patient, with the threshold exact.
- `floor_priced_into_receipts`: at positive common-mode mass the floor
  is positive at every count, a quorum-recognised false job settles
  `price` into receipts (Stage B1 `false_job_funds`), and a net path
  losing at least the floor-scaled price `c * price` each date needs a
  buffer of at least horizon times that amount (Stage B2
  `bufferNeeded_ge_of_losses`). This is Stage 1225's haircut input: the
  financeability buffer carries a recognition-risk term bounded below
  through the floor.
- `more_attesters_not_more_safety` (NEGATIVE): at any `c > 0`, joint
  error stays at or above `c` at every count, converges to `c`, and does
  not converge to zero; the shrinkable part is exactly `(1 - c) e^n`.
  Headcount is not decentralisation when failure is shared.
- `quorum_not_truth` (NEGATIVE): an on-time authorised quorum recognises
  a false job, the triggered book owes its price (Stage 1143
  `authorised_threshold_admits_and_pays`), settlement pays it into receipts exactly as a
  real job (Stage B1 `false_job_funds`), and certification without an
  honest quorum does not imply truth (`EvidenceGate.certified_not_true`).
  The gate certifies reports, never the world.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `attestation_floor` applied by name at
  two authorised attesters, quorum `2`, common-mode mass `1 / 4`,
  idiosyncratic error `1 / 2`, reward `3`, slash `5`, gain `-1`,
  uniform mass `1 / 2` on two states, shock set `{0}` inside the
  full wrong set; floor, limit, product and shock-mass legs stated.
- `hc1_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same regime except common-mode
  mass `2`, dropping the named hypothesis `hc1`
  (`r.commonMode ≤ 1`); the floor leg fails at zero attesters
  (joint error `1 < 2`). Third NEGATIVE boundary, after
  `more_attesters_not_more_safety` and `quorum_not_truth`. Label
  remains **PARTIAL**, aligned with the formal header;
  manifest/axiom-log counts follow CI confirmation.

## Supplied vs derived

Supplied: attester set and authorised subset, quorum, correlation
structure (`c`, `e`), reward, slash, private gain, challenge rule,
honest/dishonest counts where stated, metering history and dispute
record in the receipts legs. Derived: joint-error floor and limit,
quorum truth conditions and boundary, equilibrium multiplicity, bribery
bound and converse, reputation threshold, buffer consequence.

## Corrections to the design

- The Stage 855 equilibrium-price forms (`equilibrium_bribe_bound`,
  `bribery_breaks_under_low_stake`) are stated here at an abstract
  briber budget `B` via their engine `bribe_proof_iff`, rather than
  transcribed with the Stage 846 price types (`val`, `blockD`) and
  their heavy section variables. The bound and its converse are the
  same statements with extractable value named `B`; this is the form
  Stage 1225's haircut consumes.
- The buffer leg of `floor_priced_into_receipts` takes the per-date
  loss floor `c * price` as an explicit hypothesis on the net path and
  derives the buffer bound from it; no stage yet derives that loss path
  from the error floor itself, and none is claimed here.
- Declaration count is 12 (1 structure, 1 definition, 10 theorems)
  after the backfill witness/NEGATIVE pair; it was 10 (1 structure,
  1 definition, 8 theorems), inside the design's 9–11, before that
  pair.

## Not claimed

Endogenous attester entry, correlation formation, selection between the
truthful and collusive equilibria, governance of quorum/reward/slash
(Wave 9), truthful metering, or any number about a real economy.
Stage 1216 is not cited. Manifest, lakefile root and axiom-log entries
follow CI confirmation.
