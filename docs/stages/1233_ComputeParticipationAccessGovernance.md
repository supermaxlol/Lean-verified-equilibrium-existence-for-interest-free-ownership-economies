# Stage 1233: ComputeParticipationAccessGovernance — who controls the boundary

**Status: PARTIAL.** Admission, exclusion, rationing and exit are
stated as governance decisions — decisive coalition at a stated
quota, versioned in the Stage 1230 form — with incidence derived
from the proved consequences in Stages 356/357, 1062, 1157, 1198,
1207, 1210, 1221, 1229, 1230 and 1231. Identity assignment, quotas,
thresholds and admission preferences are supplied. Draft, not yet
compiled; CI compiles the integrated library.

## What is proved

Earlier stages supplied the boundary: authorised attesters `auth`
(1062), issuance access set (356/357), rationing rule (1207), pool
participation (1198), operator active set (1157). This stage
governs the boundary itself. Three margins are kept distinct and
every theorem states which moves: **attest** (whose reports count),
**subscribe** (who may take up primary issuance), **operate** (who
is in the active set). Access is conversion power at the boundary:
whoever controls admission controls who can turn work into
ownership.

- `AccessRegime` / `AdmitsVote` / `applyAccess`: authorised set,
  subscriber set, decision quota, version, each field on its own
  line; a coalition carries an access decision when decisive at
  the regime quota (1081); applying one increments the version by
  exactly one and preserves the quota (1230 form).
- `admission_decision_form` (attest): decision form and
  versioning; unauthorised reports ignored before and after the
  change (`unauthorised_ignored` at both sets); an on-time
  authorised quorum recognises any event (`false_recognised` —
  admitting a dishonest attester re-opens the channel), an honest
  quorum certifies only truth (`honest_quorum_true`); joint
  attestation error stays at or above the common-mode floor at
  every attester count (1221 `attestation_floor`), so widening
  `auth` never buys error below the floor.
- `exclusion_incidence` (subscribe): excluded holder receives only
  the equal part (`excluded_step`); geometric share decay under
  pro-rata issuance (`excluded_dilution`, rate `κ / (1 + g)`);
  floor protection under a grant rule (`excluded_floor`,
  `excluded_floor_eventually`); full-access regression
  (`full_access_prorata`); singleton decisive along the path iff
  share exceeds quota — exclusion from subscription is eventual
  exclusion from governance at the stated rate.
- `access_trap_governed` (subscribe, operate): below threshold
  `θ` the excluded never re-qualify by saving alone (`trapped`,
  `trapped_decay`, and non-membership in the access set at every
  later date); escape exactly when the grant floor level exceeds
  `θ` (`escape`); otherwise the admission vote is the only exit,
  and a blocking coalition (1229 `Blocking`) makes the trap
  permanent since its complement cannot decide. Entry is rent
  against entry cost plus financeability (1157 `entry_threshold`);
  the salvage/entry-cost gap is a hysteresis band
  (`hysteresis_band`) — the active set is path-dependent
  governance, not a price.
- `rationing_rule_governed` (subscribe): both rules allocate
  exactly the cap; non-owner positive under pro-rata, zero under
  priority-to-owners (1207 `rationing_rule_incidence`);
  post-subscription shares sum to one, positive iff positive
  subscriber (`post_subscription_shares`). Priority is
  self-entrenching: the owner coalition holds the whole cap under
  priority allocation, hence is decisive at the resulting weights
  at every quota below one.
- `participation_margin` (subscribe, pool joined): participation
  is exactly a premium bound (1198
  `participation_iff_premium_bound`); worst risks excluded at the
  pooled premium, restored by risk-rating
  (`voluntary_pool_excludes_worst_risks`, at `Fin 1` unit mass).
  Compounded exclusion exhibited: out of the pool and rationed to
  zero under priority, positive under pro-rata. Countervailing
  fractional/pooled access with exact conditions
  (`fractional_access`, `whole_unit_excludes`, `pooled_access`
  via 1207 `fractional_access_leg`).
- `exit_rights_form` (exit): NAV exit honoured iff reserve covers
  exits plus loss share (`ReserveExit.honoured_iff`); short
  reserve gives a run incentive (`run_incentive`); full run
  cannot be paid at NAV (`full_run_fails`). Lock-up is a 1230
  constitutional act (decisive coalition, version incremented)
  repricing shares into illiquidity at unchanged value: positive
  equity value funds no spending at zero cash (1210
  `value_not_liquidity`).
- `access_control_is_control` (NEGATIVE): three holders, equal
  weights `1 / 3`, quota `1 / 2` — egalitarian shares, Stage 1231
  cap holds at `κ = 1 / 3`, no singleton decisive — and `{0, 1}`
  is decisive, excludes holder `2` from attester and subscriber
  sets by a versioned change, after which `2`'s reports cannot
  affect recognition and the remaining quorum recognises any
  on-time event. Decentralised votes, centralised boundary.
- `exclusion_without_expropriation` (NEGATIVE): no shares or cash
  taken — share strictly positive every date — yet under pro-rata
  issuance at floor saving rate, share and vote weight tend to
  zero and the holder is eventually not decisive alone at any
  positive quota. Dilution arithmetic, every step valid.

## Assumptions and imports

Imports: `EvidenceAdmission` (1062), `HeterogeneousIssuance`
(356/357), `LongRunOwnership`, `AccessFinance`,
`EndogenousComputeSubscriptions` (1207),
`VoluntaryComputeRiskPool` (1198), `ComputeOperatorEntryExit`
(1157), `ReserveExit`, `VotingPower` (1081),
`ComputeGovernanceCoalitions` (1229),
`ComputeConstitutionalAmendments` (1230),
`ComputeCommonModeAttestationEquilibrium` (1221),
`RiskAdjustedComputeEquityValuation` (1210),
`DynamicOwnershipVoteCaps` (1231). Section-implicit citations
supply named arguments throughout (`H := ι` on the 356/357 and
trap citations, `S := ι` / `S := Fin 1` on pool and valuation
citations, `J/F/S/T/j/r/Sub/R/xs` on the 1157 citations,
`ρ/ℓ/e/φ` on `ReserveExit`, `A/Ω/shock/wrong` on 1221,
`auth/k/w/t/r/r'/e` on 1062). Shared definition names between
`HeterogeneousIssuance` and `LongRunOwnership` (`path`, `step`,
`post`, `above` is LongRun-only) are fully qualified everywhere;
neither namespace is opened.

Supplied: identity assignment, initial regime, quotas, thresholds,
admission preferences, saving-rate paths and bounds. Derived:
decision form, incidence rates, trap permanence under blocking,
rationing entrenchment, compounded exclusion, exit pricing.

## Limits and adaptations

- Identity uniqueness in the world is not claimed (cardinal
  honesty constraint, shared with 1231): splitting/exclusion
  arithmetic is proved given an identity assignment; no stage
  proves a person cannot obtain two identities.
- The excluded operator's Stage 1217 ledger receipts are not
  restated; attest-margin legs run through 1062 recognition,
  which is what feeds receipts. `ComputeEventRevenueLedger` is
  not imported.
- Vote-weight-follows-share is stated at abstract path weights
  (singleton decisive iff share above quota at shares summing to
  one) rather than importing the Stage 1227 vote path; it slots
  onto `votePath` weights without restatement.
- The operate margin is not a field of `AccessRegime`: entry must
  also be financeable, priced via 1157 in
  `access_trap_governed`, not decided by quota alone.
- `DynamicOwnershipVoteCaps` (1231) is imported for the cap leg
  of the NEGATIVE exhibit, beyond the design's import list; 1231
  has landed since design time.
- Admission preferences and coalition formation around the vote
  are supplied, not modelled (1234 appeals next). No claim that
  any quota, threshold or authorised set is right, or that
  exclusion is illegitimate.

Manifest, lakefile and axiom-log entries follow CI confirmation.
