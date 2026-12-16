# Stage 1285 — IssuanceFloorFixedPoint

**Label: PARTIAL.**

## Correction on record

The roadmap sentence "interior stationary shares exist iff the
issuance floor binds all types" is false as literally stated, in
both directions. Equal patience gives interior stationary shares
with no floor at all (`equal_patience_counterexample`), and the
floor never literally binds at an interior stationary point
(`floor_never_binds_interior`; equality iff `β i * x i = 0`,
`floor_eq_iff`). "Binds" is replaced by "the grant leg is active:
`γ > 0 ∧ lam < 1`". This follows the design's corrected iff.

## Results

- `interior_stationary_iff_constant_rule` (headline correction):
  at constant `(γ, lam)`, an interior stationary split exists iff
  patience is equal or the grant leg is active. Assembly of
  Stage 1122 `OwnerWeights.interior_stationary_iff`, Stage 967
  `ManySaverBoundary.issue_id`, and Stage 992
  `PatienceConverge.joint_converges`; constant-rule theory is
  cited, not re-proved. Scope is the issuance instrument only: a
  positive levy is a second route to interiority at `lam = 1`
  (Stage 1261 `LeviesAndInheritance.levy_interior_limit`), so the
  iff is not "floor or nothing" across instruments.
- `unique_stationary_iff`: with at least two holders, uniqueness
  of the stationary split iff the grant leg is active
  (`ManySaverBoundary.not_unique`,
  `ManySaverInvariant.exists_unique_fixed`).
- `floor_never_binds_interior` (NEGATIVE) and `floor_eq_iff`:
  strict floor inequality at interior stationary splits; equality
  exactly for zero saving term.
- `governance_fixed_point_iff` (headline, new): unequal patience,
  `γ > 0`, `0 ≤ lo < 1`, `ss` the unique grant split at
  `lam = lo`: an interior endogenous-rule steady state
  `x = stepK γ (votedRule lo x x) β x` exists iff
  `above ss ss < below ss ss`, and then it is `ss` uniquely.
  Route: Stage 1228 `no_interior_governance_steady_state` forces
  the rule to `lo`; uniqueness forces `x = ss`.
  `capped_governance_fixed_point` is the joined Stage 1257 form
  under a non-binding cap (`lamUsed_agreement`); a binding cap is
  excluded (Stage 1257 `vote_cap_changes_rule`).
- `pure_fixed_point_may_not_exist` (NEGATIVE): Fin 2 witness
  below; no interior governance steady state despite the active
  grant leg. Two holders with share weights can never vote the
  grant rule in strictly.
- `mixed_correspondence_not_closed_graph` (NEGATIVE): the mixed
  ballot correspondence (`mixedBallot`) has no closed graph, so
  Kakutani does not apply to the exact vote. Counterexample
  `![1/3, 2/5, 4/15]` approached by
  `![1/3 - ε, 2/5, 4/15 + ε]`; the discontinuity is the
  equal-share membership filter.
- `smoothed_vote_fixed_point`: supplied continuous rule map into
  `[lo, 1]` has a stationary split by Brouwer on the simplex
  (Stage 1277 `FixedPointToolkit.brouwer_interface`, packaging
  after Stage 885). Interiority only under the named extra
  hypothesis `γ > 0 ∧ lamOf x < 1` at the fixed point. Smoothing
  is a supplied design choice; vote consistency of smoothing
  limits is not claimed.
- `floor_fixed_point_regressions`: constant smoothed rule,
  `lo = 1` no-interior under unequal patience, equal-patience
  interior at full pro rata.

## Non-vacuity witnesses

- Fin 3 (`governance_witness_fin3`): `β = ![5/6, 1/2, 1/2]`,
  `γ = 36/19`, `lo = 0`, `ss = ![2/5, 3/10, 3/10]`. Simplex,
  positivity, grant stationarity, `above = 2/5 < 3/5 = below`,
  floor `12/55` strictly below every share, and stationarity
  under its own voted rule are all proved by computation.
- Fin 2 (`pure_fixed_point_may_not_exist`):
  `β = ![1/2, 5/6]`, `γ = 1/3`, `lo = 0`, grant split
  `![1/4, 3/4]`, `above = 3/4 > 1/4 = below`, floor `1/8`;
  non-existence via the headline iff.
- Equal patience (`equal_patience_counterexample`):
  `β = ![2/3, 2/3]`, `lam = 1`, `x = ![3/4, 1/4]`, floor `0`.

## Supplied vs derived

Supplied: patience `β`, constant `γ`, ballot `lo`, vote weights
(shares; capped in the joined form), and the smoothed rule map
`lamOf` with its range. Derived: the iff characterisations,
floor strictness, governance fixed-point condition, both
NEGATIVEs, smoothed existence.

## Limits

Constant `(γ, lam)` regime throughout. The joined economy's
issuance rate is state-dependent (Stage 1257 `gammaIOf`) and
date-varying grant-regime convergence is open (Stages 1259,
1263); nothing is transferred to that regime silently. No
designed minimum-share floor with projection (no such object in
the base), no strategic voting, no smoothing-limit vote
consistency.

## Verification

Not compiled locally; CI compiles the integrated library. Citations were
grep-verified against `formal/`: `VotedOwnership.issue/below/
above/votedRule/equal_part_positive/Simplex`,
`ConstrainedShares.stepK/saveStep/saveStep_nonneg`,
`OwnerWeights.interior_stationary_iff/issue_one`,
`ManySaverBoundary.issue_id/not_unique`,
`ManySaverInvariant.exists_unique_fixed/step_simplex`,
`PatienceConverge.joint_converges`,
`GrantSaving.weight_pos`,
`UnequalPatienceComputeVoting.no_interior_governance_steady_state/
PatienceVote`, `OwnershipShareMap.shareSuccessor/
lamUsed_agreement`, `FixedPointToolkit.brouwer_interface`.
Manifest/lakefile/axiom-log entries follow CI confirmation.
