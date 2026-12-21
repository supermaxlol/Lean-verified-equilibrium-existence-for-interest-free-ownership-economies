# Stage 1228: UnequalPatienceComputeVoting — patience gives the retaken vote its direction

**Status: PARTIAL.** Binary ballot `{lo, 1}`, sincere share-weighted
voting, supplied prices and menu. Integrated in v2.31, compiled in the library; CI is the
integrated library build. This is milestone D's named core: the retaken vote
of Stage 1227 with saving weights equal to the patience profile
`β` (Stage 1122 `kappa_pinned`), so differential saving feeds back
into the rule.

## What is proved

`PatienceVote` is issue size `γ`, ballot low rule `lo`, patience
profile `β` and initial shares `x0`; `toRepeated` is the Stage 1227
repeated vote at saving weights `β` and share weights;
`patientSet` is the maximal-patience types.

- `patience_path`: shares stay on the simplex, positive shares stay
  positive, the voted rule is the share-weighted vote on current
  shares and always on the ballot, each step is saving at patience
  weights then issuance at the voted rule, the patient set is
  nonempty, and saving weights reproducing the owners' saving shares
  at positive shares are `β` up to a positive scale
  (`kappa_pinned`).
- `concentration_under_retaken_vote`: the dichotomy is on the
  realised rule path. Pro rata from some date on transports Stage
  1181 `patient_concentration` along the tail: the uniquely most
  patient share tends to one, every other share to zero, monotone
  from that date. A rule bounded by `lamBar < 1` from some date on
  with `γ > 0` holds every share above the grant floor at `lamBar`
  (`floor_pos`) and no share tends to zero. Constant pro rata is
  the Stage 903 `less_patient_vanishes` regression.
- `eventual_rule_capture`: crossing one half is absorbing — weight
  above the equal share then beats weight below it forever, the
  vote is pro rata at every later date, the patient share never
  falls back, and concentration completes. **Correction to the
  design:** the stated trigger "initially above the mean" is false;
  `grant_floor_protects_rule` is a region where the patient type is
  above the equal share forever and the grant rule wins every date.
  The exact absorbing trigger proved here is the one-half crossing.
- `grant_floor_protects_rule`: with at least three holders, spread
  `card I * β j ≤ β i` for `j ≠ i`, threshold
  `card I * (1 + γ) < 2 * (card I - 1) * (1 - lo) * γ`, and every
  other holder initially below the equal share with the patient
  type below one half, the vote is `lo` at every date, the region
  is preserved (`below_invariant` plus the spread bound on the
  saving step), every share keeps the grant floor, and eventual
  pro-rata capture never happens. The threshold is exact for the
  floor bound; sharpness of the spread condition is named open.
- `feedback_speed`: for a holder behind after saving, the share
  ratio to the patient type is weakly decreasing in the issuance
  rule, with exact unnormalised difference
  `(s i - s j) * γ * (lam2 - lam1) * (1 + γ) / card I`; along the
  path the ratio falls by at most the patience ratio `β j / β i`
  per date, exactly that factor on pro-rata dates, less under a
  grant. Two economies differing only in `lo` are ordered after one
  date. A multi-date comparison of diverging paths is not claimed.
- `equal_patience_regression`: constant `β` recovers the frozen
  vote of Stages 1127/1181 (`frozen_regressions`,
  `vote_weights_follow` content), the path is Stage 1181
  `sharePath` at the date-0 voted rule, and `patientSet` is
  everyone. Worked example continuing the Stage 1186 lineage:
  `β = ![1/2, 5/6]`, `γ = 1`, `lo = 0`, equal shares — pro rata at
  date 0, shares `![3/8, 5/8]` at date 1, pro rata every date,
  patient share tends to one.
- `captured_rule_incidence`: past the crossing the grant leg
  `(1 - lamAt t) * γ` is zero and holder loss at the no-arbitrage
  price is zero (`pstar_one`); on grant dates the loss is the
  positive grant value (Stage 1145 `grant_vote_transfers`).
  Aggregate saving `aggPatience β (x t)` tends to `β i`, strictly
  above population mean patience when anyone is less patient:
  effective patience is selected by the vote dynamics.
- `patience_captures_rule` (NEGATIVE): patience `![1, 1, 3]`,
  `γ = 1`, `lo = 0`, shares `![3/10, 3/10, 2/5]` vote the grant
  rule at date 0 (`saving_flips_vote`) and pro rata at every later
  date (Stage 1227 `flip_dynamics`); the equal grant is voted away
  permanently and the patient share tends to one, although every
  date's vote is sincere and share-weighted. Majority rule at each
  date does not imply majority benefit over dates.
- `no_interior_governance_steady_state` (NEGATIVE): with unequal
  patience, constant interior shares under a constant voted rule
  force the grant rule `lo < 1` and the issuance floor (Stage 1181
  `no_interior_stationary_unequal`, `stationary_distribution`); a
  constant interior retaken-vote path votes `lo` at every date.
  Floor-regime fixed-point existence is characterised, not proved.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `patience_path` applied by name at
  `witnessPatience` (two owners, `γ = 1`, `lo = 0`,
  `β = ![1, 2]`, equal shares `1 / 2`); simplex at every date,
  owner `1` in the patient set, patient set nonempty.
- `hx0_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same vote with initial shares
  `1` each, dropping the named hypothesis `hx0`
  (`VotedOwnership.Simplex p.x0`); shares sum to `2`, date-`0` path
  off the simplex, patience still positive. Third NEGATIVE
  boundary. Label remains **PARTIAL**; declarations 12 before, 16
  after (1 structure, 4 definitions, 11 theorems);
  manifest/axiom-log counts follow CI confirmation.

## Supplied versus derived

Supplied: patience profile, ballot `{lo, 1}` and its menu, issue
size `γ`, initial shares, sincere share-weighted voting, value
paths on the incidence leg. Derived: the two-regime dichotomy, the
one-half absorbing crossing, the protection threshold, the feedback
sign and exact ratio factor, incidence limits, and the three
boundaries. Ownership, vote weight and rule are kept distinct
throughout: shares `x t`, weights equal to shares, rule `lamAt t`
on the ballot.

## Imports

Stage 1227 `RepeatedComputeIssuanceVoting`, Stage 1181
`UnequalPatienceComputeGE`, `OwnerWeights`, `VotedOwnership`,
`ConstrainedShares`, `GrantKeepsEveryone`, `NoGrantConcentration`,
`GovernedEconomy`, `ComputeGovernance`, `NoArbitrageIssue`. Stage
956 `top_takes_all` is not imported: it carries a `DecidableEq`
hypothesis and Stage 1181 `patient_concentration` is the same
content without it. All section-implicit citations supply named
arguments (`patient_concentration`, `kappa_pinned`,
`less_patient_vanishes` is explicit, `grant_vote_transfers`,
`stationary_distribution`, `no_interior_stationary_unequal`,
`frozen_regressions`).

## Limits

Binary ballot; strategic voting over the future rule is open
(Stage 883); who sets the ballot is Stage 1230; coalitions at the
produced weights are Stage 1229; general equilibrium assembly is
Wave 10. The protection threshold is sufficient, with sharpness of
the spread condition open. Manifest, lakefile and axiom-log entries
follow CI confirmation at the wave boundary; the next release gate
is v2.35 after Stage 1236.
