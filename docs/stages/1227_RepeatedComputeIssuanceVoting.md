# Stage 1227: RepeatedComputeIssuanceVoting: the vote retaken every date

**Status: PARTIAL.** Binary ballot `{lo, 1}` with supplied vote
weights, saving weights and menu; prices and enterprise values on
the settlement and priced legs are supplied paths. Integrated, not
compiled; CI compiles the integrated library. This stage opens Wave 9
(governance); the next release gate is v2.35 after Stage 1236.

## What is proved

Stages 1127 and 1145 chose the issuance rule once and equal patience
froze it. Here the vote is retaken every date: owners vote on
current shares with supplied weights `wt`, saving at supplied
weights `saveW t` moves the shares, and issuance at the winning rule
`lamAt v t` follows. `RepeatedVote` is issue size `γ`, ballot low
rule `lo`, saving weights, vote weights and initial shares;
`votePath` is the joint share path. Three paths are distinct:
Stage 891 `votedPath` (issuance only, vote frozen), Stage 1181
`sharePath` (saving, constant rule), and `votePath` (both move).
This is the spine Stages 1228–1231 consume.

- `vote_path_simplex`: with an always-positive saver, shares stay on
  the simplex and that saver's share stays positive at every date;
  `lamAt v t ∈ {lo, 1}` always; the equal-grant floor
  (`equal_part_floor`) holds at the date-varying rule, and a grant
  date (`γ > 0`, `lamAt v t < 1`) makes every share positive next
  date (`equal_part_positive`).
- `retaken_vote_step`: one step is saving then issuance at the voted
  rule; the low rule wins exactly when weight below the equal share
  beats weight above it, in weight form and in Stage 891's
  pairwise-support form (`low_beats_iff`/`high_beats_iff` at each
  date). The rule is a function of the current share distribution
  only: no memory, no agenda state; that restriction is supplied.
- `frozen_regressions`: (a) equal saving weights with share weights
  recover the issuance-only path exactly (`votePath = votedPath`)
  and the retaken vote is constant (`share_rule_frozen`); (b) the
  same path is Stage 1181 `sharePath` at the date-0 voted rule, with
  the vote constant along it by `vote_weights_follow`: the equal
  patience regression; (c) degenerate ballot `lo = 1` recovers
  `sharePath` at rule 1. Equal patience is exactly what freezes the
  retaken vote.
- `flip_dynamics`: the Stage 1127/1181 three-owner counterexample
  (`saving_flips_vote`) as a path: `γ = 1`, `lo = 0`, saving weights
  `![1, 1, 3]`, shares `![3/10, 3/10, 2/5]` vote grant at date 0
  and pro rata at date 1 (`![1/4, 1/4, 1/2]`), and the flip is
  absorbing under that continuation: the large holder's share stays
  at or above one half, the small holders at or below one quarter,
  so pro rata wins every later date.
- `settlement_date_varying`: each date's issue splits into sold
  units `lamAt v t * γ` and granted units `(1 - lamAt v t) * γ`;
  existing holders lose exactly the grant's value
  `V0 t - pstar = (1 - lamAt v t) * γ * pstar`
  (`dilution_equals_grant`, Stage 1145 `grant_vote_transfers`
  date-indexed), strictly positive exactly on grant dates, zero on
  pro-rata dates. Cumulative holder loss is the sum of dated grant
  values; cumulative share change telescopes to closing minus
  opening shares (`Finset.sum_range_sub'`).
- `priced_repeated_issue`: joining Stage 1208 per date, sufficient
  subscriber cash clears each date's issue at the no-arbitrage price
  with zero subscriber gain and proceeds the sold fraction at that
  price (`issue_clears_at_pstar`), whatever rule was voted; off that
  price the signed transfer occurs and gains sum to zero
  (`off_price_transfer_signed`). Rule choice and price fairness are
  independent margins.
- `retaken_vote_not_stable` (NEGATIVE): alternating supplied saving
  weights (`![1, 1, 3]` on even dates, `![6/5, 6/5, 4/5]` on odd)
  make the share-weighted vote flip every date forever, period two,
  although every date's vote is sincere. No date-0 vote binds later
  dates once saving moves the shares.
- `vote_not_funding` (NEGATIVE): pro rata at every date with zero
  saving and zero retained cash subscribes zero, clears no positive
  issue (Stage 1207), and funds zero investment (Stage 1213
  `price_signal_not_capacity`). Winning the vote creates no cash.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `vote_path_simplex` applied by name
  at `witnessVote` (two owners, `γ = 1`, `lo = 0`, saving weights
  `1`, share weights, equal shares `1 / 2`); date-`1` simplex,
  owner `0` positive, rule on the ballot.
- `hx0_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same vote with initial shares
  `1` each, dropping the named hypothesis `hx0`
  (`VotedOwnership.Simplex v.x0`); shares sum to `2`, date-`0` path
  off the simplex. Third NEGATIVE boundary. Label remains
  **PARTIAL**; declarations 11 before, 15 after (1 structure,
  4 definitions, 10 theorems); manifest/axiom-log counts follow CI
  confirmation.

## Supplied versus derived

Supplied: ballot `{lo, 1}` and its menu, vote-weight function `wt`,
saving weights `saveW t`, issue size `γ`, initial shares, and the
value/cash paths `V0 t`, `cash t` on the priced legs. Derived: path
existence and simplex property, step characterisation, frozen
regressions, flip and cycle dynamics, settlement split and priced
legs. Unequal patience as the direction of the retaken vote is
Stage 1228; coalitions are Stage 1229; who sets the ballot is
Stage 1230; general equilibrium assembly is Wave 10.

## Design corrections and adaptations

- Saving weights are named `saveW`, not the design's `κ`, per the
  design's own rename instruction (vote cap `κ` arrives in
  Stage 1231).
- Stage 1127 `governed_vote_constant` and `governed_settlement` are
  statements about a Stage 1024 economy equilibrium, not about a
  share path, so they are cited in prose; their share-path content
  is proved here as `frozen_regressions` (b) via Stage 1181
  `vote_weights_follow` and as `settlement_date_varying`.
- The design's cumulative telescope "against share changes" is
  stated as two exact identities, not one: cumulative grant value
  sums dated terms, and cumulative share change telescopes. A joint
  identity is false, because the saving step moves shares with no
  grant; the module says so.
- `flip_dynamics` continuation is constant saving weights
  `![1, 1, 3]` at `γ = 1`, `lo = 0`; absorbing is proved, not
  assumed, via the one-half invariant. The return continuation is
  the NEGATIVE's alternating weights, so both continuations the
  design asked about are exhibited, in the two theorems.

## Imports and citations

`VotedOwnership`, `ConstrainedShares`, `ShareWeightedVoting`,
`GovernedEconomy`, `UnequalPatienceComputeGE`, `ComputeGovernance`,
`ComputeEquityIssueClearing`, `ComputeSecondaryOwnershipMarket`,
`EndogenousComputeSubscriptions`, `NoArbitrageIssue`,
`StrategicIssuance`, `FirmComputeInvestmentFunding`. Every cited
name and signature was verified by grep against `formal/`; named
arguments are supplied on section-implicit citations
(`equal_weights_keep` `c`/`x`, `vote_weights_follow`
`γ`/`lam`/`lo`/`c`/`β`/`x0`, `saving_flips_vote` `lo`,
`grant_vote_transfers` `V0`/`γ`/`lam`, `card_pos_real` `I`). All
imports are used by name.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
defeq `show` unfoldings of `votePath`/`lamAt` against the
`set`-bound example votes in `flip_dynamics` and
`retaken_vote_not_stable` (projections `v.γ`, `v.lo`, `v.wt`,
`v.saveW t` reducing to the literal fields); `obtain` destructuring
the `let`-form conclusion of `saving_flips_vote`; concrete
`below`/`above` filter computations on `![1/4, 1/4, 1/2]` by the
`simp [sum_filter, Fin.sum_univ_three]` pattern copied from Stage
1127; `Finset.sum_range_sub'` exact form for the share telescope;
`share_rule_frozen` cited at `wt = id` against its `(fun s => s)`
statement (defeq, may need a `show`); anonymous-constructor
flattening in the multi-leg conjunctions. Proofs are otherwise
direct citations, induction, and elementary arithmetic; no statement
gaps known. Manifest, lakefile and axiom-log entries follow CI
confirmation.
