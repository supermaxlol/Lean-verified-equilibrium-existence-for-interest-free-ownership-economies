# Stage 1338: EndogenousParticipationAndVoting

**Status: PARTIAL.** Milestone 5 (endogenous governance), closure
target 1338. Module: `EndogenousParticipationAndVoting.lean`
(700 lines, 51 declarations, qualified `#print axioms` per
declaration). Not compiled locally: the landed base modules have no
prebuilt oleans in this workspace, so citations are grep-verified
against exact names and signatures in `lean-work/formal/` and the
module must pass the integration build before any PROVED label.

## Built on

- Stage 1227 `RepeatedComputeIssuanceVoting`: `RepeatedVote`,
  `votePath`, `lamAt`, `vote_path_simplex`, `retaken_vote_step` —
  the retaken vote on dated shares.
- Stage 1228 `UnequalPatienceComputeVoting`: `PatienceVote`,
  `patience_path`, `eventual_rule_capture`,
  `no_interior_governance_steady_state` — patience-weighted votes
  and capture, specialised through the Stage 1265 patience rule.
- Stage 1229 `ComputeGovernanceCoalitions`: `Blocking`,
  `MinimalWinning`, `blocking_characterisation`,
  `minimal_winning_exists`, `blocking_minority_veto` — applied at
  effective (participation) weights, with named section-implicit
  arguments `(ι := I) (w := effectiveWeights e) (q := e.rule.quota)
  (S := S)`.
- Stage 1265 `VotingRulesOnMenu`: `VotingRule`, `majorityRule`,
  `supermajorityRule`, `cappedRule`, `patienceRule`, `Beats`,
  `Unbeaten`, `beats_irrefl`, `supermajority_monotone`,
  `rule_choice_not_chosen` — the rule interface the effective rule
  instantiates; `Beats` is the carrying relation.
- Stage 1285 `IssuanceFloorFixedPoint`: `floorOf`,
  `governance_fixed_point_iff`, `smoothed_vote_fixed_point`,
  `governance_witness_fin3`, `pure_fixed_point_may_not_exist` —
  the endogenous-rule fixed point, smoothed leg and failure
  witness, applied with named `(I := I)`.
- Stage 1081 `VotingPower`: `weight`, `Decisive`, `quota_proper`.

## What is derived here

Participation itself: `participates e i` is `cost i < gain e i`,
gain being the challenger-minus-status-quo payoff difference
(`participates_iff_net_gain`, `participant_prefers`). The supporter
set, effective weights (participant votes its Stage 1265 rule
weight at its ownership shares, non-participant zero;
`majority_effective_weight`, `patience_effective_weight`), the
effective rule, and carrying as Stage 1265 `Beats` at that rule
(`carries_iff`, `supporter_decisive_carries`,
`no_participation_no_carry`, `full_participation_recovers`,
`opposite_not_both_carry`). Dated turnout monotonicity under rising
gains and falling costs (`dated_participation_monotone`). Blocking
and minimal-winning structure under abstention
(`blocking_iff_effective`, `minimal_winning_under_abstention`).
The endogenous-rule steady state characterisation at this interface
(`endogenous_rule_fixed_point`, `smoothed_rule_fixed_point`).

## Supplied vs derived

| Item | Supplied | Derived |
|---|---|---|
| Voting rule and quota | Stage 1265 rule; rule choice unendogenised (`rule_choice_not_chosen`) | Effective rule at participation weights |
| Ownership shares at the vote | Shares and non-negativity | Participant vote weight from shares via the rule |
| Payoffs over constitutions | Payoff function, status quo, challenger | Gain, net gain, strict preference of participants |
| Participation | Costs only | Participation, participant set, supporter set |
| Turnout over time | Dated gain and cost paths | Participant-set monotonicity under improving terms |
| Coalition structure | Quota | Blocking iff and minimal winning cores at effective weights |
| Endogenous rule | Patience, issue size, ballot low rule, grant split and uniqueness, any smoothing | Fixed-point existence iff grant split votes grant; uniqueness of steady state |
| Canonical path binding | Gain/cost paths as supplied interface (Stage 1317 state not imported) | Nothing — named open gap |

## NEGATIVE

- `abstention_amplifies_decisiveness`: carrying under participation
  does not imply `Beats` at full ownership weights. Witness shares
  `![2/5, 2/5, 1/5]`, only owner 0 participates, effective total
  `2/5`, challenger carries; no strictly preferring coalition is
  decisive at full majority weights.
- `share_alone_not_participation`: same share, rule and payoffs,
  cost `0` participates and cost `2` abstains against gain `1`.
- `pure_fixed_point_may_fail`: Stage 1285 two-holder witness
  restated — the exact-ballot endogenous-rule fixed point need not
  exist with the grant leg active.

## Non-vacuity witness

`participation_witness`: `Fin 3`, shares `![2/5, 2/5, 1/5]` on the
simplex, participant set `{0}`, effective total `2/5` against full
total `1`, challenger carries under participation and does not
beat the status quo at full majority weights, owner 0 gain `1` at
cost `0`.

## Open gap

Payoff and cost paths are not derived from the canonical
equilibrium path (Stage 1317 state, Stage 1339 feedback);
participation is a threshold rule, not a strategic turnout
equilibrium with pivotality beliefs; the voting rule itself is not
chosen by the participation process.

## Not claimed

Ownership share alone determines participation; carrying under
participation implies beating at full weights; the pure
endogenous-rule fixed point always exists; the rule is
endogenised; turnout is strategically optimal rather than
threshold-rational at supplied costs.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `participation_witness` applies the carrying characterisation through `witness_carries` on three holders.

NEGATIVE. `abstention_amplifies_decisiveness`, `share_alone_not_participation`, and `pure_fixed_point_may_fail` are the negatives.

OPEN remainder. The voting rule and quota remain supplied.

Backfill recheck (2026-12-21): no `Witness1338` module; the pair is
already in `formal/EndogenousParticipationAndVoting.lean`
(700 lines, 51 declarations, 51 qualified `#print axioms`).
`participation_witness` is the concrete `Fin 3` model (shares
`![2/5, 2/5, 1/5]`, participant set `{0}`, effective total `2 / 5`,
gain `1` at cost `0`) and reaches the headline characterisation
`carries_iff` by name through `witness_carries`
(`rw [carries_iff]`); principal NEGATIVE
`share_alone_not_participation` drops the cost-below-gain condition
on the same share/rule/payoffs — cost `0` participates, cost `2`
against gain `1` abstains — with
`abstention_amplifies_decisiveness` dropping full participation.
Three NEGATIVEs in total, as listed above. Label remains PARTIAL,
not upgraded. This recheck was note-only and not compiled locally;
no compile verdict is claimed for this round.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
