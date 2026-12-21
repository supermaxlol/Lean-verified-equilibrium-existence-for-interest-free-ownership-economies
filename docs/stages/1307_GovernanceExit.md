# Stage 1307 — Governance exit

Label: **PARTIAL**, principal NEGATIVE.
16 declarations, each with qualified `#print axioms`.
Module: `GovernanceExit.lean` (draft; CI compiles the integrated library --
local oleans cover only a few modules, import chain not built).

## Question

A worse constitution has two escape routes: amend it away, or
leave it. Stages 1303–1306 priced leaving; Stages 1267/1269/1289
proved a status-quo supermajority stabilises amendment. This
stage joins them: quota lock plus exit cost closes both channels
at once, and the safeguard that stops cycling protects a bad
incumbent. Stability is not quality.

## Results

- `BothChannelsClosed` — challenger does not beat incumbent at
  the supermajority rule, and every holder stays against exit to
  the challenger arrangement (Stage 1303 `Stays`).
- `both_channels_closed` — shares sum to one, floor `f`, quota
  in `[1 - f, 1)` (Stage 1289 `floor_quota_lock`), a named
  blocker who does not strictly prefer the challenger, gains at
  most exit costs ⇒ both channels closed, non-paralysing, no
  coalition missing one holder decisive. Blocker is essential:
  a unanimous challenger amends at any quota below one.
- `safeguarded_choice_stays` — Stage 1269
  `safeguards_stable_choice` plus universal staying from every
  safeguarded constitution (stated for all menu members, since
  the stable choice is existential).
- NEGATIVE `safeguard_protects_incumbent` — Fin 3 equal shares,
  quota `3/4`, incumbent `![10, 12, 10]`, challenger
  `![11, 11, 11]`, exit cost `2`: strict majority prefers the
  challenger, aggregate higher (`33 > 32`), majority coalition
  weight `2/3` not decisive at `3/4` (strict decisiveness,
  Stage 1081), majority gain `1 < 2` locked in, incumbent
  unbeaten on the two-constitution menu, whole electorate still
  decisive. Load-bearing exhibits: quota `1/2` ⇒ same coalition
  beats incumbent; exit cost `1/2` ⇒ same majority leaves.
  Stage 1267 `supermajority_stable_choice` applies on the same
  menu — the cycle-stopping quota is the incumbent-protecting
  quota.
- `exit_threat_disciplines` — decisive coalition, each gain
  above exit cost ⇒ challenger beats incumbent and each member
  leaves. Exact complement condition, not a general claim.
- `illiquidityExitCost`, `illiquidity_exit_cost_pos`,
  `illiquidity_locks_in` — endogenous cost from Stage 1033
  fire-sale shortfall (`run_incentive`, via Stage 1233
  `exit_rights_form`): gap `(1 - ℓ) - fireStay ρ ℓ e φ`,
  positive in the shortfall regime, computed `7/40` at
  `ρ = 1/10, ℓ = 1/20, e = 1/5, φ = 1/2`, locking in a gain of
  `1/10` with no supplied switching cost.
- `cycle_bias_with_exit_cost` — Stage 1267
  `stability_is_status_quo_bias` transported and quantified:
  holders `0, 2` gain `1` each from A over B, locked in at B at
  exit cost `2`.
- `governance_exit_witness` — all hypotheses of
  `both_channels_closed` discharged at exhibit numbers, gains
  `1, -1, 1` computed.

## Design witness correction, stated plainly

The design witness (incumbent 10, challenger 11, cost 2, quota
3/4, Fin 3 equal shares) cannot have all three holders prefer
the challenger: unanimity is decisive at any quota below one,
so amendment would pass. The exhibit keeps 10/11/2/3/4 for the
majority holders `0, 2` and gives holder `1` incumbent payoff
`12` against challenger `11` — the blocker the general theorem
names. Majority and aggregate both still rank the incumbent
below the challenger.

## Built on

Stage 1303 (`ExitPrimitive`), Stage 1289 (`Entrenchment`),
Stage 1269 (`ConstitutionalSafeguards`), Stage 1267
(`AmendmentCycles`), Stage 1233
(`ComputeParticipationAccessGovernance.exit_rights_form`),
Stage 1033 (`ReserveExit`), Stage 1265 (`VotingRulesOnMenu`),
Stage 1081 (`VotingPower`). All citations grep-verified in
`formal/` (1303 in drafts); named arguments on section-implicit
citations (`floor_quota_lock (I := I)`,
`safeguards_stable_choice (I := I)`,
`supermajority_stable_choice (I := Fin 3)`,
`decisive_mono (ι := I)`, `exit_rights_form (ι := I)`).

## Supplied vs derived

Status remains **PARTIAL**, principal NEGATIVE: the two-channel
statement and the exhibit are proved as stated; the menu, payoff
channels, shares, floor maintenance and (outside the illiquidity
leg) the exit cost are supplied primitives.

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Payoff channel `pay`, constitutions `c`, `c'`, shares `x` with `∑ i, x i = 1`, floor `f` with `f ≤ x i`, quota `q` in `[1 - f, 1)`, blocker with `pay c' blocker ≤ pay c blocker`, exit costs with every gain at most cost | Supplied | Hypotheses of `both_channels_closed`; the blocker is named and load-bearing, not hidden |
| Quota lock: non-paralysing, no coalition missing one holder decisive | Derived (cited) | Stage 1289 `floor_quota_lock`; cited, not re-derived |
| `BothChannelsClosed` and both channels closed (amendment fails and every holder stays) | Derived | Definition and composition proved here from the supplied hypotheses, the Stage 1289 lock and Stage 1303 `Stays` |
| Menu, safeguards `sg`, shares `x` nonneg, stabilising floor hypothesis, safeguarded menu nonempty, outside values `vOut`, exit costs, staying from every safeguarded constitution | Supplied | Hypotheses of `safeguarded_choice_stays`; staying is assumed for all menu members because the stable choice is existential and its identity is not pinned |
| Existence of an unbeaten safeguarded constitution | Derived (cited) | Stage 1269 `safeguards_stable_choice`; cited, not re-derived. Unbeaten-plus-nobody-leaves for that choice is derived here |
| Decisive coalition `S`, memberwise strict preference for the challenger, memberwise gain above exit cost | Supplied | Hypotheses of `exit_threat_disciplines` |
| Challenger beats incumbent and each coalition member leaves | Derived | Proved here; exact complement condition only, not a general discipline claim |
| Reserve parameters `ρ`, `ℓ`, `e`, `φ` and the shortfall regime (`ρ - ℓ < e * (1 - ℓ)`, `0 < φ < 1`, `e < 1`) | Supplied | Hypotheses of `illiquidity_exit_cost_pos`; outside the shortfall regime the sign of the gap is not claimed |
| Fire-sale stayer value `fireStay` and the run-incentive shortfall fact | Derived (cited) | Stage 1033 `run_incentive` / `example_run`, in the form carried by Stage 1233 `exit_rights_form`; cited, not re-derived |
| `illiquidityExitCost` gap `(1 - ℓ) - fireStay ρ ℓ e φ`, its positivity in the shortfall regime, value `7/40` at the exhibit parameters, lock-in of a gain of `1/10` | Derived | Defined and proved/computed here; this leg's exit cost is endogenous, with no supplied switching cost |
| Exhibit numbers: `Fin 3` equal shares, quota `3/4`, incumbent `![10, 12, 10]`, challenger `![11, 11, 11]`, exit cost `2` (load-bearing variants quota `1/2`, exit cost `1/2`) | Supplied (exhibit) | Chosen numbers, blocker included as stated above; majority/aggregate preference, amendment failure and exit failure at those numbers are derived in `safeguard_protects_incumbent` and `governance_exit_witness` |
| Cycle-stopping quota and status-quo bias facts transported in `cycle_bias_with_exit_cost` | Derived (cited) | Stage 1267 `supermajority_stable_choice` / `stability_is_status_quo_bias`; transported and quantified with exit cost here, not re-derived |
| Join to Stage 1268 `EndogenousAccess` (`accessSuccessor` / `accessPath`) | Remainder — not done | Stage 1268 is not imported or cited in this stage; see the explicit statement below |
| Right quota or exit cost, general welfare sign of safeguards, discipline outside the stated coalition condition, population dynamics / entry-exit of types | Remainder | Not derived here; population dynamics remain open as Stage 1260 states, and capstone 1308 composes the channels without merging them |

Explicit statement on Stage 1268: the join between this stage's
governance-exit channel and Stage 1268's `EndogenousAccess`
preference-based access recursion (`accessSuccessor` / `accessPath`)
has **not** been done. The two channels are kept separate in this
stage — no import, citation or identification lemma connects them —
and joining or identifying them is a named remainder, not a result
of this stage. Nothing here asserts that the amendment/exit lock
above is the same object as the access recursion, or that either
implies the other.

## Not claimed

Any particular quota or exit cost is right; stability under a
safeguard is welfare-improving or -reducing in general (1267's
cycle is the counterweight); exit threats discipline outside
the stated coalition condition; population dynamics or entry/
exit of types (open, Stage 1260). Capstone 1308 composes the
four channels without merging them.

## Risks for CI

Not compiled. Fix-forward spots: `Beats`/`supermajorityRule`
defeq unfolding in `both_channels_closed` and
`exit_threat_disciplines` (weights `id`, quota field);
`norm_num` matrix-entry reduction in `govPay`/`cyclePay`
exhibits; `Fin.sum_univ_three` aggregate leg; empty-coalition
leg of unbeaten proof; `exit_rights_form` component index
`.2.1`; unused-import lint (all nine imports cited by qualified
name).

## Backfill audit (routine, additions only)

The thematic witness/NEGATIVE pair was already present
(`governance_exit_witness`, `safeguard_protects_incumbent`,
whose load-bearing exhibits drop quota/cost in substance), but
no witness applying `both_channels_closed` by name together
with a same-model NEGATIVE dropping one named hypothesis was
explicit as a pair. Added, additions only, no weakening and
no label upgrade (still PARTIAL, principal NEGATIVE):
`both_channels_closed_witness_1307` applies
`both_channels_closed` by name at the exhibit model;
`negative_drop_hqlo_1307` drops the named hypothesis `hqlo`
at quota `1 / 2` (majority coalition beats the incumbent, so
the channels are not both closed). Each carries a qualified
`#print axioms`. Declaration count above corrected from 14
to 16. Not compiled locally; CI is the verdict.
