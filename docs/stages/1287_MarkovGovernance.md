# Stage 1287 — MarkovGovernance

**Label: PARTIAL.** Stationary voting equilibrium over a finite menu on an
infinite horizon, in the landed adoption form (Stages 1253/1265/1268), not
ballot-game Markov-perfect equilibrium (OPEN, named in the module header:
no ballot/aggregation primitive, no mixed-Nash machinery in the base).

## Results

- `BeatsG`, `StatusQuoBeats`, `kernelOf`, `valueOp`,
  `MixedStationaryVotingEquilibrium`: abstract finite state space `G`,
  supplied agenda `prop`, weights/quota at the status-quo state, abstract
  payoff. Mixed `p` is an agenda/coalition randomisation device, not holder
  mixed strategies; mixing is over adoption lotteries on visited menu items,
  never a midpoint constitution (`no_fake_convexity` respected).
- `beatsG_regression`: constant weights, quota 1/2 = Stage 1265
  `VotingRulesOnMenu.Beats` under `majorityRule`.
- `beats_not_both_ways`: quota ≥ 1/2 ⇒ proposal and status quo cannot both
  beat (Stage 1265 `quota_proper`); this makes best responses nonempty.
- `stationary_value_exists_unique`: unique continuation value for
  `0 ≤ β < 1`, value iteration converges (Stage 258
  `blackwell_fixed_point`, affine operator, no maximisation).
- `mixed_stationary_equilibrium_exists` (headline): quotas ≥ 1/2,
  non-negative weights, payoff bound `B` ⇒ mixed stationary voting
  equilibrium exists. Kakutani (Stage 1277 interface) on the joint
  adoption-cube × value-box; joint formulation avoids continuity of `V` in
  `p`. **Strengthened hypotheses for release notes:** `β < 1`, `q ≥ 1/2`.
- `invariant_law_of_equilibrium`: equilibrium kernel has an invariant law
  (Stage 1110 `exists_stationary` cited). Derived leg only.
- `pure_equilibrium_of_prop_id`: status-quo agenda ⇒ pure `p = 0`.
  Pure existence in general OPEN, named; non-existence not claimed.
- NEGATIVE `beta_one_no_value`: `β = 1`, unit payoff, `V = 1 + V` — no value.
- NEGATIVE `equilibrium_not_unique`: constant payoff, swapping agenda,
  `p = 0` and `p = 1` both equilibria.
- NEGATIVE `invariant_law_not_equilibrium`: identity kernel, uniform law
  stationary, decisive beater exists, adoption zero.

## Non-vacuity witness

`markov_governance_witness`: Stage 1267's three-cycle abstracted to
`Fin 3`, `β = 1/2`, quotas 1/2, weights 1/3, payoff bound `B = 2` — every
headline hypothesis discharged numerically. Cyclic pure equilibrium
`p ≡ 1`, values computed (`V A 0 = 18/7`), adoption coalitions verified
state by state; status-quo rule shown beaten at its own value `2·pay`.

## Supplied / derived

Supplied: state space/menu, agenda, weights, quotas, payoff, shares
(fixed interface), `β`, randomisation device, payoff bound.
Derived: continuation value, self-consistent adoption rule, invariant law.

## Not claimed

Ballot-game equilibrium; pure existence in general; uniqueness; invariant
law as equilibrium or path settling; generated shares; `β = 1` or
quota < 1/2. Manifest/lakefile/axiom-log entries follow CI confirmation.

## Priority 1 and 3 fix

NEGATIVE added. `beats_both_ways_below_quota_NEGATIVE` drops only the quota bound. Below one half, both directions can beat at once. Status remains PARTIAL.

## Stricter audit fix

New theorem: `not_beatsG_self`. No state beats itself at non-negative weights and quota.
New NEGATIVE: `empty_decisive_negative_quota_NEGATIVE`. Empty coalition is decisive at quota `-1`.
Both directions then beat vacuously. Non-negative quota is essential.
New theorem: `invariant_law_moves_of_adopt`. Nonzero adoption gives nonzero kernel move.
Witness now applies headline existence theorem at cycle numbers.
Witness excludes `p = 0` for every equilibrium on cycle data.
Witness exports invariant law with kernel move probability one from state `0` to state `2`.
Pure existence in general stays OPEN. Uniqueness is not claimed.

## Backfill NEGATIVE

Check-first: the witness was already present —
`markov_governance_witness` applies
`mixed_stationary_equilibrium_exists` by name at the Fin 3
cycle numbers. The landed NEGATIVEs drop hypotheses of the
value and quota legs (`beta_one_no_value`,
`beats_both_ways_below_quota_NEGATIVE`), not of the headline
existence theorem in the witness model, so added
`mixed_stationary_equilibrium_beta_one_NEGATIVE`: same
weights `1/3`, quotas `1/2`, agenda `cyclePropG`, payoff
`cyclePayG` and bound `B = 2`, dropping only
`hβ1 : β < 1` at `β = 1`, with `hw`, `hq`, `hβ`, `hB0` and
`hB` exported as still holding. No mixed stationary voting
equilibrium exists on this data at `β = 1`: the value
equation forces `p 0 > 0` from the first holder column and
`V 0 1 = V 2 1 < V 1 1` from the second, against
`p 2 * (V 2 1 - V 1 1) = 1` with `p 2 ≥ 0`. Discounting is
essential to existence, not only to the value leg. Label
remains PARTIAL; pure existence in general and ballot-game
equilibrium remain OPEN; no upgrade. Not compiled in this
round; CI is the verdict.
