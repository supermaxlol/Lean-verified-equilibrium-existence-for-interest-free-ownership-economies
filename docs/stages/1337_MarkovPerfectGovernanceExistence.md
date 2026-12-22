# Stage 1337: MarkovPerfectGovernanceExistence

**Status: PARTIAL.** Ballot Markov-perfect existence OPEN; pure
adoption-form existence in general OPEN. Adoption-form stationary
equilibrium existence is bound from Stage 1287, cycles retained from
Stage 1288, finite-horizon backward induction bound from Stage 1266.

## Built on

- Stage 1287 `MarkovGovernance`: `BeatsG`, `StatusQuoBeats`,
  `kernelOf`, `valueOp`, `MixedStationaryVotingEquilibrium`,
  `mixed_stationary_equilibrium_exists`,
  `stationary_value_exists_unique`, `invariant_law_of_equilibrium`,
  `pure_equilibrium_of_prop_id`, `beta_one_no_value`,
  `equilibrium_not_unique`, `invariant_law_not_equilibrium`,
  `cyclePayG`, `cyclePropG`, `cycleValueG`,
  `markov_governance_witness`.
- Stage 1288 `InfiniteAmendmentCycles`: `cycleValueβ`, `cyclePath`,
  `cycle_is_stationary_equilibrium`,
  `no_constant_successor_equilibrium`,
  `stationary_law_not_stability`.
- Stage 1266 `AmendmentBackwardInduction`: `GovernanceGame`,
  `govValue`, `govPath`, `SubgamePerfect`,
  `backward_induction_exists`, `agenda_dependence`.

## Supplied vs derived

| Item | Supplied | Derived here / cited |
|---|---|---|
| State space, agenda proposal, weights, quotas, payoff, discount | yes, `GovernanceData` fields | n/a |
| Payoff bound `B`, admissibility hypotheses | yes, `AdmissibleData` fields | discharged numerically on `cycleData` |
| Mixed adoption equilibrium `(p, V)` | no | cited, Stage 1287 headline via `admissible_equilibrium_exists` |
| Invariant law of equilibrium kernel | no | cited, Stage 1287 / Stage 1110 |
| Value bound `\|V\| ≤ B / (1 − β)` | no | derived, `equilibrium_value_bound` |
| Same adoption rule ⇒ same value | no | cited uniqueness, Stage 1287 |
| Kernel non-negative, rows sum to one | no | derived, `kernel_nonneg`, `kernel_row_sum` |
| Interior adoption ⇒ neither side beats | no | derived, `adoption_dichotomy` |
| Pure equilibrium, status-quo agenda | agenda supplied as `id` | cited, Stage 1287 |
| Pure cyclic equilibrium, all discounts; no constant equilibrium; path never settles | cycle data from Stages 1267/1287 | cited, Stage 1288 |
| Finite-horizon subgame-perfect path and payoff sum | `GovernanceGame`, initial in-menu pair | cited, Stage 1266 `backward_induction_exists` |
| Ballot game, aggregation successor, ballot payoff | yes, `BallotGame` fields, no aggregation primitive in base | n/a |
| Pure ballot Markov-perfect equilibrium | stated as `PureBallotMarkovPerfect` | existence OPEN; refuted in general by matching pennies |
| Ballot realisation of an adoption equilibrium | ballots and aggregation supplied, `BallotRealisation` | conditional consistency derived, `ballot_realisation_follows_equilibrium` |

## Results

- `admissible_equilibrium_exists`, `combined_finite_infinite_package`:
  binding packages. The finite and infinite legs are separate
  supplied games; identifying menus/agendas/payoffs is not derived.
- `equilibrium_value_bound`, `kernel_nonneg`, `kernel_row_sum`,
  `adoption_dichotomy`: derived here.
- `cycle_pure_equilibrium_all_discounts`,
  `pure_of_status_quo_agenda`: pure-existence islands, cited.

## NEGATIVE

- `negative_no_pure_ballot_equilibrium` (new, principal for the
  ballot gap): matching-pennies ballot game, constant successor,
  discount zero, no pure ballot Markov-perfect equilibrium. A pure
  argument cannot close the ballot gap; mixed ballots plus an
  aggregation primitive are the missing machinery.
- `negative_quota_below_half_both_beat` (new): quota `1/4`, both
  sides beat at once; headline quota hypothesis is essential.
- Retained: `negative_no_constant_cycle_equilibrium`,
  `negative_stationary_law_not_stability` (1288);
  `negative_beta_one_no_value`, `negative_equilibrium_not_unique`,
  `negative_invariant_law_not_equilibrium` (1287);
  `negative_agenda_dependence` (1266).

## Non-vacuity witness

`markov_perfect_governance_witness`: `cycleData` (weights `1/3`,
quotas `1/2`, cycle agenda/payoff, discount `1/2`, payoff bound `2`)
is admissible (`cycleData_admissible`); headline equilibrium plus
invariant law; pure cyclic equilibrium `p ≡ 1`,
`V = cycleValueG`, `V 0 0 = 18/7`; status-quo rule not an
equilibrium; ballot NEGATIVE on `matchingPenniesGame`.

## Open gap

Ballot-game Markov-perfect existence OPEN: no individual-ballot or
aggregation primitive and no mixed-Nash machinery in the base.
Pure adoption-form existence in general OPEN (no pure-failure
exhibit known in adoption form; not claimed either way).
Finite/infinite leg identification not derived.

## Not claimed

Ballot equilibrium exists; pure ballot equilibrium always exists
(refuted); pure adoption equilibrium always exists; uniqueness;
invariant law as equilibrium; paths settle; generated shares;
discount one; quota below one half beyond the NEGATIVE exhibit.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `markov_perfect_governance_witness` already applies `admissible_equilibrium_exists` at the cycle data.

NEGATIVE. Eight named negatives cover constant cycles, pure ballots, quota, discount one, uniqueness, invariant laws, and agenda dependence.

OPEN remainder. Ballot game Markov perfect equilibrium remains OPEN.

Backfill recheck (2026-12-21): no `Witness1337` module; the pair is
already in `formal/MarkovPerfectGovernanceExistence.lean`
(823 lines, 30 declarations, 30 qualified `#print axioms`).
`markov_perfect_governance_witness` applies
`admissible_equilibrium_exists` by name at `cycleData`
(`Fin 3`, weights `1 / 3`, quotas `1 / 2`, discount `1 / 2`, payoff
bound `2`, `V 0 0 = 18 / 7`); principal NEGATIVE
`negative_quota_below_half_both_beat` drops the quota-at-least-half
hypothesis (`quotas_ge_half`), at quota `1 / 4` both sides beat at
once, and `negative_no_pure_ballot_equilibrium` refutes pure ballot
existence on `matchingPenniesGame`. Eight NEGATIVEs in total, as
listed above. Label remains PARTIAL, not upgraded; ballot
Markov-perfect existence remains OPEN. This recheck was note-only
and not compiled locally; no compile verdict is claimed for this
round.
