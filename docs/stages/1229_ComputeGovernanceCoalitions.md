# Stage 1229: ComputeGovernanceCoalitions: who can decide at dated weights

**Status: PARTIAL.** Decisive, blocking and minimal winning structure is
characterised at abstract weights and along the Stage 1181 share path at
constant issuance rule. The composition theorem binds that structure
to the Stage 1227 retaken-vote path under Stage 1228 patience
capture. `decisiveAt` itself stays over the Stage 1181 path.
Coalition formation and bargaining are supplied, not modelled.
Integrated in v2.31, compiled in the library; CI is the integrated
library build.

## What is proved

Stage 1081 decisiveness is static and Stage 1145 used it for one
decision; the weights themselves move with differential saving
(Stage 1181). This stage joins the two: blocking and minimal winning
coalitions at abstract weights, then their evolution along the dated
share path under capture and under the grant floor, quota incidence,
the concentration link, and the Stage 863 core boundary.

- `Blocking` / `MinimalWinning` / `decisiveAt`: new definitions over
  abstract weights (complement cannot decide; decisive and
  single-removal-fragile), and decisiveness at a date at Stage 1181
  share-path weights, for reuse by Stages 1230, 1231 and 1236.
- `blocking_characterisation`: blocking iff weight at least `(1 - q)`
  of total; blocking monotone in the coalition; majority-quota
  regressions `complement_blocks` (1081) and `one_decision` (1145).
- `minimal_winning_exists`: every decisive coalition contains a minimal
  winning sub-coalition (finite descent); minimal winning coalitions
  form an antichain; singleton minimal winning iff holder above quota
  (`single_decisive_iff`), who then decides alone
  (`uncapped_dictator`, 1145).
- `coalition_dynamics`: full sale with a uniquely most patient type —
  `{i}` eventually decisive at every quota `q < 1`, every coalition
  excluding `i` eventually non-blocking at every `q < 1`
  (`patient_concentration`, 1181). Equal grant: the issuance floor
  bounds every singleton, so none is decisive at quota
  `1 - (n - 1) * floor` after the first issuance
  (`cap_binds_eventually`, 1181). Stage 359 inheritance regressions:
  minority majority dissolves under equal issuance, persists pro-rata
  (`majority_dissolves`, `pro_rata_majority_persists`,
  `coalition_next`).
- `quota_tradeoff`: raising `q` shrinks decisive sets and grows
  blocking sets; at `q ≥ 1` nothing is decisive (strictness: not even
  unanimity) and everything blocks; `q ≥ 1/2` forbids two disjoint
  decisive coalitions (`quota_proper`, 1081); `q = 1/3` permits them,
  exhibited. Head-count contrast: honest disjoint quorums both reach
  `k` iff the arithmetic allows it (`contradiction_possible`,
  `no_contradiction`).
- `concentration_power_link`: at shares summing to one, singleton
  decisive iff share above quota; majority holder decides at `1/2`
  with Herfindahl index above `1/4` (`majority_floor`, 1083); no
  singleton decisive at `q` bounds every share and the index by `q`
  (`herfindahl_le_max`, 1083).
- `core_boundary_join`: equal weights, three owners, quota `1/2`: the
  decisive coalitions are exactly the Stage 863 majority game's
  winning coalitions, whose core is empty
  (`majority_blocking_empty_core_limit`): no allocation is
  coalition-proof against all decisive coalitions.
- `retaken_vote_coalition_capture`: Stage 1228 patience vote on the
  Stage 1227 retaken-vote path. Crossing one half makes the most
  patient type decisive, minimal winning and blocking at quota
  `1 / 2` at every later date. The rule is pro rata there.
  Eventually that type is decisive at every quota below one.
  Shares stay on the simplex. The rule stays on the ballot.
- `blocking_minority_veto` (NEGATIVE): blocking without enacting is
  exactly the weight band `[(1 - q) W, q W]`. Exhibited at weights
  `![2, 2, 3]`, quota `2/3`: the weight-3 holder, a minority by weight
  and head count, blocks everything; the complementary majority
  enacts nothing. Entrenchment by quota arithmetic; feeds Stage 1230.
- `coalition_not_stable` (NEGATIVE): along the capture path every
  coalition excluding the most patient type eventually stops being
  decisive at any quota in `[1/2, 1)`. Exhibited: `{0}` minimal
  winning at shares `![3/5, 2/5]`, quota `1/2`, not decisive at some
  later date under patience `![1, 2]`. Agreements priced at today's
  weights expire.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `blocking_characterisation` applied
  by name at weights `![3, 2, 3]`, quota `1 / 2`, coalition
  `{0, 1}`; weight `5 ≥ (1 - 1 / 2) * 8`, blocks, and by
  monotonicity the whole electorate blocks.
- `hw_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): middle weight sign flipped to
  `![3, -2, 3]`, dropping the named hypothesis `hw`
  (`∀ i, 0 ≤ w i`); `{0}` blocks but larger `{0, 1}` does not, so
  blocking monotonicity fails without non-negative weights (the
  characterisation leg itself needs none). Third NEGATIVE
  boundary. Label remains **PARTIAL**; declarations 13 before, 17
  after (5 definitions, 12 theorems); manifest/axiom-log counts
  follow CI confirmation.

## Assumptions and imports

Imports: `VotingPower` (1081), `UnequalPatienceComputeGE` (1181),
`ControlInheritance` (359), `OwnershipFundCore` (863),
`CaptureConcentration` (1083), `QuorumConsistency`,
`ComputeGovernance` (1145), `RepeatedComputeIssuanceVoting` (1227),
`UnequalPatienceComputeVoting` (1228). Section-implicit citations supply named
arguments (`share_dynamics` / `patient_concentration` /
`cap_binds_eventually` with `(γ := γ) (lam := …) (β := β) (x0 := x0)`
and `(i := i)` / `(κ := 0)`; `contradiction_possible` /
`no_contradiction` with `(A := ι)`; `blocking_characterisation`
self-citations with `(w := …) (q := q) (S := S)`).

Supplied: quota, dated weights via the Stage 1181 path (issuance
`(γ, lam)`, patience `β`, initial shares `x0`), binary ballot.
Derived: blocking/minimal characterisations, dated dynamics, quota
incidence, concentration link, core boundary.

## Design corrections and limits

- Stages 1227/1228 are imported in the composition theorem. It
  applies `vote_path_simplex` and `eventual_rule_capture` on the
  `votePath`. `decisiveAt` and `coalition_dynamics` still run over
  the Stage 1181 `sharePath` at constant issuance rule. The
  `grant_floor_protects_rule` binding remains OPEN.
- The design's grant-floor leg ("no singleton decisive at quota above
  the floor bound") is stated in its exact form: the floor `f` on each
  of `n` shares bounds every singleton by `1 - (n - 1) f`, so no
  singleton is decisive at that quota, after the first issuance
  (date `t + 1`, matching `cap_binds_eventually`).
- The design's quota leg "at `q ≥ 1` only unanimity decides" is false
  under strict decisiveness: at `q ≥ 1` no coalition decides, not
  even unanimity: and is stated corrected, with every coalition
  blocking.
- The blocking characterisation needs neither non-negative weights nor
  positive total; non-negativity is carried for the monotonicity and
  majority-quota regression legs that use it.
- Not claimed: power indices (1081 boundary retained), coalition
  formation or bargaining, legitimacy of blocking, or any particular
  quota. Manifest, lakefile and axiom log entries are integrated
  at the wave boundary.
