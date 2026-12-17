# Stage 1231: DynamicOwnershipVoteCaps: the cap across dates, and its evasion

**Status: PARTIAL.** Dated cap validity, the exact break threshold,
distortion bounds, splitting arithmetic and deterrence thresholds
are proved given supplied cap level, quota, identity assignment and
identity cost. Identity uniqueness in the world is not claimed and
cannot be proved inside the model; the cap level's choice is Stage
1230's constitutional question. Integrated in v2.31, compiled in the library; CI is the
integrated library build.

## What is proved

Stage 1084's cap is static and its condition `κ ≤ q * (capped
total)` is self-referential: it must be re-verified as shares move,
and splitting holdings among nominees was explicitly not claimed.
This stage tracks capped weights along the Stage 1227 retaken-vote
path and the Stage 1181 concentration path, prices the cap's
distortion, and computes the evasion exactly. Shares, capped vote
weights and the rule the vote sets are kept as three distinct
objects throughout.

- `cappedWeights` / `CapHolds` / `splitHolding`: Stage 1084
  `capped` named for dated use (not the Stage 406 share-normalised
  cap, same name, reversed arguments: always qualified); the cap
  condition at dated shares; one holder's share divided over `n`
  supplied identities.
- `cap_holds_along_path`: on the Stage 1227 path with the vote
  taken at capped weights and the voted rule bounded by `L < 1`,
  the grant floor `(1 - L) * γ / card / (1 + γ)` is positive
  (Stage 904 `floor_pos`) and every share stays above the smaller
  of the initial floor and the grant floor. Under
  `κ ≤ q * (card * min f κ)` the cap condition holds at every date
  and no singleton is ever decisive. Equal shares with
  `1 / card ≤ κ ≤ q` recover Stage 1145 `cap_no_dictator`.
- `cap_breaks_under_concentration`: the capture regime is the Stage
  1181 full-sale path itself (`lam = 1`, uniquely most patient
  type). The composition theorem below transfers it to the Stage
  1228 path. The capped total tends to
  `κ`: not to `κ + (card - 1) * floor`, since at `lam = 1` there
  is no grant floor and the other shares tend to zero. The break
  threshold is exactly `q = 1`: for every `q < 1` the cap
  condition eventually fails and the patient type is eventually
  decisive alone even under capped weights; at `q = 1` the
  condition eventually holds. Either way its capped weight
  eventually exceeds all others' combined (decisive in effect),
  and its share eventually exceeds `κ` (`cap_binds_eventually`).
- `patience_capture_breaks_cap`: Stage 1228 patience vote starting
  above one half. It votes pro rata at every date
  (`eventual_rule_capture`). Its retaken-vote path equals the
  full-sale share path. The capped total tends to the cap there.
  Every quota below one eventually fails the cap condition, with
  the patient type decisive under capped weights. Quota one
  eventually satisfies the cap condition.
- `cap_distortion_priced`: capped majority and share majority
  disagree in both directions, exhibited (`![3/5, 1/5, 1/5]` at
  cap `1/4`: the two small holders decide capped, not by shares;
  `![11/20, 9/40, 9/40]` at cap `3/10`: the large holder decides
  by shares, not capped). No coalition loses more weight to the
  cap than the register's total capped-away weight
  `∑ i, (x i - min (x i) κ)`, with equality for the whole register.
  A grant rule enacted by the distorted majority transfers value
  as in Stage 1145 `grant_vote_transfers`. Contrast leg: the Stage
  406 share-normalised cap totals at most one
  (`CycleGovernance.capped_total_le_one`), and `equalVote` is
  `1 / card`.
- `splitting_evades_cap`: a holder above the cap split over `n`
  identities carries capped weight exactly `min (x i) (n * κ)` —
  full uncapped weight once `n * κ ≥ x i`, strictly increasing in
  `n` below that threshold. A cap without identity cost is a tax
  on honesty. The identity assignment is supplied.
- `identity_cost_deters_splitting`: recovered weight `x i - κ`
  valued at `v` per unit in the Stage 1080 gain form. Splitter
  pays for the `n - 1` extra identities: unprofitable exactly when
  `v * (x i - κ) / (n - 1) ≤ c`. Identity cost socialised over all
  holders, splitter paying only its share: threshold exactly
  `card` times higher. Who pays for identity infrastructure moves
  deterrence by the socialisation factor; the payer is named in
  each regime.
- `cap_floor_complementarity`: floor `f ≤ κ` bounds every capped
  weight ratio by `κ / f`; `κ ≤ q * (card * min f κ)` excludes a
  decisive singleton and `κ < (1 - q) * (card * min f κ)` excludes
  a blocking singleton (Stage 1229 `blocking_characterisation`).
  The floor form is supplied by issuance (Stage 1181
  `stationary_distribution`). Either instrument alone leaves a
  channel the other closes, exhibited: cap alone with tiny others
  (`![9/10, 1/20, 1/20]`, cap `1/4`) still lets the large holder
  decide; floor alone (`![3/5, 1/5, 1/5]`, floor `1/5`) does not
  stop a majority holder deciding uncapped
  (`uncapped_dictator`).
- `cap_not_decentralisation` (NEGATIVE): `![3/5, 1/5, 1/5]` at cap
  `2/5`, quota `1/2`, constant across dates: cap condition holds
  every date, no singleton ever decisive, yet the large holder
  plus any one ally decides, the others together do not, and
  every decisive coalition contains the large holder: a veto
  player with formal non-dictatorship. Herfindahl index above
  `1/4` (`majority_floor`). Design correction, flagged: the
  stronger "no coalition without the patient type blocks" form is
  false by complementarity: the others block exactly because the
  patient type alone cannot decide: so the veto form is stated,
  which is the true content.
- `cap_evasion_free_lunch` (NEGATIVE): at zero identity cost the
  `3/5` holder splits into four identities, recovers its full
  weight while the others stay capped at `3/20` each (below their
  `1/5` shares), and decides alone against the split register
  (total `9/10`), though honestly capped no singleton could
  decide. Asymmetric evasion is worse than no cap.

## Supplied vs derived

Supplied: cap level `κ` (Stage 1230 constitution field), quota
`q`, identity assignment behind any split, per-identity cost `c`
and its payer, value `v` per unit of recovered weight. Derived:
dated cap validity and the `q = 1` break threshold, distortion
exhibits and the capped-away bound, splitting arithmetic
`min (x i) (n * κ)`, both deterrence thresholds, the ratio bound
`κ / f` and the joint no-decisive/no-blocking conditions.

## Not claimed

That any registry can enforce one identity per holder: no stage
proves identities are unique in the world, and the splitting
results are arithmetic given a supplied assignment. That the
stated identity cost is any real system's cost. That a cap at any
level decentralises control; the first NEGATIVE is exactly that it
need not. Power indices are not computed (Stage 1081 boundary).
Manifest, lakefile and axiom-log entries follow CI confirmation.
