# Stage 1352: Endogenous wealth distribution

**Status: PARTIAL.** Milestone 8 (distribution and welfare),
first stage. Map row: partial — 1257–1263 ownership milestone,
1181 drift, 1282 stochastic ownership, draft 1297; gap is
distribution dynamics on the canonical path including
inheritance/levies joined. This stage joins the pieces on the
ownership milestone's share paths at constant regime
parameters. Integrated in v2.32; draft 1297 read for context
only, not imported.

## Model

A `Regime` is supplied: issuance rate `gamma`, pro-rata
fraction `lam`, levy rate `tau`, saving weights, initial split
on the simplex, with sign/range fields. Its plain path is
Stage 1181 `sharePath` (differential saving, then issuance);
its levy path is Stage 1261 `levyPath` (levy after saving and
issuance). Wealth is share times aggregate value (`wealthOf`,
Stage 1260 `holdings`). Concentration is measured by Stage
1083 `herf` in Stage 1262 form. No new dynamics is defined;
the successor in joined legs is Stage 1257 `shareSuccessor` at
derived log weights and the capped voted rule.

## Results

- `wealth_conservation`, `plainPath_conservation`: holdings
  sum to exactly aggregate value at any simplex split and at
  every date of the plain path; positive shares stay positive
  (1181 `share_dynamics`). Dynamics redistributes a conserved
  total.
- `successor_floor_joined`: one 1257 step stays on the simplex
  and floors every holder at the equal-part issuance floor,
  positive exactly when issuance is positive and the used rule
  is below full pro rata (1257 `successor_simplex_floor`).
- `drift_direction`: above-mean patience strictly gains at
  full pro rata; unequal patience admits no interior stationary
  split; interior stationarity exactly at equal patience
  (1181 `no_interior_stationary_unequal`,
  `stationary_distribution`).
- `concentration_limit_joined`: unique patience maximum at
  full pro rata — top share monotone to one, others to zero at
  exact ratio rate `(β j / β i) ^ t`, index to one, every cap
  below one eventually exceeded (1259
  `limit_no_grant_unique_max`, 1262 `herf_tendsto_one`, 1181
  cap leg derived from the limit).
- `tied_max_limit_joined`: tied maximum keeps the initial
  split inside the patient set, everyone else to zero (1259
  `limit_no_grant_tied_max`).
- `equal_patience_regime`: equal patience with low rule one
  freezes the joined path; successor is bare issuance (1258
  `frozen_lo_one`, `successor_eq_issue`).
- `grant_interior_limit_joined`: positive issuance, rule below
  full pro rata — unique interior stationary distribution,
  global convergence, patience order, issuance floor, and the
  1262 floor bound on top share and index (1259
  `limit_grant_interior` composed with 1262 `floor_bounds_top`).
- `levy_path_floor_bounds`: positive levy floors every holder
  at `τ / card I` from date one at any ranking and rule,
  bounding top share and index along the path (1261
  `levy_interior_limit` composed with 1262 `floor_bounds_top`).
- `levy_incidence_signed`: below-mean holders gain, above-mean
  lose, gaps contract by `1 - τ`, revenue exactly funds the
  equal grant, zero holder receives the per-capita grant.
  Signs derived here from 1261 `levy_funds_grant`.
- `inheritance_joined`: division among `k` heirs beats
  patience exactly when `wmax < k * wmin`; dynasty share tends
  to zero there (1261 `inheritance_division_limit`, exact).
- `zero_exit_joined`: zero absorbing without a grant; grant
  floors a zero holder into positive ownership that persists;
  holdings still sum to aggregate capital, others hold less
  than the whole (1260 composed).
- `stochastic_joined`: return map preserves the simplex, equal
  returns freeze shares, luck concentrates on every realised
  path (index `1/2` to `5/9`, top `2/3`) while the expected
  split is frozen; floor above `1/3` blocks the exhibit (1282
  composed).
- `long_run_distribution_characterisation`: four regimes in
  one statement — vertex limit, grant interior limit, floored
  levy stationary distribution (unique with convergence above
  the contraction threshold), equal-patience freeze.

## NEGATIVE results

- `equal_start_unequal_patience_NEGATIVE`: equal initial
  shares `(1/2, 1/2)` at patience `(1/2, 5/6)` under full pro
  rata tend to `(0, 1)`; the top share does not tend to its
  equal start. Initial equality is not preserved by unequal
  patience (1181 `patient_concentration` at the exhibit,
  non-limit by uniqueness of limits).
- `small_levy_does_not_prevent_concentration_NEGATIVE`: levy
  `1/20` — exactly the 1261 threshold
  `(1 - 3/4) * (5/6 - 1/2) / (5/6)` for bound `3/4` — at
  weights `(1/2, 5/6)`, full pro rata: a stationary
  distribution exists, everyone is floored at `1/40`, and the
  top share is at least `3/4`. Interiority and a three-quarter
  top share coexist. Composes 1261 `levy_interior_limit`
  (existence) with 1261 `small_levy_concentration` (bound);
  neither stage states the composition.
- `floor_on_one_holder_NEGATIVE`: floor `1/4` on one of three
  holders admits `(1/4, 3/4, 0)`, top share above the
  all-holders bound `1 - (3 - 1) * (1/4) = 1/2`. The 1262
  bound needs the floor at every holder, participation
  included. Proved directly at the exhibit.
- `levy_rate_not_selected_NEGATIVE`: distinct positive rates
  satisfy the same simplex and floor conclusions; the rate is
  not derived from voting or welfare (1261
  `levy_not_voted_not_optimal`).

## Witness

`witness_distribution`: patience `(1/2, 5/6)`, equal start,
issuance `1/4`. One full-pro-rata step `(3/8, 5/8)`, index
`17/32` (also the 1257 witness successor at
`witnessParamsOf 1` / `witnessConstitution`, cited from
`share_map_witness`); limits zero and one. Split `(3/4, 1/4)`
index `5/8`, within the floor bound `3/4` at floor `1/4`
(1262 applied at numbers). Levy `1/4` makes `(1/4, 3/4)`
stationary (1261 `levy_witness`); levy `1/20` still admits a
stationary top share at least `3/4` floored at `1/40` (the
small-levy NEGATIVE). Grant at rule `1/2` floors a zero holder
at exactly `1/20` into positive ownership (1260
`grant_exit_shares` at numbers). Holdings at value `8` sum to
`8`. Luck index `1/2` to `5/9` on both states (1282). Every
headline hypothesis discharged numerically.

## Supplied vs derived

| Item | Status | Basis |
|---|---|---|
| Regime (rates, rule, levy, weights, initial split), aggregate value | Supplied | `Regime` fields, theorem arguments |
| Constitution, parameters, weight bounds, sign/ranking/threshold conditions | Supplied | Named hypotheses in joined legs |
| `wealthOf`, `Regime`, `plainPath`, `levyRegimePath` | Derived (defined here) | Identifications with 1181/1261 paths proved |
| Wealth conservation at a split and along the plain path | Derived here | `wealth_conservation`, `plainPath_conservation` citing 1181 |
| Drift direction; interior stationarity iff equal patience | Derived by composition | 1181 in `drift_direction` |
| Concentration limit with ratio rate, index limit, cap leg | Derived by composition | 1259 + 1262 in `concentration_limit_joined` |
| Tied-max limit; equal-patience freeze | Cited exact | 1259, 1258 |
| Grant interior limit with floor bound on index/top | Derived by composition | 1259 + 1262 in `grant_interior_limit_joined` |
| Levy path floor bounds on top share and index | Derived by composition | 1261 + 1262 in `levy_path_floor_bounds` |
| Signed levy incidence | Derived here | Signs from 1261 `levy_funds_grant` formula |
| Inheritance division regime | Cited exact | 1261 `inheritance_division_limit` |
| Zero exit inside conserved total | Derived by composition | 1260 in `zero_exit_joined` |
| Stochastic legs | Derived by composition | 1282 in `stochastic_joined` |
| Four-regime long-run characterisation | Derived by composition | 1258/1259/1261/1262 assembled |
| Equal start, unequal limit | Derived here | 1181 at exhibit + limit uniqueness |
| Small levy, stationary top share at least `3/4` | Derived by composition | 1261 existence + 1261 bound |
| One-holder floor does not bound top share | Derived here | Direct `Fin 3` exhibit |
| Levy rate selection; rule/patience derivation | Not derived | NEGATIVE cited; institutional choice |
| Canonical-path identification; generational turnover; stochastic process on canonical path | Not derived | Named gaps below |

## Built on / not claimed

Built on Stage 1181 `UnequalPatienceComputeGE`, 1257
`OwnershipShareMap`, 1258 `EqualPatienceFrozen`, 1259
`UnequalPatienceLimit`, 1260 `ZeroCapitalExit`, 1261
`LeviesAndInheritance`, 1262 `ConcentrationBounds`, 1282
`StochasticOwnershipLimit`, all cited as proved there with
named arguments where section-implicit parameters exist
(notably `floor_bounds_top` at explicit `κ`, `J`, and
`small_levy_concentration` at explicit `I := Fin 2`). No cited
signature was unusable; the only legs proved directly are
wealth conservation, levy incidence signs, the one-holder
floor exhibit, and the non-limit half of the equal-start
NEGATIVE.

Not claimed: welfare ranking of distributions (Stage 1353),
derivation of rule, levy rate or patience, minimum
participation derived rather than supplied as a floor (Stage
1355), any number about a real economy.

## Gaps

Canonical-path join open: paths are not identified with the
share component of a canonical equilibrium path (prices,
funds, issuance rate and retaken rule read off the equilibrium
each date). Inheritance is 1261's dynasty-share bound, not
generational turnover of the holder set inside the economy.
The stochastic leg is the one-step realised-return map of
1282, not a process on the canonical path with floors and
levies active. Date-varying rates, rules and levies along the
path remain open, as in the base stages. Hence PARTIAL.

## CI risk

stage is integrated, integrated in v2.32, not compiled; no local
oleans, so the integration build and axiom harvest are the
integrated library build check. Main risks: `plainPath_conservation`
relying on definitional unfolding of `plainPath` against 1181
`share_dynamics` components; anonymous-constructor flattening
in the long conjunctions; `share_map_witness` component
projection `.2.2.2.2.2.2.2.1` for the successor value;
`norm_num`/`fin_cases` computations in the witness and
NEGATIVE exhibits (matrix entries, `Fintype.card_fin`
reductions); `tendsto_nhds_unique atTop_neBot` in the
equal-start NEGATIVE. All cited names and signatures were
verified by grep against the landed modules.

## Priority 1 and 3 audit

`long_run_distribution_characterisation_witness` now applies the characterisation at patience one half and five sixths. The patient share tends to one. The other share tends to zero. The existing NEGATIVE results use the same share dynamics.

## Backfill audit (2026-12-21)

Pair already present, so no Lean change in this round and no
`Witness1352` module exists or was added.
`long_run_distribution_characterisation_witness` applies
`long_run_distribution_characterisation` by name at patience
`(1/2, 5/6)` from the equal start, with `witness_distribution`
discharging the headline hypotheses at numbers; the same-model
NEGATIVEs include `equal_start_unequal_patience_NEGATIVE`
(equal start without equal patience),
`small_levy_does_not_prevent_concentration_NEGATIVE`,
`floor_on_one_holder_NEGATIVE` (floor without participation by
every holder) and `levy_rate_not_selected_NEGATIVE`. Label
checked: PARTIAL in both the formal header and this note,
retained and not upgraded. Count by plain read: 27
declarations, each with a qualified `#print axioms` line.
Not compiled in this round; this audit is a plain-read check
only and the CI/lane verdict remains the compiler verdict.
