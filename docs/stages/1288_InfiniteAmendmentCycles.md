# Stage 1288 — InfiniteAmendmentCycles

Label: **PARTIAL**, principal theorem **NEGATIVE**. 17 declarations
(2 definitions, 15 theorems), each with `#print axioms`. Not compiled
locally (no oleans for the import chain); CI compiles the integrated library.

## Results

- `cycleValueβ`, `cyclePath`: closed-form continuation values of the
  cyclic rule, `(pay c + β pay (prop c) + β² pay (prop² c))/(1 − β³)`,
  and the period-three path from constitution 0.
- `cycle_value_eq`, `cycle_beats_all_beta`: the closed form satisfies
  Stage 1287's value equation, and adoption is strictly preferred at
  it for **every** `β ∈ [0, 1)`, margins `(1−β)(1+2β)/(1−β³)` and
  `(1−β)²/(1−β³)`. Patience does not break the cycle.
- `cycle_is_stationary_equilibrium` (principal NEGATIVE): pure
  stationary voting equilibrium (Stage 1287 sense) whose path has
  period three, visits every constitution at arbitrarily late dates,
  and is not eventually constant.
- `no_constant_successor_equilibrium` (NEGATIVE): `p ≡ 0` is not an
  equilibrium at any `β < 1`; value `pay/(1−β)`, beater still beats.
- `stationary_law_not_stability` (NEGATIVE): uniform law invariant
  for the cycle kernel (`InvariantLaws.uniform_doubly`), cycle-average
  payoff `1` for every holder, path never settles; Fin 2 flip
  (`MarkovShocks.no_convergence_flip`) transported.
- `finite_horizon_hides_cycle`: terminal constitution cycles with
  horizon `T`, no limit; value iteration converges to the cycle value
  (Stage 1287 `stationary_value_exists_unique`). Values settle,
  governance does not. Stated against the abstract finite path / value
  iteration; restate against Stage 1266's recursion when integrating
  if that interface is preferred.
- `supermajority_breaks_cycle_at_price`: at quota `3/4` the constant
  rule is an equilibrium (decisive = whole electorate, row sums
  equal), with Stage 1267 `stability_is_status_quo_bias` and
  `quota_one_paralysis` legs: stability is status-quo bias.
- `weighted_median_exists`, `channel_payoffs_do_not_cycle`,
  `channel_no_infinite_beating_path` (positive boundary): channel
  payoffs `x i * d c + e c` (Stage 1253 form), constant non-negative
  weights, quota `≥ 1/2` admit a weighted-median holder whose payoff
  strictly rises at every adoption; no infinite strictly-beating
  channel path exists (median potential, finite values). Infinite
  cycles need payoff variation beyond the landed channels.
- `cycle_or_capture` (NEGATIVE): equal weights — cycle equilibrium at
  every patience; moving shares, unique most patient type — eventual
  singleton amendment along the full-sale path (Stage 1230
  `amendment_under_concentration`, named argument `ι := Fin 3`).
  Cycle breaks by capture, not stability.
- `cycle_regressions`: rests on Stage 1267 `majority_cycle`; cycle not
  channel-realisable (`cycle_not_channel_realisable`).
- `infinite_cycles_witness`: Fin 3 exhibit at `β = 1/2`, hypotheses
  computed, `cycleValueβ (1/2) = cycleValueG`, `V 0 0 = 18/7`,
  equilibrium + period + non-settling + invariant uniform law + no
  constant successor.

## Supplied vs derived

Supplied: menu/agenda (Stage 1267 exhibit), abstract payoff, shares,
discount, channel slopes/weights in the boundary theorem. Derived:
cycle equilibrium at every `β < 1`, non-settling, law/path separation,
weighted median and channel acyclicity.

## Corrections / deviations from design

- Design theorem 5's median potential is proved in full (weighted
  median by maximal-slope selection over the below-half set), not
  cited; Stage 1267 already had `channel_single_crossing` /
  `cycle_not_channel_realisable`, which are cited, not re-derived.
- `finite_horizon_hides_cycle` uses value-iteration convergence from
  Stage 1287 rather than a discounted finite-sum limit; same content,
  no new geometric-series proof.
- Cesàro leg stated as exact cycle average `= 1` per holder plus
  invariant uniform law; no separate Cesàro-limit formalisation.
- `cycle_or_capture` stated as the exhibited pair (equal-weight cycle
  equilibrium; concentration capture leg), not a quantified
  either/or over share paths.

## Risks for CI

- `norm_num [cycleValueβ, cyclePayG, cyclePropG]` matrix-entry
  reduction in `cycle_beats_all_beta` before `div_lt_div_right`;
  numerator normal forms fed to `nlinarith`.
- `field_simp; ring` in `cycle_value_eq` after `fin_cases` +
  `norm_num` entry reduction.
- `Decisive` defeq ascription `hdec'` in channel theorem; `BeatsG` /
  `StatusQuoBeats` defeq against `hnobeat` in supermajority theorem.
- Kernel column sums by `norm_num [kernelOf, cyclePropG,
  Fin.sum_univ_three]`.
- Unused-import lint: imports are MarkovGovernance, AmendmentCycles,
  InvariantLaws, MarkovShocks, GovernanceFeedbackAndAmendment,
  ComputeConstitutionalAmendments, all referenced by qualified name.
  `UnequalPatienceComputeGE.sharePath` resolves transitively via
  ComputeConstitutionalAmendments.
- Manifest/lakefile/axiom-log entries follow CI confirmation.

## Backfill NEGATIVE

Check-first: the witness was already present —
`infinite_cycles_witness` applies the principal NEGATIVE
`cycle_is_stationary_equilibrium` by name at `β = 1/2`. No
landed NEGATIVE dropped one named hypothesis of that theorem
in the same model, so added
`cycle_equilibrium_beta_one_NEGATIVE`: same Fin 3 cycle data,
dropping only `hβ1 : β < 1` at `β = 1` with `hβ` still
holding. The equilibrium leg fails outright there — no mixed
stationary voting equilibrium exists on this data at `β = 1`
(Stage 1287 `mixed_stationary_equilibrium_beta_one_NEGATIVE`,
applied by name) — while `cyclePath` still never settles.
Corrected count: 18 declarations (2 definitions, 16
theorems), superseding the 17 recorded above. Label remains
PARTIAL with principal theorem NEGATIVE; no upgrade. Not
compiled in this round; CI is the verdict.
