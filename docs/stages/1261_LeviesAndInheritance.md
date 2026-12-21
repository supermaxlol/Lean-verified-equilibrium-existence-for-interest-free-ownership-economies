# Stage 1261 — LeviesAndInheritance

**Label: PARTIAL.** Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

## Objective

Which levy/inheritance rules give an interior limit on the
joined share map (Stage 1257 successor: Stage 909 `stepK` at
derived weights, issuance `γi`, rule `lam`), levy revenue
funding the Stage 1260 zero-capital grant, and the threshold
below which a levy does not stop concentration. Order of
operations: saving and issuance first, levy after.

## Results

- `levyStep`, `levySuccessor`, `levyPath`, `levyRevenue`,
  `grantPerCapita` (definitions).
- `levyStep_identifications`: levy step = one step of Stage
  1086 `Inheritance.levy`, = Stage 1087
  `TaxRedistribution.post` on simplex shares, = Stage 1088
  `GovernanceComparison.mix` at total 1. Identification, not
  new algebra.
- `levyStep_simplex_floor`, `levySuccessor_simplex_floor`:
  simplex preserved, every share floored at `τ / card I`.
- `saveStep_diff_bound`, `levySuccessor_diff_bound`: sup-norm
  Lipschitz bound `L = wmax / wmin + card I * wmax ^ 2 /
  wmin ^ 2` for the saving step on the simplex; issuance affine
  factor at most one; levy scales differences by `1 - τ`.
- `levy_interior_limit`: constant `τ ∈ (0, 1]`, any patience
  ranking, any `lam ∈ [0, 1]` including full pro rata: path on
  simplex, floor `τ / card I` from the first date, interior
  stationary vector exists (Brouwer on the simplex); under the
  explicit contraction threshold `(1 - τ) * L < 1` the
  stationary vector is unique and the path converges to it
  from every simplex start. Convergence below the threshold
  is not claimed; interiority and stationary existence are
  unconditional. Any `τ > 0` floors the bottom; the NEGATIVE
  below is about the top, and the two must not be conflated.
- `levy_funds_grant`: gross take `τ * V` equals the aggregate
  equal-part grant pool; total post-levy value is `V`; net
  incidence signed, `τ * (1 / card I - x i)`; zero-share
  worker receives exactly `grantPerCapita`; gap contraction
  cited from Stage 1087 `post_gap`; issuance-grant incidence
  leg cited from Stage 1260 `grant_dilutes_incumbents`. Budget
  closes inside the economy, no external funds.
- `levyPath_zero`: at `τ = 0` the composed path is the Stage
  1181 share path.
- `small_levy_concentration` (NEGATIVE): on `Fin 2`, weights
  `a < b`, every stationary top share is at least any bound
  `B ∈ (1/2, 1)` whenever `τ ≤ (1 - B) * (b - a) / b`;
  majority persists in particular. At `τ = 0`, Stage 1181
  `patient_concentration` verbatim via `levyPath_zero`.
- `inheritance_division_limit`: dynasty share divided among
  `k ≥ 2` heirs each date, saving advantage at most
  `wmax / wmin`, tends to zero when `wmax < k * wmin`
  (geometric bound); pure division cited from Stage 1086
  `division_vanishes`; contrast Stage 359
  `pro_rata_majority_persists`. Estate is a share of claims;
  capital-stock-at-death and heir identity named open.
- `levy_vs_grant_equivalence`: `levyStep τ = issue γi lam` at
  every simplex share vector iff `τ = (1 - lam) * γi /
  (1 + γi)`. Same affine family, different incidence: levy
  taxes existing shares with a revenue leg; grant dilutes
  through new units. No double-counting in Stages 1262–1263.
- `levy_not_voted_not_optimal` (NEGATIVE): distinct rates
  `1/4`, `1/2` both satisfy every conclusion; `τ` is supplied,
  not derived from voting or welfare; saving weights unchanged
  by the levy, saving response not modelled.
- `levy_witness` (non-vacuity): `Fin 2`, weights `![1/2, 5/6]`,
  `x0 = ![0, 1]`, `τ = 1/4`, `lam = 1`, `γi = 1/4`: successor
  `![1/8, 7/8]`, worker share exactly the floor `τ / 2`;
  `![1/4, 3/4]` stationary, majority intact; contraction
  threshold at `τ = 9/10` (`13/18 < 1`); small-levy threshold
  at `τ = 1/20 ≤ 1/10` for bound `3/4`; division regime
  `5/6 < 2 * (1/2)` at `k = 2`.

## Built on

Stage 1257 `OwnershipShareMap`, Stage 1260 `ZeroCapitalExit`
(`grant_dilutes_incumbents`), Stage 909 `ConstrainedShares`
(`stepK`, `saveStep`, `saveStep_simplex`), Stage 882
`VotedOwnership` (`issue`, `issue_one`, `issue_simplex`,
`Simplex`), Stage 1086 `Inheritance` (`levy`, `levy_total`,
`no_levy_persists`, `division_vanishes`), Stage 1087
`TaxRedistribution` (`post`, `post_gap`), Stage 1088
`GovernanceComparison` (`mix`), Stage 359 `ControlInheritance`
(`pro_rata_majority_persists`), Stage 1181
`UnequalPatienceComputeGE` (`patient_concentration`,
`sharePath`), Brouwer fixed point from the pinned
fixed-point dependency (Stage 1277 audit).

## Deviations from design

- Stage 1259 `UnequalPatienceLimit` had not landed at drafting
  time (not in `formal/`); the `τ = 0` concentration leg cites
  Stage 1181 `patient_concentration` directly. Tied-maximum
  and CRRA regimes of 1259 are not used.
- Global convergence is proved under the explicit contraction
  threshold `(1 - τ) * L < 1`, not for every `τ > 0`: the
  saving step is not sup-norm non-expansive at arbitrary
  weight ratios, and no Hilbert-metric contraction exists in
  the base. Interior floor and stationary existence are
  unconditional; uniqueness/convergence below the threshold
  are named open, not claimed.
- Patience order of the stationary vector is not stated
  (design: state if proved, else named — named here).
- `inheritance_division_limit` carries `2 ≤ k` explicitly so
  the pure-division leg cites Stage 1086 `division_vanishes`
  verbatim.

## Supplied / not claimed

Supplied: levy rate `τ`, constitution/menu behind `lam`,
identity assignment, prices and aggregate claims value `V`,
heir identity (type `I` fixed), successor adequacy (Stage
1254). Not claimed: concentration bound from any `τ > 0`
(refuted), `τ` voted or optimal, saving response to the levy,
population change, governance in the loop (Milestone 3),
vote-cap bounds (Stage 1262), any real-economy number.

## Risks for CI

Not compiled locally (import oleans for Stages 1257/1260 not
built in this tree). Main fix-forward spots: `field_simp`
closings in `saveStep_diff_bound` identity and final bound,
`levy_funds_grant` incidence, `levy_vs_grant_equivalence`;
`div_le_div` argument order in the Lipschitz terms;
`pi_norm_le_iff_of_nonneg` name and Brouwer continuity
assembly (`ContinuousOn.congr` with `rfl` unfolding of
`levySuccessor`/`stepK`/`issue`/`saveStep`); simplex set
equality `rfl` in `hclosed`; `Finset.exists_max_image`
argument shape; matrix simp set in `small_levy_concentration`
coordinate extraction and `levy_witness` computations;
`Finset.sum_pi_single` form in the equivalence forward leg.

## Stricter audit fix

`levy_interior_limit_witness` applies the headline at rate nine tenths. Uniqueness and convergence are included. `levy_zero_no_interiority` shows zero levy gives no positive floor. The headline is unchanged. Status remains PARTIAL.

Check-first backfill: witness+NEGATIVE pair already present (`levy_interior_limit_witness` applying `levy_interior_limit` by name; `levy_zero_no_interiority` dropping `hτ0 : 0 < τ` in the same model). No formal change this round; label remains PARTIAL, no upgrade.
