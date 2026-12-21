# Stage 1333 — InvariantLawRefinementLimit

**Status: PARTIAL.** Not compiled in this backfill pass; no compile verdict is claimed here — CI on the integrated library is the verdict.
Module: `InvariantLawRefinementLimit.lean` (959 lines, 34 declarations,
each with a qualified `#print axioms`). Imports
`ComputeCapitalInvariantLaw` (Stage 1281) and
`StationaryDistributionComputeGE` (Stage 1195).

## What was partial, what this closes

Closure target 1333 (Milestone 4, stochastic closure) was mapped as
**new**: Stage 1281 had the finite-grid invariant law and the
escaping-grid NEGATIVE, with tightness/Feller control named as missing.
This stage names that control exactly and derives its consequences:

- A `GridSequence` carries three supplied controls: all grid points in
  one band `[lo, hi]` with `0 ≤ lo` (support tightness, uniform in
  `n`; grid types may grow with `n`, each carrying its own finiteness
  data), rounding error at every grid state of grid `n` at most
  `eps n` (mesh control), and `eps n → 0` (refinement). No law, limit
  object or convergence is supplied.
- `ofGridSequence` constructs invariant laws at every grid from Stage
  1281 `grid_stationary_exists`. Existence per grid is not new; the
  limit behaviour is.
- Tightness: mean capital lies in `[lo, hi]` at every `n`
  (`mean_in_band`), so a subsequence of means converges inside the
  band (`mean_subseq_converges`, compactness of the band). When the
  band is the Stage 1190/1195 invariant band
  `[Ilo / δhi, Ihi / δlo]`, tightness is derived from the policy
  itself (`band_tightness_refinement` via Stage 1195
  `band_tightness`): the unprojected successor of a band stock stays
  in the band; only projection moves capital out of line, and mesh
  control bounds that.
- Mesh/Feller leg: grid invariance is exact for the projected
  successor for every test function `f` (`expect_projected_step`,
  generalising Stage 1281 `grid_law_moments` from `f = id`). For `f`
  with Lipschitz bound `L` the invariance defect (successor mean minus
  grid mean) is at most `L * eps n` (`defect_bound`), hence tends to
  zero (`defect_tendsto_zero`); along a subsequence, means of `f` and
  of `f` at the successor converge to one limit
  (`expect_subseq_limit`). The step map is Lipschitz in the stock when
  the policy is, constant `1 + Lp` (`step_lipschitz`); policy
  regularity is the Feller-type hypothesis, supplied and named.
- Mean reproduction: mean investment differs from mean depreciation
  requirement by at most `eps n` (`mean_reproduction_bound`, from
  Stage 1281 `grid_law_moments`); exact mean reproduction is a
  refinement-limit statement, not a finite-grid one.
- Headline `invariant_law_refinement_limit`: every tight refining
  grid sequence carries invariant laws whose means subconverge in the
  band, defect vanishes for every Lipschitz `f`, test-function and
  successor means subconverge jointly, and mean reproduction error is
  at most `eps n`.

## Declarations (34)

`gridExpect`, `LipschitzBound`, `expect_mem_Icc`, `expect_abs_le`,
`expect_projected_step`, `defect_bound`, `mean_reproduction_bound`,
`step_lipschitz`, `GridSequence`, `RefinementData`, `ofGridSequence`,
`meanSeq`, `testExpect`, `stepExpect`, `defectSeq`, `mean_in_band`,
`mean_subseq_converges`, `defect_bound_seq`, `defect_tendsto_zero`,
`mean_reproduction_seq`, `expect_subseq_limit`,
`band_tightness_refinement`, `invariant_law_refinement_limit`,
`lip_abs_sub_quarter`, `strictMono_nat_le`,
`negative_escaping_no_tightness`, `negative_tight_without_mesh`,
`negative_selection_matters`, `witnessTech1`, `witnessPol1`,
`witnessGridAt`, `witness_mesh`, `witnessGridSeq`,
`refinement_witness`.

## NEGATIVE boundaries

- `negative_escaping_no_tightness`: without a uniform band, stationary
  grid laws exist at every `n` with mean capital `n`, no uniform bound
  and no convergent subsequence of means (Stage 1281
  `refinement_boundary` transported and strengthened). Tightness
  cannot be dropped or derived from per-grid invariance.
- `negative_tight_without_mesh`: tightness without mesh control does
  not give continuum invariance. The Stage 1281 witness grid (points
  `{0, 1}` in `[0, 1]`, invariant law `witnessLaw`) has invariance
  defect exactly `1 / 4` for the 1-Lipschitz test function
  `|x - 1 / 4|` (mean `1 / 2` at grid capital, `1 / 4` at the
  unprojected successor); on the constant sequence the defect does not
  tend to zero. Mesh control cannot be dropped.
- `negative_selection_matters`: tightness and invariance do not select
  a limit. Two invariant laws on one tight grid have means `0` and
  `1` (Stage 1281 non-uniqueness); alternating the selection gives
  stationary means with no limit. A unique limit law needs an
  ergodicity hypothesis, supplied, never derived here.

## Non-vacuity witness

`refinement_witness`: one shock state, outflow rate `1 / 2`, constant
investment `1 / 4`, grids with points `1 / 2 ± 1 / (n + 2)` in the
band `[0, 2]`, mesh `eps n = 1 / (n + 1) → 0` verified with numbers
in `witness_mesh` (rounding error `1 / (2 * (n + 2))` at either
point). `[0, 2]` is the invariant band at `Ilo = 0`, `Ihi = 1 / 2`,
`δlo = 1 / 4`, `δhi = 3 / 4`, so the band leg applies. Every headline
hypothesis holds; means subconverge in `[0, 2]` and the defect for
`|x - 1 / 4|` tends to zero.

## Acceptance table

| Leg | Status | Source |
|---|---|---|
| Invariant law at every grid | derived | Stage 1281 `grid_stationary_exists`, `ofGridSequence` |
| Grid points in uniform band | **supplied** | `GridSequence.points_in_band` |
| Mesh bound `eps n → 0` | **supplied** (verified at witness) | `GridSequence.mesh_le`, `eps_tendsto`; `witness_mesh` |
| Means in band, subsequence converges | derived | `mean_in_band`, `mean_subseq_converges` |
| Band = invariant band ⇒ successor stays in band | derived | Stage 1195 `band_tightness`, `band_tightness_refinement` |
| Exact projected invariance, all `f` | derived | `expect_projected_step` |
| Defect ≤ `L * eps n`, tends to zero | derived, conditional on Lipschitz `f` | `defect_bound`, `defect_tendsto_zero` |
| Joint subsequential limit of `f` / successor means | derived | `expect_subseq_limit` |
| Step Lipschitz in stock | conditional on supplied policy regularity | `step_lipschitz` |
| Mean reproduction error ≤ `eps n` | derived | Stage 1281 `grid_law_moments`, `mean_reproduction_bound` |
| No tightness ⇒ escaping means | NEGATIVE, derived/cited | Stage 1281 `refinement_boundary` |
| Tight, no mesh ⇒ defect `1 / 4` | NEGATIVE, computed | Stage 1281 witness grid/law |
| Selection matters, no unique limit | NEGATIVE, derived/cited | Stage 1281 non-uniqueness |
| Limit law as measure on `ℝ`, weak convergence | **not claimed** | Prokhorov/Feller in measure topology not in base |
| Uniqueness / full-sequence convergence | **not claimed** | needs ergodicity hypothesis |
| Non-vacuity witness | proved with numbers | `refinement_witness` |

## Supplied vs derived, honestly

Supplied: the grid sequence with points in a uniform band, the mesh
bound `eps n → 0`, the policy and shock process, and Lipschitz
regularity of the policy in the stock for the Feller leg. Derived:
invariant laws per grid, means in the band with a convergent
subsequence, exact projected invariance for all test functions,
defect and mean-reproduction error bounds vanishing under refinement,
joint subsequential limits of test-function and successor means, and
the three NEGATIVE boundaries. The choice of invariant law per grid
is data (`RefinementData.μ`); the headline is about the chosen laws,
and the selection NEGATIVE shows the limit can depend on that choice.

## Not claimed

A limit law as a probability measure on `ℝ`, weak convergence of the
grid laws, or invariance of a limit measure under the unprojected
transition: the limit here is at the level of stationary expectations
of Lipschitz test functions along subsequences. Assembling those
limits into one measure invariant for all bounded continuous test
functions (Prokhorov tightness plus Feller continuity in the measure
topology) is not in the base and is not asserted — that, plus
ergodicity for uniqueness, is why the label is PARTIAL. Mesh control
at general parameters (verified only at the witness). Pathwise
solvency or reproduction from stationary-law identities (Stage 1281
boundary retained). Any number about a real economy. Stage 1332
(compact stochastic capital state) is a neighbouring draft and is not
imported; the band here is the tightness input such a state space
would need, stated directly.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `refinement_witness` already applies `invariant_law_refinement_limit` at the concrete grid sequence.

NEGATIVE. `negative_escaping_no_tightness`, `negative_tight_without_mesh`, and `negative_selection_matters` are the negatives.

OPEN remainder. The grid sequence, band, and mesh bound remain supplied.
