# Stage 1195: Stationary distribution of the stochastic compute economy

Module: `formal/StationaryDistributionComputeGE.lean`
Namespace: `StationaryDistributionComputeGE`
Status: **PARTIAL**

Wave 5 (stochastic ownership economy, milestone C). This is the
long-run leg: a stationary law over shock states (Stage 1110) joined
to state-contingent aggregates, giving stationary means of output,
rent, wages, the compute bill, investment and depreciation
requirement; the two-state closed form; the long-run ownership share;
tightness of compute capital from the Stage 1190 invariant band; and
the boundaries: non-uniqueness and non-convergence without
ergodicity, and mean reproduction without solvency. Stationary means
are *stationary-law* statements, the band is *pathwise*, solvency
comparisons use the Stage 1192 quantifiers, and almost-sure language
appears only in `share_long_run`, where an ergodic measure on
histories is supplied as in the Stage 638 family. Ergodicity is
supplied, never derived.

**Supplied:** the kernel and its stochasticity, the state-contingent
aggregate processes (output, rent, wage, compute bill, investment,
stock), the replacement policy and band data, the ergodic measure and
return process in `share_long_run`, patience weights and initial
shares. **Derived:** existence of a stationary law and of stationary
means with the resource identity in mean, reproduction in mean from
mean stationarity, the two-state closed form with gap and
convergence, the share long run, band tightness with bounded means,
affinity of means in the law, and the two NEGATIVE boundaries.
Nothing about the shock law is derived beyond stationary laws and
means.

## Results

- `StationaryAggregates`, `ErgodicRegime`: the stationary mean of an
  aggregate under a law (Stage 1188 `meanUnder`, not a new sum), and
  the supplied hypothesis of exactly one stationary law.
- `stationary_aggregates_exist` (stationary-law): some stationary law
  exists (Stage 1110 `exists_stationary`); the statewise resource
  identity rent + wage + compute bill = output averages to the same
  identity in mean; bounded aggregates have means within the bound;
  a constant aggregate is its own mean (deterministic Stage 1186
  regression); one kernel step moves no stationary mean.
- `stationary_reproduction_mean` (stationary-law): mean stationarity
  of the state-contingent stock under Stage 1188 outflow rates gives
  mean investment = mean depreciation requirement, `E[I] = E[δcS *
  Kc]`. Ordered strictly below Stage 1186 pathwise reproduction and
  Stage 1192 pathwise solvency, not identified with either.
- `two_state_closed_form` (stationary-law): stationary law
  `![q / (p + q), p / (p + q)]` (Stage 1047 `two_state_law`), means
  are that weighted average, good-state probability unique (Stage
  1041 `stationary_unique`), gap `(1 - p - q)^n` (Stage 1041
  `iterate_gap`), convergence from any start when `0 < p + q < 2`
  (Stage 1041 `converges`).
- `share_long_run` (almost surely, supplied ergodic measure): unique
  highest long-run log return takes the whole share without
  contributions (Stage 638 `share_one_ae`); a non-contributor with
  lower long-run log return vanishes relative to a higher-return
  holder even when others contribute (`contrib_ratio_zero_ae`).
- `share_concentration_floor` (pathwise): unequal patience
  concentrates ownership on the most patient type with no interior
  stationary division under full sale (Stage 1181
  `patient_concentration`, `no_interior_stationary_unequal`);
  equal-grant issuance below full sale holds every type above the
  positive issuance floor (Stage 1181 `stationary_distribution`).
  The stationary share distribution is degenerate except under
  floors.
- `band_tightness` (pathwise + stationary-law): compute capital stays
  in the Stage 1190 invariant band on every history
  (`band_invariant_compute`); means of band-bounded aggregates lie in
  the band under any law; the mean of the stock itself lies in the
  band at every date. Tightness as band plus bounded means, not an
  invariant law for `Kc`.
- `mixture_stationary` (stationary-law): convex mixtures of
  stationary laws are laws and stationary (Stage 1047
  `stationary_convex`); aggregates are affine in the law, so
  non-uniqueness propagates linearly to means.
- `stationary_not_unique_not_convergent` (NEGATIVE): the flip kernel
  has a stationary law but no convergence off `1 / 2` (Stage 1049
  `flip_boundary`); the identity kernel on two states has two
  stationary laws with aggregate means `0` and `1` and is not an
  ergodic regime. "The" long-run distribution does not exist without
  an ergodicity hypothesis.
- `stationary_aggregates_of_stochGE` (composition): rent, wage
  bill, compute bill and output of a Stage 1193 economy are read at
  the constant history of each state. Stage 1193 clearing supplies
  statewise exhaustion. A stationary law for the technology kernel
  exists. Mean factor payments exhaust mean output. Each mean is
  its factor share times mean output.
- `mean_reproduction_not_solvency` (NEGATIVE): under the uniform law
  (stationary for the flip kernel) mean investment equals mean
  requirement while the bad state underinvests, expected cash is
  positive, insolvent mass is `1 / 2`, and law and pathwise solvency
  fail (Stage 1192 `expected_solvent_not_pathwise`). Average balance
  does not imply survival.

## Design corrections / deviations

1. **Stage 1193 composition.** `StochasticWorkerOwnerGEPartialDepreciation`
   is imported. Rent, wage bill, compute bill and output are bound
   in `stationary_aggregates_of_stochGE`. The general theorems still
   take supplied aggregate processes. The Stage 1193 economy itself
   is supplied.
2. **`StationaryAggregates` is Stage 1188's `meanUnder`.** The design
   wrote the sum out; Stage 1188 already defines exactly that mean,
   so the definition here is `meanUnder μ f` rather than a competing
   sum (build on, do not rederive).
3. **Two-state convergence is sufficiency plus endpoint failure, not
   an iff.** Stage 1041 proves convergence for `0 < p + q < 2` and
   non-convergence at the flip endpoint `p + q = 2`; no converse for
   general `p + q ≥ 2` is in the repo, so none is claimed. The
   endpoint is the first NEGATIVE.
4. **Contribution floor corrected.** The design read
   `contrib_ratio_zero_ae` as "with contributions the floor
   survives"; the theorem actually says a non-contributor vanishes
   relative to a higher-return holder even when others contribute.
   It is stated that way in `share_long_run`, and the floor that
   survives is Stage 1181's issuance floor in
   `share_concentration_floor`.
5. **Mean reproduction hypothesis made explicit.** The design's
   "1190 policy averaged" is stated as mean stationarity of the
   state-contingent stock (mean next stock = mean stock) implying
   `E[I] = E[δcS * Kc]`; no statewise policy identity is assumed, so
   the mean statement is genuinely weaker than the pathwise ones.
6. Explicit imports of `StochasticEconomy` and
   `ComputeTechnologyMarkovShocks` added to the design list (kernel
   stochasticity, `TechShock`/`δcS`/`meanUnder` are referenced
   directly; both are transitive through Stage 1190 but are named
   here).

## Limits

PARTIAL: stationary means over shock states are proved, but there is
no invariant law for compute capital `Kc` on `ℝ`: band tightness is
not an invariant distribution, and constructing one needs
Feller/continuity machinery not in the repo (named open, as in Stage
1132). Uniqueness and convergence hold only under supplied ergodicity
hypotheses; no convergence rates beyond the two-state gap. The
composition binds aggregates to a supplied Stage 1193 economy. Not
claimed: a capital invariant law on a continuum, uniqueness or
convergence in general, mean reproduction implying solvency, dividends
insuring wages, any number about a real economy.

Imports: `StochasticEconomy`, `MarkovStationary`, `InvariantLaws`,
`MarkovShocks`, `StochasticBoundaries`, `ErgodicShares`,
`ComputeTechnologyMarkovShocks`, `StochasticComputeCapitalPolicy`,
`StochasticComputeSolvency`, `UnequalPatienceComputeGE`,
`StochasticWorkerOwnerGEPartialDepreciation`. Manifest,
lakefile root and axiom-log entries follow CI confirmation.

## Backfill witness / NEGATIVE

Status remains **PARTIAL**; no label upgrade. The module now has
2 definitions + 12 theorems, each theorem with qualified
`#print axioms`. `stationary_aggregates_exist_witness` applies
`stationary_aggregates_exist` by name on `Fin 2` with constant kernel
`1 / 2` and constant rent/wage/bill/output `1, 2, 3, 6`.
`stationary_aggregates_exist_drop_hexhaust_NEGATIVE` keeps that model,
drops the named hypothesis `hexhaust` (output `7`), and shows the
mean resource identity then fails under every law. These additions
were not compiled in this backfill round; CI is the verdict.
