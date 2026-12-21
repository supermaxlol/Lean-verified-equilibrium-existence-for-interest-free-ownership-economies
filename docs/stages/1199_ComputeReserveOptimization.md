# Stage 1199: ComputeReserveOptimization

Wave 6 (risk allocation, incomplete markets, viability). Stage 1192 sized
reserves by feasibility under three quantifiers; this stage prices the
reserve. For finite-state loss `L` under law `μ` and holding cost `κ` per
unit, `reserveCost μ L κ R = κ * R + ∑ s, μ s * max (L s - R) 0` is holding
cost plus expected shortfall. The cost is piecewise linear with slope
`κ - tailp μ L R` between loss levels; every result is that slope read at a
different quantifier or price.

**Status: PARTIAL** (per design). 2 definitions + 11 theorems + 3 private
slope/tail lemmas, each theorem with qualified `#print axioms`; no
sorry/admit.
One-period / stationary sizing against a supplied law. Dynamic reserve
control, sizing under an estimated law, joint reserve–pool optimisation
(Stage 1198), and deriving `κ` from household optimisation (Stage 1190
Euler leg) are named open.

## Imports

`LossReserve` (Stage 806: `excess`, `tstar`, `tailp`, `full_iff`,
`paid_mean`, `cover_eps`), `ReserveChoice` (`covers_iff`, `d_const`),
`RepeatedShocks` (`least_dynamic_reserve`, `one_date_needed`),
`StochasticComputeSolvency` (Stage 1192: `insolventMass`, `LawSolvent`,
`PathwiseSolvent`, `persistent_shortfall_any_quantifier`),
`ObsolescenceReserve` (Stage 812: `jump_covered`, `rstar_feasible`,
`own_floor`, `Kown`), `ComputeTechnologyMarkovShocks` (Stage 1188:
`TechShock`, `requiredS`, `scrapMass`), `CorrelatedComputeShockLaw`
(Stage 1189: `adverse_correlation`). Stage 1195 is in `formal/` but not
imported: the law `μ` is supplied, and a Stage 1195 stationary law can be
substituted for `μ` without restating any theorem. `ReserveCover.opt_exists`
is the existence pattern (compactness + continuity), not imported since the
pattern is re-run on `reserveCost` directly. All section-implicit citations
supply named arguments.

## Definitions

- `shortfallAt L R s = max (L s - R) 0`: Stage 806 `excess` with capacity
  read as reserve (proved equal in `paid_plus_shortfall`).
- `reserveCost μ L κ R = κ * R + ∑ s, μ s * shortfallAt L R s`.

## Theorems

1. `optimal_reserve_exists`: for `0 ≤ κ ≤ 1`, losses in `[0, B]`, a global
   minimiser exists in `[0, B]` (continuity on the compact interval;
   outside, cost exceeds the nearer endpoint by direct computation: below
   `0` the shortfall pays even zero losses, above `B` only holding cost
   grows).
2. `quantile_rule`: any global minimiser satisfies the finite-state
   quantile bracket `tailp μ L Rstar ≤ κ ≤ tailp μ L R1` for all
   `R1 < Rstar`, `tailp μ L R2 ≤ κ` for all `R2 > Rstar`. Extremes: `κ ≥ 1`
   makes `0` optimal, `κ = 0` makes full reserve `B` optimal, full cover
   iff `tstar L 0 ≤ Rstar` (`full_iff`). Needs `[Nonempty S]` for `tstar`.
3. `worst_run_vs_quantile`: a reserve paying every date of a realised loss
   path (`least_dynamic_reserve` refill sense) dominates any quantile
   reserve bounded by the worst loss when the worst state is realised; the
   worst-run requirement strictly exceeds the one-period worst loss under
   repetition (`d_const`: constant loss `10` needs `20` by date 2); reserve
   alone at zero capacity covers repeated worst-case claims iff the worst
   claim is zero (`covers_iff`): covering is capacity, not stock. The
   signed gap is the price of the pathwise quantifier.
4. `correlation_raises_cost_not_reserve`: Stage 1189 diagonal mass shift
   weakly raises `reserveCost` at every reserve level (hence the minimum
   cost), but the minimiser can fall: equal mean `5`, `κ = 3/5`, constant
   loss optimally reserved at `5`, spread `![0, 10]` at `0`.
5. `chebyshev_bound_honest`: Chebyshev reserve `mean + √(var/κ)` has tail
   mass `≤ κ` (`cover_eps`), cost at least the optimum, and can exceed the
   largest possible loss (`![0, 10]`, `κ = 1/4`: reserve `15 > 10`).
   Moment sizing is sufficient, not optimal.
6. `obsolescence_reserve_leg`: obsolescence component inside Stage 1188
   `requiredS`; buffer share `≥ δo s` covers the jump (`jump_covered`);
   Stage 1188 `scrapMass` is Stage 1192 `insolventMass` of the scrap
   margin; retention `δb / y` feasibility and capacity floor
   (`rstar_feasible`, `own_floor`) as the flow form of the stock reserve.
7. `expected_cost_optimum_not_solvent` (NEGATIVE): at `κ > 0` an optimal
   reserve with positive tail beyond it leaves positive insolvent mass
   (`≤ κ` by the bracket) and is not law-solvent: the optimum chooses a
   controlled failure mass. Retained: `persistent_shortfall_any_quantifier`
   verbatim: optimisation does not repeal Stage 1150/1192.
8. `paid_plus_shortfall`: expected paid plus expected shortfall is the
   mean loss (`paid_mean`); `shortfallAt = excess`. The reserve reallocates
   the loss, it does not destroy it.
9. `degenerate_recovers`: constant loss: cost `κ * R + max (c - R) 0`,
   minimised at `R = c`, tail mass the step function at `c`.

## Corrections to design

- **Theorem 4 as designed is false.** "Shifting loss mass into common bad
  states at equal mean raises `Rstar`" fails under convex order: a
  mean-preserving spread raises expected shortfall at every reserve and
  raises the optimal *cost*, but the optimal *reserve* (a quantile) can
  fall when holding is expensive. Counterexample proved in theorem 4
  (constant `5` vs `![0, 10]`, `κ = 3/5`, minimisers `5` vs `0`, equal
  mean). Restated as cost monotonicity plus the counterexample.
- **Quantile extremes are optimality, not uniqueness.** Design "`κ ≥ 1`
  recovers `Rstar = 0`, `κ → 0` recovers `tstar`": flat cost stretches
  make minimisers non-unique (e.g. `κ = 1`, constant loss: every reserve in
  `[0, c]` is optimal). Stated as: `0` (resp. `B`) is *an* optimum; full
  cover characterised by `tstar L 0 ≤ Rstar` via `full_iff`.
- Quantile bracket stated in finite-state form (`tailp Rstar ≤ κ ≤
  tailp R1` for `R1 < Rstar`) rather than `P(L > Rstar) ≈ κ`; the two
  differ exactly by the atom at `Rstar`, which the bracket keeps visible.

## Supplied vs derived

Supplied: loss process, law, holding cost `κ`, loss bound, correlation
shift. Derived: optimal reserve, quantile bracket, quantifier price gap,
correlation cost monotonicity and its reserve counterexample, Chebyshev
over-reserve gap, insolvent mass of the optimum.

## Risks

- `cost_slope` pointwise case split and `Finset.sum_filter` tail
  conversion; `hdiff` sum manipulation.
- `optimal_reserve_exists`: `Continuous.max` construction via
  `Continuous.max` combinator, `IsCompact.exists_isMinOn` application form
  (`hmin ⟨_, _⟩`), endpoint cost computations.
- `quantile_rule` `κ ≥ 1` direct-cost computation (duplicated from
  existence proof); `full_iff` citation with `[Nonempty S]`.
- Example computations: `Fin.sum_univ_two` + `show` beta/`![0, 10]`
  reduction in theorem 4; `Matrix.cons_val_*` simp set for mean/variance
  in theorem 5.
- `adverse_correlation` conclusion matching the unfolded `reserveCost`
  sum up to beta reduction for the `linarith` step.
- Unused-hypothesis lint: `_hκ` (theorem 7, positivity is in the statement
  for the economic reading; the proof needs only the tail hypothesis) and
  `_hc` (theorem 9) are underscore-named.

## Backfill witness / NEGATIVE

Status remains **PARTIAL**; no label upgrade.
`optimal_reserve_exists_witness` applies `optimal_reserve_exists` by
name at the uniform law on `Fin 2`, losses `![0, 10]`, `κ = 1 / 2`,
`B = 10`. `optimal_reserve_exists_drop_hκ1_NEGATIVE` keeps that law
and loss, drops the named hypothesis `hκ1` at `κ = 2`, and shows no
reserve in `[0, 10]` is then a global minimiser (reserve `-100` has
cost `-95`). These additions were not compiled in this backfill
round; CI is the verdict.
