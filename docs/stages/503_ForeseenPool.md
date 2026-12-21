# Stage 503: ForeseenPool

Status: PARTIAL

File: [`formal/ForeseenPool.lean`](../../formal/ForeseenPool.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 14 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

Households that foresee the pool.

Common beliefs `π`. Portfolio payoffs are pooled at rate `τ`: household `h` keeps `1 − τ` of its payoff and
receives `τ/N` of all payoffs. Each household knows this, counts its own effect on the pool and takes
the others' plans as given. Write `keep = 1 − τ + τ/N` for what a unit of own payoff leaves it.

(i) `proportional_eqm`: the stage-490 equilibrium can be chosen so that household `h` holds the
    fraction `S_h / A` of every issue (`A` is total savings).
(ii) `foreseen_optimal`: that portfolio is optimal for a household that foresees the pool, at every
     rate. So prices, capacities and portfolios are those of stage 490, whatever rate is expected.
(iii) `pooled_payoff`, `rate_preference`, `vote_up`, `vote_down`: after pooling `h` has
      `((1 − τ) S_h + τ A/N) w_s / A`; it wants a higher rate exactly when its savings are below the mean.
      If at least half of the households are at or below the mean, full pooling is undefeated; if at
      least half are at or above, no pooling is.
(iv) `foreseen_saving`: when consumption and saving are also chosen, the best plan against a rate and
     the others' savings saves `S` with `keep (γ y − (1 + γ) S) = (τ/N) (A − S)`.
(v) `total_saving`, `crowding_out`: in any such profile with common `γ`, total saving is
    `γ k Y / (1 + γ k)` with `k = keep`, `Y` total income: strictly less than `γ Y / (1 + γ)` when `τ > 0`, `N > 1`.
(vi) `equal_saving_exists`: with equal incomes such a profile exists.

So foreseeing the pool leaves portfolios unchanged here but lowers saving, and the constant saving
rate of stages 493–497 is not the choice of households that foresee pooling.

Limits: common beliefs; only portfolio payoffs are pooled (no founders' surplus, no private
losses); each household treats the rate as independent of its own plan; with unequal incomes the
saving profile in (iv) may fail to be interior and existence is not shown.
## Witness/NEGATIVE backfill
- `crowding_out_witness`: `γ = 1`, `τ = 1/2`, `N = 2`, `Y = 4` (`keep (1/2) 2 = 3/4`); all hypotheses checked and `crowding_out` applied.
- `crowding_out_NEGATIVE`: same `γ`, `τ`, `Y` with named hypothesis `hN` (`1 < N`) dropped at `N = 1`; then `keep (1/2) 1 = 1`, both sides equal `2`, and strict crowding out fails.
- Composition: `crowding_out` compares the `total_saving` formula at `k = keep τ N` against no pooling. Label remains PARTIAL: unequal-income interior saving existence is still not shown.
