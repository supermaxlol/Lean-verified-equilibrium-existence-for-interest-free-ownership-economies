# Stage 1109: ReproductionEquilibrium (the infinite-horizon equilibrium path is the reproduction path)

File: [`formal/ReproductionEquilibrium.lean`](../../formal/ReproductionEquilibrium.lean) (7 audited declarations; imports Mathlib, `ReproductionBridge`, `HouseholdSaving`). Not compiled in this backfill round; no CI verdict in evidence. Label **PARTIAL** aligned to the formal header; no mismatch, no upgrade.

Status: **PARTIAL**. Restrictions in the results and not claimed sections remain.

**Results.**

* `sstar_lt_alpha`, `sstar_lt_one`: the patient saving share satisfies `s* < α < 1` whenever `β < 1`, so the two conditions Stage 1019 needed (`s < 1` and `s ≤ α`) hold by themselves at `s*`.
* `holders_euler`: at `s*` the stationary gross return `R = 1 - δ + r` satisfies `β R = 1`.
* `holders_optimal`: every household, from any non-negative wealth, finds the constant plan optimal against every feasible alternative plan at the stationary prices.
* `reproduction_path`: the constant path of the gross stock solves Stage 876's reproduction `x_t = A x_t + C` at every date, and at every date it is the only non-negative solution.
* `reproduction_equilibrium`: there is exactly one stationary state at `s*`. It is a Stage 876 reproduction with positive consumption, Stage 876's ownership prices exist at a non-negative ownership return, and `β (1 + π) = 1`.

* `impatient_share_NEGATIVE` (NEGATIVE): without `β < 1`, `s*` can exceed one. Positive consumption at `s*` then fails.
* `witness_reproduction_equilibrium`: witness applying `reproduction_equilibrium` by name at one type with mass and leisure weight `1`, income `0`, saving fraction `1`, `A = 1`, `α = δ = β = 1 / 2`, `lam = 0`, so `sstar = 1 / 6`; `reproduction_equilibrium_NEGATIVE` drops the single named hypothesis `hβ1` in the same model with `β = 3 / 2`, where `sstar = 3 / 2` and positive consumption fails.

**Built on.** Stage 1015 (`exists_unique`, `sstar_intensity`), Stage 1019 (`stationary_reproduction`, `ownership_prices_apply`, `pi_nonneg_iff`, `pi_sstar`), Stage 1106 (`constant_plan_optimal`), Stage 1009 (`sstar`, `sstar_pos`), Stage 1005 (`prices_pos`), Stage 875 (`leontief_unique`, through Stage 1019).


## Not claimed

The finite-horizon Stage 874 allocation is not shown to equal the reproduction path. Stage 874 has a zero terminal share price, so its allocation cannot be constant up to the last date. Convergence to the stationary state from another start is not claimed.
