# Stage 1002: RamseyDecentral (decentralising the optimal path through ownership, wages and returns)

File: [`formal/RamseyDecentral.lean`](../../formal/RamseyDecentral.lean) (19 audited declarations; imports Mathlib, `RamseySufficient`, `RamseyOwnership`, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence.

Setting: resources `f(K) = A K^α + (1-δ)K`, log utility, `0 < β < 1`. A firm uses capital
and one unit of labour, output `A K^α L^(1-α)` (Stage 966). One household owns all capital
and supplies all labour.

**Prices.**

* `rent_marginal`: the rent `r(K) = α A K^(α-1)` is the marginal product of capital.
* `wage_marginal`: the wage `w(K) = (1-α) A K^α` is the marginal product of labour at `L = 1`.
* `out_one`, `firm_exhaust`: rent plus wages is all of output at every capital stock (Stage
  966 with `L = 1`).

**Budget.** An owner of `a_t` units earns the gross return `R_t = 1 - δ + r_t`:
`c_t + a_{t+1} = R_t a_t + w_t`.

* `budget_resources`: `R(K) K + w(K) = f(K)`.
* `household_cons_eq`: holding the whole stock, the household consumes `f(k_t) - k_{t+1}`.

**The household at given prices.** For any price sequences `R_t`, `w_t`:

* `household_gain_bound`, `household_le_tail`, `household_optimal`: a plan meeting the Euler
  equation `c_{t+1} = β R_{t+1} c_t` and transversality `β^T a_{T+1}/c_T → 0` does at least as
  well as every plan with nonnegative holdings, positive consumption and a convergent utility
  sum. The proof is Stage 980's telescoping argument with a linear budget.

**Planner and market agree.**

* `equilibrium_cons`, `equilibrium_euler`, `goods_clear`: along a planner path with
  `R_t = R(k_t)`, `w_t = w(k_t)`, the household that holds `k` consumes the planner's
  consumption, meets its Euler equation, and goods clear.
* `planner_is_equilibrium`: if the planner path meets Euler and transversality, holding the
  whole stock is the household's optimal plan at those prices. The optimum is a competitive
  equilibrium.
* `equilibrium_is_planner`: if the household's Euler equation and transversality hold at the
  prices its own aggregate path generates, that path is optimal for the planner (Stage 980).
  The equilibrium is efficient.

**The Euler equation is the ownership return of Stage 358.**

* `euler_iff_ownership`, `euler_iff_ramsey_return`: with positive consumptions,
  `c_{t+1} = β R c_t` is exactly Stage 358's Ramsey rule (`ramsey_log`) with growth
  `1 + g = c_{t+1}/c_t`, that is `R = (1 + g)/β`.
* `path_return`: along a planner path the return on owning capital, `R(k_{t+1})`, equals
  `(c_{t+1}/c_t)/β` at every date. The required return is paid by ownership; no lending
  contract is involved.

Status: **PROVED** for one representative household.

## Not claimed

Several households. With `δ = 1`, Stage 949 splits income between one capital holder and
wage earners, and Stage 950 (restated in Stage 1001 as `workers_save_one`) shows that on a
transition from low capital the wage earners would want to save. So the hand-to-mouth split
is not an equilibrium on every path, and the equilibrium transition with several saving
households is open. For `δ < 1`, existence of a planner path meeting Euler and
transversality from an arbitrary `K_0` is not proved in this library (Stage 999), so these
results are conditional on such a path.

Update (Stage 1119): the planner-market equivalence now holds for any concave utility, using supergradients in place of log derivatives.

## Backfill audit

Witness: `path_return_witness` applies `path_return` by name at
`α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0` on the constant path `1`,
whose consumption is constantly `2` and which meets the Euler
equation since the gross return there is `2`. NEGATIVE:
`path_return_NEGATIVE` drops the single named hypothesis `heu` (the
Euler equation along the path) in the same model; on the constant
path `4` consumption is constantly `4`, hence positive, but the gross
return there is `3 / 2`, not `(4 / 4) / β = 2`, so the conclusion
fails without `heu`.
Label: PROVED, aligned with the formal header (one representative
household), not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
