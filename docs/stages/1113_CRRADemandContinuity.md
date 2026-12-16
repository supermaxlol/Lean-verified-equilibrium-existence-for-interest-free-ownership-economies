# Stage 1113: CRRADemandContinuity (CRRA demand moves continuously with state prices)

File: [`formal/CRRADemandContinuity.lean`](../../formal/CRRADemandContinuity.lean) (7 audited declarations; imports `IncompleteMultiAsset`, `CRRAValueIteration`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. CRRA demand continuity at positive state prices. Price fixed point and equilibrium existence are OPEN.

**Results.**

* `floor_bound`: at an optimum, every state's consumption below half the endowment's smallest payoff `m` obeys `π s x_s^{-γ} (m/2) ≤ (∑ π) m^{-γ} (W/c)`, where `c` bounds the state prices from below and `W` bounds wealth from above.
* `floor_pos`: consumption therefore has a positive floor in every state, uniform over all state prices at least `c` with wealth at most `W`. This is the uniform interiority bound that Stage 380 named as missing.
* `upper_bound`: consumption is at most `W / c` in every state.
* `payoff_continuous`: if positive state prices `ψ_n` converge to positive `ψ`, the optimal payoffs at `ψ_n` converge to the optimal payoff at `ψ`, for any CRRA coefficient `γ > 0` and any (possibly incomplete) asset payoffs.
* `portfolio_continuous`: with non-redundant assets the optimal portfolios themselves converge.

* `payoff_without_probability_NEGATIVE` (NEGATIVE): without positive state probabilities, optimal payoffs need not converge. Every affordable payoff is then optimal.

**Built on.** Stage 380 (`exists_optimum`, `optimum_payoff_unique`, `hasDeriv_line`, `deriv_nonpos`, `isClosed_Mset`, `payL`, `cost_qp`, `pay_line`, `cost_line`), Stage 768 (`root_pow`).


## Not claimed

The fixed point over prices, which must handle state prices tending to zero. Continuity in asset prices when several state-price vectors give the same asset prices (Stage 414 states demand in asset prices). Equilibrium existence for Stages 375, 380 and 414 stays OPEN.
