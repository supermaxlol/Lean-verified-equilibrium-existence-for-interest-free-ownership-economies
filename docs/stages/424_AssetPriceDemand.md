# Stage 424: CRRA demand in incomplete markets is continuous in asset prices

Status: PROVED

File: [`formal/AssetPriceDemand.lean`](../../formal/AssetPriceDemand.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 12 declarations with qualified `#print axioms` lines (10 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Results
- `budget_eq`, `opt_congr`, `dem_congr`: the value of a marketed payoff depends on the state
  prices ψ only through the asset prices q = qp ψ d. So optimality, and the stage-382 demand,
  depends on ψ only through q.
- `qdem`, `qdem_eq`, `qdem_opt`: demand defined directly as a function of arbitrage-free
  asset prices. It equals `dem ψ` for every ψ > 0 that prices the assets at q.
- `qdem_continuousAt`: if the pricing map ψ ↦ q is onto, demand is continuous at every
  arbitrage-free q. The proof uses a linear right inverse as a continuous local choice of ψ(q) > 0.
- `noArb_open`, `qdem_continuousOn`: the arbitrage-free prices form an open set, and demand is
  continuous on all of it.
- `aggregate_continuousAt`: the aggregate demand of finitely many CRRA households, each with
  its own γ > 0 and beliefs, is continuous.
- `portfolio_continuousAt`: if no nonzero portfolio pays zero in every state, the optimal
  portfolio (not only the payoff) is continuous in asset prices.

## Hypotheses
- One good per state and one date.
- CRRA marginal utility c^(−γ), γ > 0. Logarithmic utility is the case γ = 1.
- Endowments are spanned by the assets and pay a positive amount in every state.
- The pricing map is onto, so there are no redundant assets in price form.
- Short sales are allowed.

## Not claimed
- The other two stage-414 hypotheses for CRRA households:
  - the budget bound q_j · D_j ≤ W with nonnegative demand;
  - excess demand at the lowest price of each issue.
- Existence of a CRRA multi-issue equilibrium with production.
- The fixed point over prices that stage 382 leaves open.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_qdem_continuousAt` applies `qdem_continuousAt` and `qdem_opt` to one state, one asset paying `1`, `π = ![1]`, log utility, endowment `![1]`, `ψ0 = ![1]`; surjectivity of the price map is checked directly (state price `q` generates asset price `q`).
* NEGATIVE: `qdem_opt_NEGATIVE` drops `hψ : ∀ s, 0 < ψ s` in the same economy at `ψ = ![0]`: asset price `0` is not arbitrage-free, `qdem` there is `0` by definition, and the zero payoff is not optimal.
* Composition: The headline composes state-price demand continuity (stage 380s incomplete-markets demand) with the price map; the witness instantiates the complete one-asset case.
* Hollow test: Continuity and optimality of demanded payoff are derived; utility and payoffs are supplied. Label unchanged: PROVED.
