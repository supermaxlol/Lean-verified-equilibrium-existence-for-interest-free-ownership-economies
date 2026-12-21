# Stage 1012: EnterpriseInvest (enterprise production and investment financed by issuing ownership)

File: [`formal/EnterpriseInvest.lean`](../../formal/EnterpriseInvest.lean) (32 audited declarations; imports Mathlib, `HouseholdState`, `VotedPricedIssuance`). Count corrected in this round (the note previously said 25, which did not match the 32 `#print axioms` lines in the formal file); no formal change was made in this round, and there is no new compile or CI verdict in evidence for this note correction.

Result: **PROVED** for the claims below.

One enterprise produces `Y = A K^α L^(1-α)`, `0 < α < 1`, `A > 0` (Stage 1005). Profit at
factor prices `r`, `w` is `π(K, L) = Y - r K - w L`.

**Profit maximisation.**

* `rent_mul`, `wage_mul`: `r K = α Y` and `w L = (1 - α) Y` at the marginal products.
* `cd_le`: `x^α y^(1-α) ≤ α x + (1 - α) y` for `x ≥ 0`, `y > 0` (Bernoulli's inequality).
* `output_le`: output at any `K ≥ 0`, `L > 0` is at most `r_0 K + w_0 L`, with `r_0`, `w_0`
  the marginal products at `(K_0, L_0)`.
* `profit_max`, `profit_at`: at those prices `(K_0, L_0)` maximises profit, and the maximum is
  zero.
* `foc_K`, `foc_L`: if an interior `(K_0, L_0)` maximises profit at `(r, w)`, then `r` and `w`
  are the marginal products there.
* `demand_iff`: an interior plan maximises profit exactly when prices are its marginal products.

**Zero profit under constant returns.**

* `zero_profit`: `w L + r K = Y` (Stage 1005's `euler`).
* `prices_per_worker`: the prices are Stage 966's `mpk` and `wage` at `k = K / L`.
* `zero_profit_crs`: the same identity from Stage 966's `exhaust`.

**Investment financed by issuing ownership.** `I = K' - (1 - δ) K` (`invest`,
`law_of_motion`). After paying out the rent the enterprise holds `V_0 = (1 - δ) K`. With units
outstanding normalised to one, it sells `γ = I / V_0` new units (`issueRate`), all for money
(`λ = 1` in Stage 884). Households bid `b_h ≥ 0` with `Σ b = I`.

* `Finances δ K I γ`, the financing equation `(1 - δ) K γ = I` with no division:
  `eq_issueRate_iff` (for `δ < 1`, `K > 0`, it holds exactly when `γ = issueRate δ K I`),
  `finances_issueRate`, `finances_unique` (at most one `γ` for `δ ≠ 1`, `K ≠ 0`), and
  `finances_delta_one_NEGATIVE` / `full_depreciation_financing_NEGATIVE` (at `δ = 1` no `γ`
  finances nonzero `I`).
* `finances_witness`: concrete witness applying `eq_issueRate_iff` at `δ = 1 / 2`, `K = 4`,
  `I = 6`, `γ = 3`. `eq_issueRate_NEGATIVE_dropping_delta_lt_one`: the pre-existing NEGATIVE
  dropping `δ < 1` at `δ = 1`, `K = 4`, `I = 6`, `γ = 0`; note its mechanism is the Lean
  division-by-zero value of the quotient at `δ = 1`, flagged here rather than replaced in this
  round.
* `raised`: units sold at `V_0` each raise `I`.
* `fair_price`: Stage 884's clearing price is `V_0`.
* `value_after`: value after the sale is `K'`.
* `capital_per_unit`: `K' / (1 + γ) = V_0`. A unit is not diluted.
* `no_transfer`: every household's value transfer is zero (Stage 884's `fair_sale_neutral`).
  There is no loan and no interest payment.
* `financed_simplex`: ownership after the sale is a distribution.
* `pro_rata_unchanged`: pro-rata bids leave ownership unchanged.
* `rate_nonneg`: `γ ≥ 0` exactly when `I ≥ 0`.
* `invest_step_sum`: with `γ = issueRate`, the many-saver map keeps total ownership one
  (Stage 984's `step_sum`).
* `advance_invest_valid`: the Stage 1010 state moved to `K' = (1 - δ) K + I` with this `γ` is
  valid.

**Goods market.**

* `resource_identity`, `resource_identity_one`: `C + I = Y` exactly when
  `C + K' = Y + (1 - δ) K`; at `L = 1` the right side is Stage 979's `fK(K)`.

## Not claimed

That the bids are households' optimal saving at these prices: Stage 1011 gives optimality at
given prices, and the fixed point that makes bids, prices and investment consistent is not
built. That the split of new units produced by these bids is the many-saver map `stepK`: the
bridge sets the growth rate of the share base equal to the issuance rate, not the split.
Disinvestment (`I < 0`, a buyback) is outside `no_transfer`. Labour market clearing is Stage
1006's, for given capital.
