# Stage 1013: IntegratedIssuance (endogenous ownership issuance and its price)

File: [`formal/IntegratedIssuance.lean`](../../formal/IntegratedIssuance.lean) (19 audited declarations; imports Mathlib, `EnterpriseInvest`, `ManySaverStable`). Result: **PROVED** for the claims below (label as in the formal header). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Stage 1012 lets the enterprise finance investment `I = K' - (1 - δ) K` by selling
`γ = I / ((1 - δ) K)` new units per unit outstanding (`EnterpriseInvest.issueRate`) at the
price `p = (1 - δ) K` (units outstanding normalised to one). This stage asks what share
dynamics that financing induces, and how they compare with the many-saver map
`stepK γ λ κ s = issue γ λ (saveStep κ s)` of Stages 909 and 984.

**The price.**

* `price_pos`: `p = (1 - δ) K > 0` for `δ < 1`, `K > 0`. `factor_prices_pos`: the wage and the
  rent are positive too (Stage 1005).
* `rate_pos`: `γ > 0` exactly when `I > 0`.
* `full_depreciation_breaks`: with `δ = 1` the price is zero, and selling units at that price
  raises nothing, so no positive investment can be financed this way. Financing by fair-price
  issuance needs `δ < 1`.

**The induced share dynamics, exactly.**

* `stepK_priced`: for any `γ`, `λ`, the many-saver map is the priced issue of Stage 884 applied
  to the post-saving holdings `x = saveStep κ s`, with bids proportional to `x`.
* `stepK_one`: with every new unit sold for money (`λ = 1`), `stepK γ 1 κ s = saveStep κ s`.
* `endogenous_issue`: put `γ = issueRate δ K I` and bids `b_j = I x_j`. Then the clearing price
  is `p = (1 - δ) K` (fair), every household's value transfer is zero, and the shares after the
  sale are exactly `stepK γ 1 κ s`. So the financing of Stage 1012, preceded by the saving step,
  produces the many-saver map with `λ = 1`, and no value moves between households.
* `value_share`: in general, with `γ = issueRate δ K (Σ b)` and any bids, household `i`'s share
  after the sale is `((1 - δ) K s_i + b_i) / K'`: its share of value is its old value plus what
  it paid, over the new capital stock.

**The gap, stated precisely.**

* `grant_transfer`: the equal-grant part of `stepK` (the fraction `1 - λ` of new units given
  equally) is a value transfer. With bids proportional to `x` and the sold part priced at value,
  household `h` receives `V₀ (1 - λ) γ (1 + λ γ) / (1 + γ) · (1/n - x_h)`.
* `grant_transfer_zero_iff`: for `λ < 1`, `γ > 0`, `V₀ > 0`, that transfer is zero exactly when
  `x_h = 1/n`. So `stepK` with `λ < 1` is **not** transfer-free: it moves value from holders
  above the average share to holders below it. Only `λ = 1` is transfer-free, and there the
  issuance rate does not enter the share map at all.
* `patience_gap`: if instead households keep their old units and bid for new ones in proportion
  to `κ_j s_j` (Stage 884's patience bids), the shares after the sale are
  `(s + γ saveStep κ s) / (1 + γ)`, and they differ from `stepK γ 1 κ s` by
  `(s_i - saveStep κ s i) / (1 + γ)`. `patience_gap_zero_iff`: the two agree exactly when
  `saveStep κ s = s`.

**Paths.** `sharePath γ λ κ x₀` is the many-saver path with a date-dependent issuance rate
`γ_t`.

* `sharePath_simplex`, `sharePath_floor`: with `γ_t ≥ 0`, `0 ≤ λ ≤ 1`, `κ > 0` the path stays on
  the simplex, and from date one every share is at least `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1}))`.
* `invest_path_simplex`: in particular with `γ_t = issueRate δ K_t I_t` and `I_t ≥ 0`.
* `sharePath_one`: with `λ = 1` the path does not depend on the issuance rates at all.

Status: **PROVED** for the claims above.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_grant_transfer_zero_iff`: `grant_transfer_zero_iff` applied by name at two households
  with shares `(1, 0)`, `γ = 1`, `lam = 1 / 2`, `V0 = 2`, household `0`.
* `grant_transfer_zero_iff_NEGATIVE_dropping_hl1`: same model at `lam = 1`, dropping the named
  hypothesis `hl1` (`lam < 1`); with no grant part the transfer is zero although household `0`'s
  share `1` is not the average `1 / 2`, so the equivalence fails.

## Not claimed

That the saving step `saveStep` (households keep the fraction `κ_i` of
their holding) is the outcome of optimal saving: the fractions `κ_i` are given. That
`stepK` with `λ < 1` can be financed without a transfer: `grant_transfer` shows it cannot.
