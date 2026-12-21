# Stage 1031: StrategicIssuance (an issuer that chooses the issue price)

File: [`formal/StrategicIssuance.lean`](../../formal/StrategicIssuance.lean) (18 audited declarations; imports Mathlib, `SecondaryTrading`). Label: **PROVED**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Stage 887 left bidders with market power out, and took the issue price as the one at which
price-taking buyers buy. Here the issuer chooses the price. The question is how much value a
price above the fair price moves away from buyers, and whether any other price is free of
transfers.

**Part A. The unit model of Stage 887.** A firm worth `V₀` has one unit outstanding, issues
`γ` new units, sells `λ γ` of them at price `p` and grants `(1 - λ) γ` equally. After the sale
a unit is worth `v(p) = (V₀ + p λ γ) / (1 + γ)`. Write `d = 1 + (1 - λ) γ` and
`p* = V₀ / d`.

* `buyerGain`, `holderGain`, `grantValue`: what the buyers of the sold units, the holder of
  the old unit and the grant recipients gain. `gains_sum_zero`: the three add up to zero.
* `buyerGain_eq`: `buyerGain = -λ γ d (p - p*) / (1 + γ)`. Every unit of price above `p*`
  moves `λ γ d / (1 + γ)` of value away from buyers.
* `transfer_free_iff`: for `λ γ > 0` the buyers' gain is zero exactly at `p = p*`.
  `above_transfers`: above `p*` buyers lose, and the holder and the grant recipients gain
  exactly that amount.
* `holderGain_strictMono`: the holder's gain rises strictly with the price.
* `no_monopoly_optimum` (**NEGATIVE**): against captive buyers, who buy `λ γ` units at any
  price, the issuer has no best price. Every price is beaten by a higher one.
* `budget_monopoly`: against captive buyers with total budget `B`, the issuer's unique best
  price is Stage 884's clearing price `B / (λ γ)`. `budget_extraction`: the value it moves from
  buyers is `(B d - λ γ V₀) / (1 + γ)`, positive exactly when `B > λ γ p*`.
* `price_taking_no_power`: against price-taking buyers (Stage 887), any price at which a
  positive purchase is optimal is `p*`, and there the buyers' gain is zero. Market power moves
  value only from buyers who do not optimise against the price.
* `buyers_cannot_resell`: above `p*`, buyers of new units are poorer than if they had not
  bought, valuing units at the post-issue secondary price (Stage 1030's `issue_dominated`).

**Part B. Households of Stage 884, all new units sold (`λ = 1`).** Bids `b` with total
`B = γ p > 0`, so `p` is the clearing price. Household `h` holds share `s_h` and buys the
fraction `u_h = b_h / B` of the new units.

* `transfer_one_formula`: its value transfer is `T_h = γ (V₀ - p) (u_h - s_h) / (1 + γ)`.
* `fair_unique_one`: if some household buys a fraction of the new units other than its share,
  every transfer is zero exactly at `p = V₀`. So the fair price is the unique transfer-free
  price. At `p = V₀` this is Stage 884's `fair_sale_neutral`.
* `outsider_loses`, `insider_gains`: above `V₀`, an outside buyer (`s_h = 0`, `b_h > 0`) loses
  and a holder that does not buy (`s_h > 0`, `b_h = 0`) gains.
* `models_agree`: an outsider that buys all new units has the Part A buyers' gain as its
  transfer.
* `grant_no_free_price` (**NEGATIVE**): with an equal grant (`λ < 1`) and `γ > 0`, a household
  that holds nothing and bids nothing receives a positive transfer at every price. No price
  makes every transfer zero. Stage 1013's `grant_transfer` gives the size at the fair price.

Status: **PROVED** for the claims above, with the two **NEGATIVE** results as labelled.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_transfer_free_iff`: `transfer_free_iff` applied by name at `V0 = 3`, `γ = 1`,
  `lam = 1 / 2`, `p = 2 = pstar 3 1 (1 / 2)`.
* `transfer_free_iff_NEGATIVE_dropping_hlg`: same `V0 = 3`, `γ = 1`, `p = 2` with `lam = 0`,
  dropping the named hypothesis `hlg` (`0 < lam * γ`) while keeping `hγ`, `hl1`; no units are
  sold, so `buyerGain 3 1 0 2 = 0` while `p = 2 ≠ 3 / 2 = pstar 3 1 0`.

## Not claimed

An equilibrium of a game between an issuer and strategic buyers, buyers
with downward-sloping demand from heterogeneous values, and repeated issues where the issuer's
reputation matters. Here buyers are either captive or price takers.
