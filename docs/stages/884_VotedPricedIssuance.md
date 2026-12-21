# Stage 884 — VotedPricedIssuance (a price inside the issuance step)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Bids follow a supplied rule. They are not chosen optimally at the price. No secondary market clearing is shown.

File: [`formal/VotedPricedIssuance.lean`](../../formal/VotedPricedIssuance.lean) (15 audited declarations; imports Mathlib, `VotedOwnership`). This backfill edit was not compiled and no CI verdict for it is in evidence.

In Stage 882 the pro-rata part of new issuance went to holders in proportion to their shares, at
no price. Here that part is sold. Each date the firm issues `γ` new units per unit outstanding.
The part `(1 - λ) γ` is granted equally. The part `λ γ` is sold for money. Household `h` bids
`b_h ≥ 0`, and total bids are positive.

**Part A. The price clears the sale.** `clearPrice = (Σ b) / (λ γ)`. `price_clears`: it is
positive and sells exactly `λ γ` units. `price_unique`: no other price does. `units_sum`: the
units bought add up to `λ γ`. `priced_simplex`: shares stay a distribution.
`proportional_bids`: when bids are proportional to shares, the priced step is the Stage 882 step.

**Part B. Who gains in value.** Let the firm be worth `V₀` before the sale and `V₁ = V₀ + Σ b`
after it, since the cash raised stays in the firm. A household's value transfer is
`T_h = s'_h V₁ - s_h V₀ - b_h`.
* `transfer_sum_zero`: transfers add up to zero. Issuance moves value, it does not create it.
* `fair_transfer`: at the fair price (price per unit equals value per unit, `Σ b = λ γ V₀`) the
  transfer is `V₀ (1 - λ) γ / (1 + γ) ((1 + λ γ) / n - (s_h + u_h))`, with `u_h` the units bought.
* `fair_sale_neutral`: with `λ = 1` and a fair price, every transfer is zero. Buying at a fair
  price makes no one richer or poorer. All redistribution comes from the equal grant.

**Part C. Patience with a price.** Suppose each household bids the part `β_h` of its dividend,
so bids are `β_h s_h` times a common amount, and all new units are sold (`λ = 1`).
`priced_impatient_vanishes`: if `β_k < β_h`, the share of `k` tends to zero. The ratio of the two
shares falls by at least the fixed factor `(M + γ β_k) / (M + γ β_h) < 1` each date, where
`M = Σ β`. This is the Stage 882 patience result with the price inside the step.

## Not claimed

Bids chosen optimally given the price (here bids are a fixed rule of patience and shares), and a price that also clears a secondary market in existing units.

## Witness and NEGATIVE

- `priced_impatient_vanishes_witness` applies `priced_impatient_vanishes` by name at two households (`Fin 2`), `γ = 1`, patience `β = fun j : Fin 2 => ((j.val : ℝ) + 1) / 4` (`β 0 = 1 / 4`, `β 1 = 1 / 2`) and equal initial shares `1 / 2`: household `0`'s share tends to zero.
- `priced_impatient_vanishes_NEGATIVE` drops the single named hypothesis `hhk` (`β k < β h`): the same model with roles reversed (`k = 1`, `h = 0`). Household `1`'s share tends to one (household `0`'s tends to zero and shares sum to one), not zero.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL (bids follow a supplied rule, not chosen optimally at the price; no secondary market clearing). The label is not upgraded.
