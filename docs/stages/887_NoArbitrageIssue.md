# Stage 887 — NoArbitrageIssue (the no-arbitrage issue price)

Status: PROVED

File: [`formal/NoArbitrageIssue.lean`](../../formal/NoArbitrageIssue.lean) (13 audited declarations; imports Mathlib). This backfill edit was not compiled and no CI verdict for it is in evidence.

Stage 884 sold the pro-rata part of issuance at a price. The bids were a fixed rule. Here bidders
choose how much to buy, taking the price as given.

A firm worth `V₀ > 0` has one unit outstanding. It issues `γ ≥ 0` new units. It sells `λ γ` of
them at price `p` and grants `(1 - λ) γ` equally. The cash raised stays in the firm. After the
sale each unit is worth `v(p) = (V₀ + p λ γ) / (1 + γ)`. Buying `u` units gains `u (v(p) - p)`.

* `unitValue_sub`: `v(p) - p = (V₀ - p (1 + (1 - λ) γ)) / (1 + γ)`.
* `noArb_iff`: `v(p) = p` exactly at `p* = V₀ / (1 + (1 - λ) γ)`.
* `below_profitable`, `above_unprofitable`: below `p*` buying gains, above it buying loses.
* `optimal_interior_price`: if some positive purchase is a best choice among all non-negative
  purchases, the price is `p*`. So `p*` is the only price at which price-taking bidders buy a
  positive, finite amount.
* `pstar_le`, `pstar_lt`: `p* ≤ V₀`, with equality only when `λ = 1` (or `γ = 0`). With an equal
  grant, new units sell at a discount.
* `dilution_equals_grant`: at `p*`, what existing holders lose in value, `V₀ - p*`, equals the
  value of the grant, `(1 - λ) γ p*`. Buyers neither gain nor lose. The grant is the whole
  transfer.

Stage 884's "fair price" `Σ b = λ γ V₀` is `p* = V₀` only when `λ = 1`. For `λ < 1` the
no-arbitrage price is lower.

## Not claimed

Bidders with market power, borrowing limits on bidders, and uncertainty about the firm's value.

## Batch H 600 to 899

no_arbitrage_witness_composition applies noArb_iff, below_profitable, above_unprofitable and dilution_equals_grant at value 3, issue size 1 and sold fraction 1 / 2. below_price_not_profitable_without_lam_bound_NEGATIVE drops lam <= 1 in the same model.

- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED. The label is not upgraded. The witness and NEGATIVE above were already in-file; this backfill edit only corrected the audited-declaration count and this note.
