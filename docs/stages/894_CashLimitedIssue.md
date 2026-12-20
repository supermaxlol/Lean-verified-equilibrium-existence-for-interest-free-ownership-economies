# Stage 894 — CashLimitedIssue (bidders with limited cash)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Bidders are one cash pool and bid all cash below the threshold price. No borrowing. No heterogeneous cash or valuations.

File: [`formal/CashLimitedIssue.lean`](../../formal/CashLimitedIssue.lean) (8 audited declarations; imports Mathlib, `NoArbitrageIssue`). This note edit was not compiled and no CI verdict for it is in evidence; the witness and NEGATIVE below were already in the formal file, with qualified `#print axioms` lines, but their audit output is not in evidence here.

Stage 887 assumed bidders can pay any amount. Here the bidders together hold cash `C ≥ 0`. Below
the no-arbitrage price `p*` they want unlimited units, so they bid all their cash. The price is
`p_C = min(p*, C / (λγ))`.

* `unitValue_sub_unitValue`: the post-sale unit value rises with the price,
  `v(p*) - v(p) = λγ (p* - p) / (1 + γ)`.
* `cash_enough`: if `C ≥ λγ p*`, the price is `p*` and buyers gain nothing.
* `cash_short_price`: if `C < λγ p*`, the price is `C / (λγ)`, strictly below `p*`.
* `cash_short_buyers_gain`: then buyers gain strictly,
  `λγ (v(p) - p) = λγ (V₀ - p (1 + (1 - λ) γ)) / (1 + γ) > 0`.
* `cash_short_holders_lose`: and each existing unit is worth strictly less than at `p*`.

A cash shortage moves value from existing holders to buyers. With enough cash the only transfer
is the equal grant (Stage 887).

## Not claimed

Borrowing to bid; bidders who differ in cash or in value estimates.

## Batch H 600 to 899

cash_witness_composition applies cash_short_buyers_gain, cash_short_holders_lose and cash_enough at cash 1 / 2 and cash 2. no_buyer_gain_without_sold_fraction_NEGATIVE drops positive sold fraction in the same model.

- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps **PARTIAL**. The label is not upgraded. Audited-declaration count corrected to include the already-present witness and NEGATIVE.
