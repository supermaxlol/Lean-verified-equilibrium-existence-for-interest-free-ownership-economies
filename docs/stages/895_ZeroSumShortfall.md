# Stage 895 — ZeroSumShortfall (a cash shortfall is a pure transfer)

Status: PROVED

File: [`formal/ZeroSumShortfall.lean`](../../formal/ZeroSumShortfall.lean) (6 audited declarations; imports Mathlib, `CashLimitedIssue`). This note edit was not compiled and no CI verdict for it is in evidence; the witness and NEGATIVE below were already in the formal file, with qualified `#print axioms` lines, but their audit output is not in evidence here.

Stage 894 showed that when bidders are short of cash, buyers gain and existing units lose value.
Here we show the two amounts are exactly equal. Nothing is created or destroyed. Value only moves.

Before the sale there are `1 + (1 - λ)γ` units in holders' hands: the old units plus the equal
grant. At any price `p`:

* `holders_loss_eq_buyer_gain`: `(1 + (1 - λ)γ) (p* - v(p)) = λγ (v(p) - p)`.
  The holders' total loss against the no-arbitrage value equals the buyers' total gain.
* `buyerGain_closed`: `buyerGain(p) = (1 + (1 - λ)γ) λγ (p* - p) / (1 + γ)`.
* `buyerGain_zero_iff`: when `λγ > 0`, the transfer is zero exactly at `p = p*`.
* `overpay_loss`: above `p*` the sign flips and buyers pay holders.

## Not claimed

Any welfare ranking of transfers. The model has no output, so a transfer is all a price can do here.

## Batch H 600 to 899

transfer_witness_composition applies holders_loss_eq_buyer_gain, buyerGain_zero_iff and overpay_loss. gain_nonzero_off_no_arbitrage_price_NEGATIVE drops the price equality in the same model.

- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED. The label is not upgraded. Audited-declaration count corrected to include the already-present witness and NEGATIVE.
