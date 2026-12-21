# Stage 896 — CashShareBidders (bidders who differ in cash)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Bidders spend all cash below the threshold price and take price as given. No heterogeneous valuations or strategic bidding.

File: [`formal/CashShareBidders.lean`](../../formal/CashShareBidders.lean) (6 audited declarations; imports Mathlib, `CashLimitedIssue`). This note edit was not compiled and no CI verdict for it is in evidence; the witness and NEGATIVE below were already in the formal file, with qualified `#print axioms` lines, but their audit output is not in evidence here.

Stage 894 treated the bidders as one pool of cash `C`. Here bidder `j` holds cash `c j ≥ 0`, with
`C = ∑ c j > 0`. Below `p*` every bidder spends all their cash, so bidder `j` gets `c j / p` units.

* `total_bidderGain`: the bidders' gains add up to `(C / p)(v(p) - p)`.
* `total_short`: when cash is short, that total is the Stage 894 buyer gain.
* `bidder_share`: when cash is short, bidder `j` receives the fraction `c j / C` of the buyer gain.
* `bidder_gain_pos`: every bidder with cash gains strictly.

So the transfer from holders is split among bidders in proportion to cash.

## Not claimed

Bidders who differ in value estimates; strategic bidding (bidders here take the price as given).

## Batch H 600 to 899

bidder_witness_composition applies total_short, bidder_share and bidder_gain_pos for two bidders with cash 1 / 4 and 1 / 2. zero_cash_bidder_gain_NEGATIVE drops positive bidder cash in the same model.

- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps **PARTIAL**. The label is not upgraded. Audited-declaration count corrected to include the already-present witness and NEGATIVE.
