# B2's last step: each date's claim market as a two-date exchange

Module: `CompleteLoopClaims.lean`. Label: **PROVED** (existence, price formula, limit) with a
**NEGATIVE** naming what blocks an exact match. Author: Shehzad Ahmed.

Each date's market for existing claims is read as an instance of E1
(`OwnershipLimit.nonnegative_initial_ownership_equilibrium`, Stages 575-586): owners consume
`(1-β)W`, hold `βW` claims paying `g`, and value next-date receipts with log utility at weight
`β/(1-β)` (their continuation value) plus E1's required income floor `ι > 0`.

| Result | Content |
| --- | --- |
| `date_market_exists` | Any finite set of such owners has an E1 equilibrium of the claim market. |
| `one_owner_price` | With one owner every E1 equilibrium has price `g β W/(ι + g β W)`. |
| `price_tendsto_book_value` | As `ι → 0+` the E1 price tends to book value 1, the complete core's price. |
| `exchange_not_book_value_NEGATIVE` | At every `ι > 0` the E1 price is strictly below 1. |
| `claims_witness` | `shrinkPar` date zero, owner zero (`β = 1/4`, `W = 5000`, `ι = 1`): price `1250/1251`. |

What blocks an exact match: E1 requires positive next-date income outside the claims. The
complete core's owners have none, and there book value is set by the issuer
(`CompleteLoopJoins.b2_claim_price`), not by exchange of a fixed supply.
