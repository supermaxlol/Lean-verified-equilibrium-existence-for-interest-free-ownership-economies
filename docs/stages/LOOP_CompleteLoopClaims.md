# B2's last step: each date's claim market as a two-date exchange

Module: `CompleteLoopClaims.lean`. Label: **PROVED**: existence through E1 at every positive income floor, the exact book-value price at zero outside income, and the limit joining them. **NEGATIVE**: E1 itself never gives book value. Author: Shehzad Ahmed.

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
| `owner_optimum` | With no outside income, at price `q` the log owner's optimum is `(1-β)Y` now and `βY/q` claims (Stage 258 `log_split`). |
| `book_value_exact` | The exact case: each owner holding the complete core's allocation, the date market clears at book value and at no other price; there every owner's optimum is the complete core's plan. |
| `claims_witness` | `shrinkPar` date zero, owner zero (`β = 1/4`, `W = 5000`, `ι = 1`): price `1250/1251`. |

Why the exact case is proved directly: E1 requires positive next-date income outside the claims. The
complete core's owners have none, and there book value is set by the issuer
(`CompleteLoopJoins.b2_claim_price`), not by exchange of a fixed supply.

## Assumptions

### `date_market_exists`

#### Primitives

- The value `H` is given [H].
- The index set has the stated finite or nonempty structure [[Fintype H]].
- The index set has the stated finite or nonempty structure [[Nonempty H]].
- The value `β W` is given [β W].
- The value `g ι` is given [g ι].
- The condition `for every owner, 0 < β i` holds [hβ].
- The condition `for every owner, β i < 1` holds [hβ1].
- The condition `for every owner, 0 < W i` holds [hW].
- The condition `0 < g` holds [hg].
- The condition `0 < ι` holds [hι].

### `price_tendsto_book_value`

#### Primitives

- The value `β g W` is given [β g W].
- The condition `0 < β` holds [hβ].
- The condition `0 < g` holds [hg].
- The condition `0 < W` holds [hW].

### `book_value_exact`

#### Primitives

- The value `H` is given [H].
- The index set has the stated finite or nonempty structure [[Fintype H]].
- The index set has the stated finite or nonempty structure [[Nonempty H]].
- The value `β W` is given [β W].
- The value `g` is given [g].
- The condition `for every owner, 0 < β i` holds [hβ].
- The condition `for every owner, β i < 1` holds [hβ1].
- The condition `for every owner, 0 < W i` holds [hW].
- The condition `0 < g` holds [hg].
