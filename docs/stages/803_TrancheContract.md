# Stage 803 — TrancheContract (the production tranche bought by contract)

Status: PROVED

File: [`formal/TrancheContract.lean`](../../formal/TrancheContract.lean) (6; imports `FairShares`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

In 788 the fund receives a tranche `g` of each issue by rule. Here the fund buys it for a one-time price `P` paid from its
balance, and its inflow rises by the dividend `d` per date. The seller accepts any `P ≥ v_s`.

## Proved

- **(i) `path_between`.** A fund path always lies between its starting value and its steady fund.
- **(ii) `reserve_safe`.** Suppose `P ≤ B₀ − T` and the new steady fund `(I + d)/q` is at least `T`. Then the fund never
  falls below `T`, at any date.
- **(iii) `reserve_sharp`.** Both conditions are needed. If `P > B₀ − T`, the target is breached at once. If the new steady
  fund is below `T`, the target is breached at some date.
- **(iv) `receipts_gain`.** In the steady state the members together receive `d` more per date.
- **(v) `payback`.** There is no interest, so the cumulative gain `N d` covers the price exactly when `N ≥ P/d`.
- **(vi) `trade_exists`.** Given the new steady fund meets `T`, a price exists that the seller accepts and that keeps the
  fund above the reserve exactly when `v_s ≤ B₀ − T`. The acceptable prices are `[v_s, B₀ − T]`.

## Not claimed / still OPEN

- `d` and `v_s` are primitives. 804 relates `d` to production risk.
- There is no claim that the trade is efficient beyond the stated criterion.
