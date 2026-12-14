# Stage 440: paid reinvestment (the cash side of issuance)

Status: PROVED

File: [`formal/FundedIssuance.lean`](../../formal/FundedIssuance.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 3 clean audits).

## What it adds
Households now pay for their new units, at issue price `p_j ≥ 0` per unit. The proceeds go into each enterprise's reserve. The one extra assumption is that every household can afford its allocation and still keep positive resources.

## Results
- `fissue` is a valid canonical state.
- `fissue_share`: shares follow the stage-435 law exactly. Paying for the units does not change the ownership dynamics.
- `cash_conserved`: what households pay equals what the reserves receive. Issuance moves cash into enterprise capital without creating or destroying money.
- `affordable_of_small`: affordability holds whenever every household's resources exceed the total value of the new issue.

The issue price is a price per ownership unit. No interest rate or lending benchmark is involved.
