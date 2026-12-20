# Stage 440: paid reinvestment (the cash side of issuance)

Status: PROVED

File: [`formal/FundedIssuance.lean`](../../formal/FundedIssuance.lean). Status: **proved** (3 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 5 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## What it adds
Households now pay for their new units, at issue price `p_j ≥ 0` per unit. The proceeds go into each enterprise's reserve. The one extra assumption is that every household can afford its allocation and still keep positive resources.

## Results
- `fissue` is a valid canonical state.
- `fissue_share`: shares follow the stage-435 law exactly. Paying for the units does not change the ownership dynamics.
- `cash_conserved`: what households pay equals what the reserves receive. Issuance moves cash into enterprise capital without creating or destroying money.
- `affordable_of_small`: affordability holds whenever every household's resources exceed the total value of the new issue.

The issue price is a price per ownership unit. No interest rate or lending benchmark is involved.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage440_witness_cash_conserved` applies `cash_conserved` to the shared model with `γ = 1`, `lam = 1/2`, issue price `2`: household payments equal the reserve receipt.
* NEGATIVE: `stage440_negative_drop_affordable` drops `ha` (`Affordable`) in the same model at price `10`: household `0`'s allocation costs `30` against resources `10`, leaving `-20` if paid.
* Hollow test: the witness conclusion is exact cash conservation across households and reserve, and the NEGATIVE is unaffordability with a computed shortfall; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose cash conservation with `fissue_share` and later-date convergence of the funded run in one statement. Label unchanged: PROVED.
