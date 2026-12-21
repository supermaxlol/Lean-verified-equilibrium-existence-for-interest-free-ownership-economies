# Stage 1138: HardwareObsolescenceShocks (hardware obsolescence, resale and reserves)

File: [`formal/HardwareObsolescenceShocks.lean`](../../formal/HardwareObsolescenceShocks.lean) (12 audited declarations; imports `ComputeInvestment`, `ComputeDemandClearing`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Corollary bundle for a defined value, one known shock and constant parameters. No scrapping decision is proved.

**Results.**

* Setting: a unit of old hardware costs `q > 0`, has running cost `u ≥ 0` per unit of compute, decays at `δh` and is held at rate `ρ`, with `δh + ρ > 0`. Running at the price `p` it earns `p - u` per period, so its value is `V(p) = (p - u)/(δh + ρ)`.
* `value_before`: at the competitive price `c = u + q(δh + ρ)` (Stage 1125) the value is exactly `q`.
* `price_after`: a new technology with unit cost `c'` moves the long-run price to `c'` (Stage 1133).
* `capital_loss`, `loss_pos`: the old unit is then worth `q - (c - c')/(δh + ρ)`, strictly less than `q` when `c' < c`. The loss is the cost gap capitalised at `δh + ρ`.
* `used_buyer_earns`: a buyer of the used unit at the price `V(c')` earns exactly `ρ` after decay. Resale moves the whole loss to the seller.
* `keep_running_iff`: old hardware keeps a nonnegative cash flow exactly when `u ≤ c'`.
* `negative_running_value_at_zero_scrap` (NEGATIVE): when `c' < u` every period of running loses money, the unit is scrapped and its whole cost `q` is lost.
* `loss_shared`, `demand_shock`: owners bear the loss, and a demand shortfall, in proportion to their shares, and nobody else does.
* `reserve_not_insurance` (NEGATIVE): Stage 1125's replacement reserve keeps the quantity at `B` while the value of the stock still falls by `B(c - c')/(δh + ρ)`. A physical reserve does not cover obsolescence.

* `capital_loss_witness`: witness applying `capital_loss` and `loss_pos` by name at `q = 10`, `u = 1`, `δh = 1`, `ρ = 1`, `c' = 11`, used value `5` below `q`; `loss_pos_NEGATIVE_dropping_hc` (NEGATIVE) is the same model at `c' = 25`, dropping the single named hypothesis `hc : c' < u + q * (δh + ρ)`: the value is `12`, not below `q`, so the loss conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1125 (`reserve_keeps`, `demand_loss_shared`, holding cost), Stage 1133 (`long_run_iff`), the ownership allocation identity of `EnergyComputeOwnership`, Stage 1073 replacement law (`CapacityReplacement.K`).


## Not claimed

Priced obsolescence risk before the new technology arrives. Changing running costs or decay rates. Any number about real hardware prices.

## Batch F hollow audit

PARTIAL corollary bundle for a defined value, one known shock and constant parameters. No scrapping or resale equilibrium choice is derived.
