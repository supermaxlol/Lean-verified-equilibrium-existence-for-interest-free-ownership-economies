# Stage 1126: ComputeClaims (compute cash flow, ownership claims and the settlement unit)

File: [`formal/ComputeClaims.lean`](../../formal/ComputeClaims.lean) (7 audited declarations; imports `ComputeInvestment`, `OLGMoney`). The witness backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Compute claims restrictions remain.

**Results.**

* `cash_flow`: with hardware at the binding capacity `B`, cash flow after the replacement reserve is `(p - q δh) B - c`.
* `owner_return`: with no operating cost, the owners' return on the hardware they fund is `p / q - δh`, and it exceeds their patience rate `ρ` exactly when investment pays (Stage 1125's threshold). The return is a share of cash flow, not interest.
* `claims_conserve`: ownership shares of the cash flow add up to the cash flow.
* `claim_bears_demand`, `credit_fixed_by_definition`: when demand falls below capacity, an ownership claim's payout falls by its share of `p (B - D')`, while an energy credit, a claim to a fixed quantity of energy, pays the same. The two are different objects.
* `capped_unit_drifts` (NEGATIVE): a settlement unit with fixed supply used for real balances that grow at rate `G` has a price level that falls by the factor `G` each period. Its purchasing power is constant exactly when `G = 1`. A capped supply does not by itself give a stable unit.
* `owner_return_witness`: witness applying `owner_return` by name at price `p = 3`, hardware price `q = 2`, wear `δh = 1 / 4`, patience rate `ρ = 1 / 2` and capacity `B = 4`, so the owners' return is `5 / 4` and exceeds `ρ` exactly when investment pays. Backfill witness not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1125 (`threshold_iff`), Stage 205 (`ownership_allocation_conservation`), Stage 369 (`OLGMoney.price`, `price_return`).


## Not claimed

One enterprise with given prices. The energy credit is only a fixed quantity claim. No market for the settlement unit is derived. That any currency, token or energy unit is or should be money. Any number about real markets.

## Batch F hollow audit

PARTIAL corollary bundle. Cash flow and fixed credit are definitions unfolded. Owner return and claim conservation use supplied prices, capacity and shares. No claim market or settlement-unit equilibrium is derived. Credit fixed is rfl by definition. Cash flow is definition unfolding.
