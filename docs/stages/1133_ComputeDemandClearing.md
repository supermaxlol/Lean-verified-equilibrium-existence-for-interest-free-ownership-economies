# Stage 1133: ComputeDemandClearing (the price of compute set by demand)

File: [`formal/ComputeDemandClearing.lean`](../../formal/ComputeDemandClearing.lean) (6 audited declarations; imports `ComputeClaims`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Compute demand clearing restrictions remain.

**Results.**

* Setting: buyers spend `M > 0` on compute and buy `M/p` units. A unit of compute needs a unit of hardware held at Stage 1125's cost `u = q(δh + ρ)` and other inputs costing `v ≥ 0` per unit at given prices. Constant returns.
* `long_run_iff`: when operators choose hardware, `(p, Q)` clears the market with profit-maximising operators exactly when `p = u + v` and `Q = M/(u + v)`. Cost sets the price; demand sets the quantity.
* `zero_profit`, `owners_earn_patience`: at that price Stage 1125's value of holding hardware is zero up to capacity and never positive, and owners' return on hardware is exactly their patience rate `ρ` (Stage 1126's `owner_return`). No pure profit and no interest.
* `short_run_full`, `short_run_idle`: with hardware fixed at `B`, the price is `M/B` with all hardware working when `vB ≤ M`, and the price is `v` with `M/v < B` units working when `M < vB`.
* `demand_fall_loss` (NEGATIVE): with hardware fixed and spending below `(u + v)B`, hardware earns less than its holding cost, so owners' return falls below `ρ`. The loss lands on ownership claims (Stage 1126).

**Built on.** Stage 1125 (`ComputeInvestment.value`), Stage 1126 (`ComputeClaims.cashFlow`, `owner_return`, `claim_bears_demand`), Stage 205 (the compute enterprise).


## Not claimed

The prices of energy, cooling and network are still given (Stages 1134 to 1136). Any number about real compute markets.
