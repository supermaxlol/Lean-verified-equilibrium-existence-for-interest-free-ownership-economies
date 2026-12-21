# Stage 1133: ComputeDemandClearing (the price of compute set by demand)

File: [`formal/ComputeDemandClearing.lean`](../../formal/ComputeDemandClearing.lean) (8 audited declarations; imports `ComputeClaims`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. The price of compute and its quantity are derived. The prices of energy, cooling and network are still given (Stages 1134 to 1136).

**Results.**

* Setting: buyers spend `M > 0` on compute and buy `M/p` units. A unit of compute needs a unit of hardware held at Stage 1125's cost `u = q(δh + ρ)` and other inputs costing `v ≥ 0` per unit at given prices. Constant returns.
* `long_run_iff`: when operators choose hardware, `(p, Q)` clears the market with profit-maximising operators exactly when `p = u + v` and `Q = M/(u + v)`. Cost sets the price; demand sets the quantity.
* `zero_profit`, `owners_earn_patience`: at that price Stage 1125's value of holding hardware is zero up to capacity and never positive, and owners' return on hardware is exactly their patience rate `ρ` (Stage 1126's `owner_return`). No pure profit and no interest.
* `short_run_full`, `short_run_idle`: with hardware fixed at `B`, the price is `M/B` with all hardware working when `vB ≤ M`, and the price is `v` with `M/v < B` units working when `M < vB`.
* `demand_fall_loss` (NEGATIVE): with hardware fixed and spending below `(u + v)B`, hardware earns less than its holding cost, so owners' return falls below `ρ`. The loss lands on ownership claims (Stage 1126).
* `long_run_iff_witness`: witness applying `long_run_iff` by name at unit cost `c = 2` (hardware holding cost `u = 1` plus other inputs `v = 1`), spending `M = 6`, price `p = 2`, quantity `Q = 3`; `long_run_iff_NEGATIVE_dropping_hc` (NEGATIVE) is the same spending with unit cost, price and quantity negated, dropping the single named hypothesis `hc : 0 < c`: the equations `p = c` and `Q = M / c` still hold, yet `(p, Q)` is not a long-run equilibrium, so the equivalence fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1125 (`ComputeInvestment.value`), Stage 1126 (`ComputeClaims.cashFlow`, `owner_return`, `claim_bears_demand`), Stage 205 (the compute enterprise).


## Not claimed

The prices of energy, cooling and network are still given (Stages 1134 to 1136). Any number about real compute markets.
