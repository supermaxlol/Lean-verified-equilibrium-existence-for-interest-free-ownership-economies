# Stage 1147: ComputeCapitalTransition (Compute capital transition)

File: [`formal/ComputeCapitalTransition.lean`](../../formal/ComputeCapitalTransition.lean) (14 audited declarations; imports `ComputationalOwnershipEquilibrium`, `ComputeInvestment`, `CapacityReplacement`, `HardwareObsolescenceShocks`, `EndogenousStationaryGE`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Dates are now linked by a compute capital stock. A share lambda of derived compute spending M_t = theta (1 - alpha beta) Y_t (Stage 1146) buys hardware at unit price q, so investment I_t = lambda M_t / q is endogenous; the rest, (1 - lambda) M_t, is carried explicitly as resource cost. Capital leaves through three distinct channels — physical depreciation (wear), retirement and technological obsolescence — at time-varying rates summing to delta_c t: Kc (t+1) = (1 - delta_c t) Kc t + I_t. Supplied: lambda, q, the three outflow-rate paths, Kc0, theta. Derived: M_t, I_t, resource cost, the whole path.

**Results.**

* investment_derived, investment_pos: I_t = lambda theta (1 - alpha beta) Y_t / q, positive when lambda, theta > 0.
* spending_split: q I_t + (1 - lambda) M_t = M_t; spending is exactly hardware plus resource cost.
* outflow_decomposition, stock_flow: delta_c t Kc t = worn + retired + obsoleted units, and Kc (t+1) = Kc t - (worn + retired + obsoleted) + I_t; the identity Stage 1148 reconciles against.
* kc_nonneg: the stock never goes negative when the total outflow rate is at most one.
* kc_explicit: Kc t = (product over s < t of (1 - delta_c s)) Kc0 + sum over s < t of (product over u in (s, t) of (1 - delta_c u)) I_s.
* capital_accounting: closing stock plus total outflow equals opening stock plus total investment, over any horizon.
* replacement_iff: the stock is unchanged exactly when I_t = delta_c t Kc t (compare Stages 1073, 1125, where investment was given).
* kc_converges: if delta_c t settles to delta* in (0, 1], Kc converges to lambda theta (1 - alpha beta) A Ks^alpha / (q delta*), Ks Stage 1131's stationary goods capital; goods output settles, derived investment settles, compute capital settles at investment over outflow.
* tendsto_zero_of_recursion: a contracting linear recursion with vanishing input vanishes.
* no_demand_decays (NEGATIVE): theta = 0 gives no investment at any date, Kc t = (product over s < t of (1 - delta_c s)) Kc0, decaying geometrically to zero when the outflow rate stays above a positive floor.

* `kc_nonneg_witness`: witness applying `kc_nonneg` by name at `A = 2`, `alpha = beta = 1 / 2`, `K0 = 1`, `theta = lambda = 1 / 2`, `q = 1`, `Kc0 = 4`, outflow rates `delta_w = delta_r = 1 / 4`, `delta_o = 0`, one household; `kc_nonneg_NEGATIVE_dropping_hKc0` (NEGATIVE) is the same model with `Kc0 = -4`, dropping the single named hypothesis `hKc0 : 0 <= Kc0`: every other hypothesis holds, yet the stock is negative at date `0`. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stages 1146, 1131, 1130, 1073, 1125, 1138.

Status: **PARTIAL**.

## Not claimed

Lambda, q and the outflow-rate paths chosen or priced inside the economy. Partial depreciation or CRRA for goods capital (still full depreciation, log utility). Compute as an input to goods, and the resource cost (1 - lambda) M_t taken out of goods output (carried explicitly for that stage). Who owns Kc, and the operator register behind the aggregate outflows (Stage 1148). Any number about a real economy.
