# Stage 1162: ComputeCapacityCycles (Capacity cobwebs under lagged investment response)

File: [`formal/ComputeCapacityCycles.lean`](../../formal/ComputeCapacityCycles.lean) (11 audited declarations; imports `ComputeReplacementPolicy`). Status: **PARTIAL** (aligned to the formal header; no upgrade). Backfill witness/NEGATIVE below are not compiled and no CI verdict is in evidence for them.

Stage 1161 characterises equilibrium investment at a date and Stage 1155 clears each date given capacity; neither says capacity converges when investment responds myopically to current scarcity and arrives next date (Stage 1155 `price_cannot_create_capacity` in intertemporal form). This stage studies the linear response around a rest point `Kstar` (Stage 1161's symmetric Nash or competitive capacity are candidates; not decided here): additions `I t = δ * Kstar + γ * (Kstar - K t)`, `K (t + 1) = (1 - δ) * K t + I t`, constant outflow rate `δ` (constant-`δc` specialisation of Stage 1147), full-regime price `M / K t` (Stage 1155). Supplied: rest point, gain `γ`, constant `δ, M`, initial capacity, validity region (floors are a theorem, not built into the recursion). Derived: exact gap dynamics, stability boundary both ways, monotone/oscillatory regimes, boundary two-cycle, explosive alternation, concrete floored cycle, stabilising damped rules, cycle price accounts.

**Results.**

* gap_multiplier: `K t - Kstar = (1 - δ - γ)^t * (K0 - Kstar)` exactly. Same proof shape as Stage 1073 `gap_closed`; the multiplier contains behaviour `γ` and can exceed one in modulus, which fixed investment cannot.
* converges_of_abs_lt_one, stability_boundary: capacity, full-regime price and additions converge (additions to replacement-exact `δ * Kstar`, Stage 1150) iff `|1 - δ - γ| < 1`, i.e. `0 < δ + γ < 2`, for `K0 ≠ Kstar`.
* regime_signs: non-negative multiplier below one gives monotone approach from above without crossing; negative multiplier flips the gap sign every date (damped oscillation).
* persistent_cycle (NEGATIVE): at `γ = 2 - δ`, exact two-cycle `K t = Kstar + (-1)^t * (K0 - Kstar)`, price period two, Stage 1150 replacement shortfall `2 * (-1)^t * (K0 - Kstar)`, alternating and never vanishing. Equilibrium investment does not imply convergent dynamics under myopic response.
* explosive_alternation (NEGATIVE): `γ > 2 - δ` makes the gap magnitude unbounded; the linear rule exits its validity region in finite time.
* floor_truncates_cycle: concrete floored instance (`δ = 1/2`, `γ = 3`, `Kstar = 10`, beyond the boundary `3/2`) with exact two-cycle `140 / 9 ↔ 70 / 9`, non-negativity floor binding at the glut date. Bounded and periodic, not convergent; no general floored classification.
* damped_rule_stabilises: replacement-exact additions (`γ = 0`) converge for `0 < δ < 2`; state-contingent partial adjustment `I t = δ * K t + θ * (Kstar - K t)` has multiplier `1 - θ` (depreciation cancels), converges exactly for `0 < θ < 2`, and is constant at `θ = 0` (Stage 1147 `replacement_iff` case).
* cycle_welfare_accounts: two-cycle average capacity is `Kstar` but average price strictly exceeds `M / Kstar`; cumulative shortfall over the cycle is zero while per-date shortfall is not.

* witness1162_stability_boundary: concrete witness (`δ = γ = 1/2`, `Kstar = 10`, `K0 = 12`, `M = 20`) applying `stability_boundary` by name.
* negative1162_dropping_hd (NEGATIVE): dropping named hypothesis `hd` (`K0 ≠ Kstar`): starting at the rest point with `γ = 3`, outside the boundary, capacity/price/additions are constant hence convergent.

**Built on.** Stage 1150 (`shortfall`; its persistent one-signed shortfall is the disjoint regime: here shortfall alternates sign), Stage 1147 (stock-flow at constant outflow, `replacement_iff`), Stage 1073 (`gap_closed`, `converges`, cited as pattern), Stage 1155 (`price_regimes`, `price_cannot_create_capacity`), Stage 1161 (candidate rest points).

Status: **PARTIAL**: linear rule exact with two-sided stability boundary, but rest point and gain supplied, outflow rate constant, floored dynamics a concrete instance rather than a classification.

## Not claimed

Endogenous gain derived from operator primitives (Stage 1161 best responses linearised), dated `δc t` cycles, stochastic cycles (Wave 5), asymmetric multi-operator dynamics, reserve dynamics as gain-smoothing (Stages 1149/1150 cited; Stage 1199), household transition stability (Stage 1185), welfare ranking of cycles (Stage 1166). Any number about a real economy.
