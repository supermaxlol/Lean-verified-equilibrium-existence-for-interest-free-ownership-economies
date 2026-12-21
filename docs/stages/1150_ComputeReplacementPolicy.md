# Stage 1150: ComputeReplacementPolicy (Compute replacement policy)

File: [`formal/ComputeReplacementPolicy.lean`](../../formal/ComputeReplacementPolicy.lean) (17 audited declarations; imports `ComputeCapitalTransition`, `CapacityReplacement`). Status: **PARTIAL** (aligned to the formal header).

Stage 1147 derived investment I_t = lambda M_t / q and proved the stock is maintained exactly when investment replaces total outflow. This stage turns that into a dated policy under partial, time-varying depreciation. Required replacement at date t is total outflow, (delta_w t + delta_r t + delta_o t) Kc t, split by cause; the shortfall is required less bought, and the stock moves by exactly minus the shortfall. Supplied: outflow-rate paths, initial stock and target, hardware price, net cash inflow path and initial reserve (Stage 1149 owns receipts), lambda and theta at instantiation. Derived: required replacement path, trichotomy, cumulative accounting, target condition, both exhaustion results, reserve identity.

**Results.**

* required_decomposition: required replacement = worn + retired + obsoleted units; under Stage 1148's register decomposition, aggregate wear + retirement + resale.
* step_eq_neg_shortfall, trichotomy: Kc (t+1) - Kc t = -shortfall t; preserved / shrinking / growing exactly as investment meets / misses / exceeds the requirement.
* shortfall_accounting: Kc T = Kc 0 - sum of shortfalls before T.
* target_preserved_iff: target B held every date iff investment meets (delta_w t + delta_r t + delta_o t) B every date. constant_rate_target: the constant case is Stage 1073 replacement_holds.
* wear_only_reserve_shortfall: funding wear alone leaves (delta_r t + delta_o t) Kc t unfunded and the stock shrinks; quantity-side companion to Stage 1138 reserve_not_insurance (value). obsolescence_raises_required: a step-up Delta in delta_o raises required replacement by Delta Kc t that date.
* persistent_shortfall_exhausts_capacity (NEGATIVE): shortfall floored at s > 0 drives capacity below any floor in finite time, investment positive throughout; distinct from Stage 1147 zero-demand geometric decay.
* reserve_identity, reserve_identity_preserving: dated reserve accounting under the Stage 1149 budget interface.
* reserve_cannot_fund_persistent_shortfall (NEGATIVE): required spend persistently above net inflow exhausts every finite reserve; a reserve delays the date, it does not change the sign. Stage 1141 is the fixed-cycle case, Stage 1139 the constant-upkeep case.
* funded_preservation_inequality: funded preservation bounds cumulative required spend by initial reserve plus cumulative inflow.
* partial_depreciation_requirement: required replacement is the outflow fraction of the stock, the whole stock only at full depreciation or zero stock.
* target_preserved_witness: target_preserved_iff applied by name at target 10, rates 1/20, 1/20, 0, stock 10, investment 1; target held every date.
* target_preserved_NEGATIVE_dropping_hKc (NEGATIVE): same rates, investment and target, stock path 10 + t, dropping only the named hypothesis hKc (the stock law); the equivalence fails.
* policy_1147: derived investment lambda theta (1 - alpha beta) Y_t / q preserves the stock exactly when it meets the requirement; preservation is a restriction on lambda, theta, not a choice.

**Built on.** Stages 1147, 1148 (register interface), 1149 (budget interface), 1073, 1138, 1139, 1141.

Status: **PARTIAL**.

Backfill evidence: `target_preserved_witness` and `target_preserved_NEGATIVE_dropping_hKc` added in this round; not compiled and no CI verdict in this evidence. Label aligned to the formal header (**PARTIAL**); the note header previously said "integrated, compiled in the library" while the status line already said PARTIAL — mismatch flagged, no upgrade.

## Not claimed

Operator investment choice (Stage 1163), optimal replacement timing or vintage choice, stochastic rates, price formation, a dated viability kernel (Stages 1156, 1204), any number about a real economy.
