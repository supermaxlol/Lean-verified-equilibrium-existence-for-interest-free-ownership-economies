# Stage 1151: ComputeCapacityUtilisation (Installed, available, dispatched: capacity utilisation)

File: [`formal/ComputeCapacityUtilisation.lean`](../../formal/ComputeCapacityUtilisation.lean) (14 audited declarations; imports `ComputeAssetRegister`, `JointComputeFactorChoice`, `ComputeDemandClearing`). Status: **PARTIAL**.

Stage 1148's register records installed, serviceable and dispatched hardware per operator and date, with idle as serviceable minus dispatched. This stage adds the missing fourth quantity, available capacity: serviceable hardware the dated input stocks can actually run, `available = min serviceable (min_k (X j k t / a k))` with Stage 1136 requirements `a k > 0`. Idle then splits by cause: bottleneck idle (serviceable minus available) plus demand idle (available minus output). Supplied: the register, requirements, dated input stocks, the output path. Derived: available capacity, the idle decomposition, utilisation bounds, both regime quantities.

**Results.**

* available_bounds, feasible_iff_le_available: output within serviceable stock and feasible in Stage 1136's sense exactly when within available capacity.
* idle_decomposition, idle_decomposition_aggregate: total idle — Stage 1148's idle when output is the dispatched stock — equals bottleneck idle plus demand idle, both non-negative, per operator and in aggregate.
* utilisation_bounds: utilisation in [0, 1], one exactly at full dispatch, one minus total idle over serviceable stock; aggregate utilisation against Kreg likewise.
* demand_bound_idle: aggregate available capacity B, spending M < v B leaves demand idle B - M / v > 0 (Stage 1133 short_run_idle).
* full_spending_no_demand_idle: v B <= M leaves demand idle zero; remaining idle is bottleneck idle alone (Stage 1133 short_run_full).
* bottleneck_bound_idle: an input binding below serviceable stock caps output there however large demand is.
* hardware_addition_no_return: hardware added above the input cap raises bottleneck idle one-for-one, output ceiling not at all.
* full_utilisation_iff: utilisation one exactly when both idle components vanish.
* installed_overstates_output (NEGATIVE): feasible output falls short of installed by at least degraded units plus the bottleneck gap; demand cannot fix a bottleneck.
* idle_decomposition_witness: idle_decomposition applied by name at serviceable 10, output 6, requirement 2, input stock 12 (available 6, hQ with equality); total idle splits, both components non-negative.
* idle_decomposition_NEGATIVE_dropping_hQ (NEGATIVE): same register and stocks, output 8, dropping only the named hypothesis hQ (Q at most available); demand idle is negative.
* utilisation_path: serviceable stock maintained, a falling input cap strictly raises bottleneck idle and lowers the utilisation ceiling.

**Built on.** Stages 1148, 1136, 1133; Stage 1135 bottleneck and Stage 1125 output_eq cited as ancestors, not re-proved.

Status: **PARTIAL**.
Backfill evidence: `idle_decomposition_witness` and `idle_decomposition_NEGATIVE_dropping_hQ` added in this round; not compiled and no CI verdict in this evidence. Label aligned to the formal header (**PARTIAL**), no mismatch, no upgrade.

Output and input stocks supplied; prices only through Stage 1133's instantiation; no dispatch, scheduling or choice derived.

## Not claimed

Dispatch across operators (Stage 1154), workload scheduling (Stage 1152), rationing (Stage 1159), tied bottleneck rents (Stage 1160), operator choice of hardware or inputs. Any number about a real economy.
