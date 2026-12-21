# Stage 1152: ComputeWorkloadScheduling (Workload scheduling, backlog and delay)

File: [`formal/ComputeWorkloadScheduling.lean`](../../formal/ComputeWorkloadScheduling.lean) (16 audited declarations; imports `ComputeEventStateContracts`, `ComputeAssetRegister`, `ComputeCapacityUtilisation`, `ComputeDemandClearing`). Status: **PARTIAL** (aligned to the formal header).

No earlier compute stage has a queue: Stage 1133 clears one date, Stage 1142 counts recognised finished jobs, Stage 1148 records dispatched hardware, Stage 1151 bounds output by available capacity per date. Work that arrives, is not served because capacity binds, and is still owed at the next date had no state variable, so a shortfall vanished and delay could not be stated. This stage adds arrivals W t, capacity C t, served S t and backlog B t with B (t+1) = B t + W t - S t, S t at most capacity and at most work present. Supplied: arrival and capacity paths, initial backlog, served path for non-greedy schedules. Derived: backlog path, feasibility characterisation, greedy optimality, clearing and delay bounds, overload divergence, the Stage 1133 and Stage 1142 bridges, aggregate schedule from register capacity.

**Results.**

* backlog_accounting, served_le_arrived: conservation of work: B t + sum of served = B 0 + sum of arrivals over any horizon; cumulative service never exceeds cumulative arrivals plus initial backlog.
* capacity_bound: backlog is at least cumulative arrivals minus cumulative capacity, under every schedule.
* schedule_exists_iff: a prescribed served path is feasible exactly when it never exceeds dated capacity and cumulative service is never ahead of cumulative arrivals; the backlog is then forced.
* exists_work_conserving, work_conserving_maximal: the greedy schedule (serve min of work present and capacity) exists and its backlog is pointwise minimal among all schedules with the same arrivals and capacity.
* backlog_clears_of_capacity_dominates, drain_bound: capacity dominating arrivals at every date means no delay ever; once arrivals stop, backlog drains at least at the capacity floor per date until it clears.
* delay_lower_bound: backlog present at date t cannot drain faster than maximal capacity, so at least B t - n * Cmax remains n dates later.
* persistent_overload_diverges (NEGATIVE): arrivals exceeding capacity by a persistent margin epsilon > 0 make B t at least B 0 + epsilon * t under every schedule. No reordering fixes a physical capacity shortfall; this is the physical premise behind rationing (Stage 1159).
* idle_capacity_cannot_be_banked (NEGATIVE): capacity idled at one date is lost; cumulative service falls short of cumulative capacity by at least the idled amount.
* demand_shortfall_enters_backlog: Stage 1133 bridge: in the idle regime demand M / v fits capacity; in the full regime arrivals at any price below the clearing price M / C t exceed capacity and the excess enters the backlog. At the Stage 1133 price the queue is priced away, below it the queue is physical.
* served_bounds_recognised: Stage 1142 bridge: under the unit-job counting hypothesis, what the buyer owes is at most price times cumulative service (buyer_owes). A backlog is work that cannot be owed at that date for.
* backlog_accounting_witness: backlog_accounting applied by name at arrivals 3, capacity/service 2, backlog B t = t, horizon 4 (4 + 8 = 0 + 12).
* backlog_accounting_NEGATIVE_dropping_carry_forward (NEGATIVE): same arrivals and service, backlog identically 0, dropping only the carry-forward component of the named hypothesis h : Schedule W C S B; conservation fails.
* capacity_from_register: per-operator served quantities within Stage 1151 available capacity aggregate to a schedule against aggregate available capacity over the Stage 1148 register, with the backlog bound against register capacity.

**Built on.** Stages 1142, 1148, 1151, 1133. Core queue theorems are abstract in W C S B.

Status: **PARTIAL**.

Backfill evidence: `backlog_accounting_witness` and `backlog_accounting_NEGATIVE_dropping_carry_forward` added in this round; not compiled and no CI verdict in this evidence. Label aligned to the formal header (**PARTIAL**); the note header previously said "integrated, compiled in the library" while the status line already said PARTIAL — mismatch flagged, no upgrade.

## Not claimed

Dispatch across operators (Stage 1154), dated market clearing (Stage 1155), rationing among buyers under overload (Stage 1159), multi-class workloads and priorities (Stage 1161), stochastic arrivals (Stage 1187), recognition or payment rules (Stage 1142, Wave 8), per-job waiting-time distributions. Arrivals and capacity derived inside the economy. Any number about a real economy.
