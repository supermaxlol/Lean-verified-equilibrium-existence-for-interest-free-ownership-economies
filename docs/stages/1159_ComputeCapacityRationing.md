# Stage 1159: ComputeCapacityRationing (Priority rationing of scarce capacity)

File: [`formal/ComputeCapacityRationing.lean`](../../formal/ComputeCapacityRationing.lean) (17 audited declarations; imports `DynamicOperatorMarketClearing`, `ComputeWorkloadScheduling`, `CostBasedComputeDispatch`, `ComputeDemandClearing`). Status: **integrated, compiled in the library**.

Stage 1155 proved someone waits when physical demand exceeds capacity, and Stage 1152 queues the excess in aggregate; neither says whose work waits. This stage allocates given capacity `C` (available capacity, Stage 1151; total operator capacity, Stage 1155) among priority classes, class 0 highest, classes indexed by `ℕ` with `n` present so cumulative demand is a range sum. The priority clause is in service form: a class receives service only if every higher class is fully served: because the dual form (a short class implies higher classes full) does not pin the allocation: it permits a lower class served in full while a higher class is short, provided capacity is exhausted. Supplied: priority order, class demands/arrivals, capacity path, dispatch behind capacity, demand reports. Derived: allocation existence/uniqueness, shortfall conservation and concentration, protection bound, dispatch consistency, dated class backlog, starvation, misreport boundary.

**Results.**

* priority_alloc_exists, priority_alloc_unique: the water-filling allocation `y i = min (d i) (max (C - cumDemand d i) 0)` exists by explicit formula and every priority allocation equals it. at_most_one_partial: at most one class is partially served.
* shortfall_conservation: under any work-conserving allocation total shortfall is `max (cumDemand d n - C) 0`: the rule distributes the shortfall, it cannot reduce it (Stage 1155 `price_cannot_create_capacity` in allocation form). Under priority, every class below a short class bears its full demand as shortfall.
* priority_protection: cumulative demand through class `i` fitting capacity implies class `i` fully served regardless of lower-class demand; cumulative shortfall through `i` is at least cumulative demand through `i` minus `C`.
* dispatch_consistency: served demand equals dispatched supply (Stage 1154 `FeasibleDispatch`), input requirements are Stage 1154's, unserved demand is the conserved shortfall, and demand above total operator capacity admits no feasible dispatch (`infeasible_above_capacity`). Rationing changes who is served, not how much is dispatched.
* dated_backlog_by_class: per-date priority allocation against work present, summed over classes, is a Stage 1152 work-conserving schedule with aggregate backlog accounting (`backlog_accounting`). Stage 1152 is the one-class aggregate.
* priority_alloc_exists_witness: `priority_alloc_exists` applied by name
  at two classes demanding `2` each against capacity `3` (served `2`, `1`).
  priority_alloc_exists_NEGATIVE_dropping_hd (NEGATIVE): class `0` demand
  `-1`, dropping only the named hypothesis `hd : ∀ i, 0 ≤ d i`;
  water-filling assigns a negative amount and is not a priority allocation.
* priority_starvation (NEGATIVE): higher-class work present alone meeting capacity every date implies a lower class served zero every date, backlog at least `B i 0 + ε * t` under an arrival floor: even when total arrivals never exceed capacity. No fairness floor; strictly stronger than Stage 1152 `persistent_overload_diverges`.
* proportional_misreport (NEGATIVE): with capacity binding and other classes demanding a positive amount, overstating demand strictly increases a class's proportional allocation. priority_residual_bound: priority service never exceeds residual capacity after higher classes, and is zero however much is reported once higher cumulative demand exhausts capacity.
* price_vs_quantity_rationing: price (Stage 1133 `short_run_full`, quantity `C` at `M / C`), queue (Stage 1152), priority (here) all serve total `C` when demand exceeds capacity; they differ in who bears the shortfall.

**Built on.** Stages 1155, 1152, 1154, 1133; capacity `C` is bottleneck available capacity (Stages 1135/1151, cited in the module doc, not imported).

Status: **PARTIAL**: allocation theory exact for the stated rule; priority order, demands and capacity supplied; incentive analysis covers reported demand only.

## Not claimed

Optimal priority assignment or welfare ranking of rules (Stage 1166), quality differentiation behind classes (Stage 1162), multi-workload production technology (Stage 1161), contract/payment consequences of shortfall (Wave 8; Stage 1142 recognition is the boundary), stochastic arrivals, fairness floors or aging rules preventing starvation. Any number about a real economy.

Backfill evidence: `priority_alloc_exists_witness` and
`priority_alloc_exists_NEGATIVE_dropping_hd` added in this round
(17 audited declarations in the formal file, up from 15); not compiled
and no CI verdict in this evidence. Label aligned to the formal header
(**PARTIAL**), no mismatch, no upgrade.
