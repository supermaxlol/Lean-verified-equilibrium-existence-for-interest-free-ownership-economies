# Stage 1140: ComputeProjectFinanceability (when a compute project can be financed)

File: [`formal/ComputeProjectFinanceability.lean`](../../formal/ComputeProjectFinanceability.lean) (8 audited declarations; imports `FormationLedgerCore`, `OWRVUpkeepBridge`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Corollary bundle with subscriptions and dated cash given. Stage 1121 is not imported or applied.

**Results.**

* Uses Stage 222's frontier tools in `FormationLedgerCore`: subscriptions `S`, construction `K`, suppliers' outside option `R`, dated net cash `xs`.
* `financeable_iff`: the project forms and pays every dated bill exactly when `K + R + bufferNeeded xs ≤ S`.
* `nonnegative_replicate_no_buffer`: at the competitive rent the net cash each period is `q ρ B ≥ 0` (Stage 1139), no buffer is needed, and the project is financeable exactly when `K + R ≤ S`.
* `free_cash_safe`: paying out any amount up to the cash above the buffer the rest of the path needs keeps every later bill affordable. Only free cash is distributed.
* `overpay_unsafe` (NEGATIVE): paying out more than free cash makes some later bill unaffordable.
* `start_loss_needs_buffer` (NEGATIVE): a first-period loss `L`, for instance during a Stage 1138 shock, raises the subscriptions needed by exactly `L`, even when every later period earns.
* `losses_unbounded`, `no_reserve_forever` (NEGATIVE): when net cash is negative every period, as after Stage 1139's unsustainable shock, the buffer over `n` periods is `n` times the loss, and every fixed reserve runs out at some horizon.

**Built on.** `FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `safe_iff_buffer`, `formation_funding_iff`, as in Stage 222), Stage 1139 (`owners_surplus`), Stage 1138 (the shock), Stage 1125 (holding cost), Stage 1121 (settled subscriptions).


## Not claimed

That the subscriptions `S` are chosen here; subscriptions are given. Any number about a real project.

## Batch F hollow audit

PARTIAL corollary bundle. Subscriptions and dated cash are supplied. Subscription choice and Stage 1121 settlement binding are OPEN here.
