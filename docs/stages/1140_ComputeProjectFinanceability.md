# Stage 1140: ComputeProjectFinanceability (when a compute project can be financed)

File: [`formal/ComputeProjectFinanceability.lean`](../../formal/ComputeProjectFinanceability.lean) (12 audited declarations; imports `FormationLedgerCore`, `OWRVUpkeepBridge`, `IssuanceSettlement`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Corollary bundle with subscriptions and dated cash given in the headline theorems. The settled amount is bound in the composition theorem. Subscription choice itself is not proved here.

**Results.**

* Uses Stage 222's frontier tools in `FormationLedgerCore`: subscriptions `S`, construction `K`, suppliers' outside option `R`, dated net cash `xs`.
* `financeable_iff`: the project forms and pays every dated bill exactly when `K + R + bufferNeeded xs ≤ S`.
* `nonnegative_replicate_no_buffer`: at the competitive rent the net cash each period is `q ρ B ≥ 0` (Stage 1139), no buffer is needed, and the project is financeable exactly when `K + R ≤ S`.
* `free_cash_safe`: paying out any amount up to the cash above the buffer the rest of the path needs keeps every later bill affordable. Only free cash is distributed.
* `overpay_unsafe` (NEGATIVE): paying out more than free cash makes some later bill unaffordable.
* `start_loss_needs_buffer` (NEGATIVE): a first-period loss `L`, for instance during a Stage 1138 shock, raises the subscriptions needed by exactly `L`, even when every later period earns.
* `losses_unbounded`, `no_reserve_forever` (NEGATIVE): when net cash is negative every period, the buffer over `n` periods is `n` times the loss, and every fixed reserve runs out at some horizon.
* `composition_settled_subscriptions`: with subscriptions set to Stage 1121's settled amount, financeability is exactly construction plus outside option plus buffer fitting inside that settled amount. The settled amount is also priced and positive.
* `composition_shock_buffer`: after Stage 1139's unsustainable shock, no start is sustainable, the buffer for the shocked net cash grows linearly, and no fixed reserve covers every horizon.

* `free_cash_safe_witness`: witness applying `free_cash_safe` by name at cash `b = 10`, payout `d = 3`, dated net cash `[-2, 5]` (buffer `2`); `free_cash_safe_NEGATIVE_dropping_hd` (NEGATIVE) is the same cash and dated net cash with payout `d = 9`, dropping the single named hypothesis `hd : d ≤ b - bufferNeeded xs`: the remaining cash `1` does not cover the buffer `2`, so `CashSafe` fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** `FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `safe_iff_buffer`, `formation_funding_iff`, as in Stage 222), Stage 1139 (`owners_surplus`, applied in `nonnegative_replicate_no_buffer`, and `obsolete_unsustainable`, applied in `composition_shock_buffer`), and Stage 1121 (`IssuanceSettlement.settled` and `settlement_derived`, applied in `composition_settled_subscriptions`). Stage 1138 and Stage 1125 are not applied here. The shock and the holding cost are interpretation only.


## Not claimed

That the subscriptions `S` are chosen here; subscriptions are given. Any number about a real project.

## Batch F hollow audit

PARTIAL corollary bundle. Subscriptions and dated cash are supplied in the headline theorems. Subscription choice is OPEN here. Stage 1121 settlement is bound to the financeability statement in `composition_settled_subscriptions`.
