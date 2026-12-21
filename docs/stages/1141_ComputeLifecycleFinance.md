# Stage 1141: ComputeLifecycleFinance (reserves over the whole life of a compute project)

File: [`formal/ComputeLifecycleFinance.lean`](../../formal/ComputeLifecycleFinance.lean) (10 audited declarations; imports `ComputeProjectFinanceability`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PROVED**. Identical cycles with constant rent and replacement cost.

**Results.**

* Setting: hardware is replaced in lumps. Each cycle has `k + 1` periods, earns net rent `r ≥ 0` in each and pays a replacement `Q` in its last period. The project lives `n` cycles (`cycle`, `life`).
* `cycle_buffer`, `life_buffer`: one cycle in front of a tail that needs buffer `b` needs `max 0 (b + Q - (k+1) r)`, and the whole life needs `n · max 0 (Q - (k+1) r)`.
* `sinking_fund`: when one cycle's rent covers its replacement, `Q ≤ (k+1) r`, the whole life needs no buffer, and the project is financeable exactly when `K + R ≤ S` (Stage 1140). The rent kept inside the cycle is the sinking fund.
* `competitive_cycle`: at the competitive rent `q(δh + ρ)B` with full replacement `Q = qB` every `1/δh` periods, a cycle's rent covers the replacement with `q ρ B (k+1)` to spare.
* `underfunded_cycle` (NEGATIVE): when `Q > (k+1) r` the buffer grows by `Q - (k+1) r` each cycle, so every fixed reserve runs out before the end of a long enough life.
* `payout_unfunds` (NEGATIVE): if owners take all the rent each period, the buffer over `n` cycles is `nQ`. Paying the sinking fund out as dividends leaves replacement unfunded.

* `sinking_fund_witness`: witness applying `sinking_fund` by name at rent `r = 2`, replacement `Q = 5`, cycle length `k + 1 = 3`, life `n = 3` cycles, `S = 10`, `K = 3`, `R = 2`; `sinking_fund_NEGATIVE_dropping_hQ` (NEGATIVE) is the same model with replacement `Q = 7`, dropping the single named hypothesis `hQ : Q ≤ (k + 1) * r`: the life then needs buffer `3`, so the no-buffer conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1140 (`financeable_iff`, the free-cash rule), `FormationLedgerCore` (`bufferNeeded`, `safe_iff_buffer`), Stage 1125 (holding cost), Stage 1139 (`owners_surplus`).


## Not claimed

Changing hardware prices across cycles (Stage 1138 treats one shock). Any number about a real project.
