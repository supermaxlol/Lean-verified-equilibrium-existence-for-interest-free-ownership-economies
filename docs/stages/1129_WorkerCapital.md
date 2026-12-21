# Stage 1129: WorkerCapital (workers' saving becomes capital)

File: [`formal/WorkerCapital.lean`](../../formal/WorkerCapital.lean) (12 audited declarations; imports `HandToMouth`). The witness backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Log utility, common patience and full depreciation. Output path is given. Capital law is assumed, not derived. Optimality is a gain bound.

**Results.**

* `value_of_wages`: with full depreciation, returns `R_t = α Y_t / K_t`, wages `(1 - α) Y_t` per unit of labour and capital `K_{t+1} = α β Y_t`, the value of future wages is `β/(1 - β) (1 - α) Y_t` and meets Stage 1124's recursion.
* A household holds capital `k_t` and `ℓ ≥ 0` units of labour; owners have `ℓ = 0`. `rule_eq`, `carry`: Stage 1124's rule `(1 - β)(a + H)` consumes the whole wage and `1 - β` of capital income, and carries `β R_t k_t`, never a negative amount.
* `worker_optimal`: the rule is optimal among all no-borrowing plans, within Stage 1116's bound `β^n/(1 - β)`.
* `holding_eq`, `market_clears`: every holding is `k_0/K_0 · K_t`, so holdings that add up to `K_0` add up to `K_t` at every date. The capital law is assumed. Holdings are consistent with the rule under that law.
* `boundary`, `zero_capital_optimal`: the path meets Stage 1128's condition with equality, so a worker with no capital is optimally hand-to-mouth, with no transversality condition.
* `share_frozen`, `no_capital_stays` (NEGATIVE): each household's share of capital never moves. A worker with no capital never gets any. Saving alone does not spread ownership.
* `worker_optimal_witness`: witness applying `worker_optimal` by name at capital share `α = 1 / 2`, discounting `β = 1 / 2`, output constantly `4`, capital constantly `1`, one unit of labour and initial capital `1`, against wealth constantly `4` and consumption constantly `3`, so the capital law and every plan hypothesis hold and the gain bound holds at horizon `1`. Backfill witness not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1124 (`WorkerSaving.no_borrowing_optimal`), Stage 1128 (`HandToMouth.hand_to_mouth_optimal`), Stage 1116 (`OwnerTransition.polW`, `polC`, `D`), Stages 1108 and 1118 (`K_{t+1} = α β Y_t`).


## Not claimed

Partial depreciation. Different discount factors across households. The production function is used only through the prices.
