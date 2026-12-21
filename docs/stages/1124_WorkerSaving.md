# Stage 1124: WorkerSaving (workers' saving along any path of wages and returns)

File: [`formal/WorkerSaving.lean`](../../formal/WorkerSaving.lean) (9 audited declarations; imports `OwnerTransition`). The witness backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Given wage and return paths. The no borrowing theorem bounds competing plans. It does not assume or prove the rule itself never carries a negative amount.

**Results.**

* `total_plan`: with financial wealth `a` (including the current wage) and the value of future wages `H`, where `R (t + 1) H t = w (t + 1) + H (t + 1)`, total wealth `a + H` moves exactly as an owner's wealth in Stage 1116. Every plan with `0 < c ≤ a + H` is a Stage 1116 plan.
* `worker_gain_bound`: no such plan beats the rule `c = (1 - β)(a + H)` by more than `β^n / (1 - β)` by date `n`, for any path of wages and returns.
* `carry_eq`, `saves_iff`: under the rule the worker carries `β a - (1 - β) H`. A worker holding only the current wage saves exactly when `β w > (1 - β) H`.
* `constant_saves_iff`: with a constant wage and a constant return `R > 1`, the value of future wages is `w / (R - 1)`. A worker holding only the wage saves exactly when `β R > 1`, consumes the wage exactly when `β R = 1`, and wants to borrow exactly when `β R < 1`.
* `no_borrowing_optimal`: if the rule never carries a negative amount, it is also optimal among plans that may not borrow.
* `borrowing_needed`: when `β w < (1 - β) H`, the rule asks a worker holding only the wage to borrow, so the no-borrowing limit binds.
* `consume_beyond_total_wealth_NEGATIVE` (NEGATIVE): with every other `worker_gain_bound` hypothesis kept, a plan that consumes beyond total wealth `a + H` beats the stated bound. The total wealth cap cannot be dropped.
* `worker_gain_bound_witness`: witness applying `worker_gain_bound` by name with returns `1`, wages and future-wage value `0`, `β = 1 / 2`, wealth `(1 / 2) ^ t` and consumption `(1 / 2) ^ (t + 1)`, so the budget law and total wealth cap hold at every date and the gain bound holds at horizon `1`. Backfill witness not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1116 (`Plan`, `polC`, `gain_bound`), Stage 885 (total wealth with grants at a constant return), Stage 908 and Stage 950 (when a worker holds capital).


## Not claimed

Wages and returns are given paths here. Feeding workers' saving back into capital, and the equilibrium path when the no-borrowing limit binds, are OPEN.

Update (Stage 1128): Stage 1128 (HandToMouth) proves that consuming the wage is optimal among no-borrowing plans whenever `β R_{t+1} w_t ≤ w_{t+1}` at every date.

Update (Stage 1129): Stage 1129 (WorkerCapital) feeds workers' saving back into capital. With full depreciation the rule consumes the wage and saves `β` of capital income, so it never borrows and is optimal among no-borrowing plans.
