# Stage 1116: OwnerTransition (a log owner saves the share β along any return path)

File: [`formal/OwnerTransition.lean`](../../formal/OwnerTransition.lean) (6 audited declarations; imports Mathlib, `TransitionOptimal`). Backfill edit not compiled; no CI verdict in evidence for this edit.

Status: **PROVED**. Log owner living on returns along a given positive return path. No labour income.

**Results.**

* `budget`: every plan meets `∑_{t<n} c_t / D_t + W_n / D_n = W_0`, with `D_t` the product of returns up to `t`.
* `policy_plan`, `policy_euler`: consuming `(1 - β) W_t` and owning `β W_t` is a plan, with `W_t = β^t D_t W_0`, and it meets the Euler equation `c_{t+1} = β R_{t+1} c_t` at every date.
* `gain_bound`: every other plan gains at most `β^n / (1 - β)` in discounted log utility up to date `n`. Its proof applies Stage 947's `log_diff_le` at each date.
* `policy_optimal`: so if both utilities converge, no plan beats the rule. This holds for every positive return path, with no borrowing.

* `gain_bound_witness`: non-vacuity. `gain_bound` applied by name at `β = 1 / 2`, constant returns `1`, initial wealth `1`, the policy plan and horizon `1`.
* `borrowing_gain_NEGATIVE` (NEGATIVE): without the no-borrowing clause, `gain_bound` can fail in one period.

**Built on.** Stage 947 (`TransitionOptimal.log_diff_le`, applied in the proof of `gain_bound`). Stage 947's planner `gain_bound` is not applied here. Its path is the planner's path with full depreciation. Joining that optimality statement to this owner statement is OPEN. Stage 671 is not imported or applied here. Its finite-horizon rate is context only.


## Not claimed

Labour income during the transition. Uncertain returns along the path. Other utilities.
