# Stage 1118: StochasticOptimal (saving `α β` under shocks is optimal against transversality plans)

File: [`formal/StochasticOptimal.lean`](../../formal/StochasticOptimal.lean) (8 audited declarations; imports `StochasticProduction`, `SaverOptimalityAll`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Log utility, full depreciation, finite Markov states and transversality plans only. Partial depreciation and non log CRRA are not claimed.

**Results.**

* `log_step`: `log (Y - x) + c log x ≤ (1 + c) log Y - log (1 + c) + c log (c / (1 + c))`, with equality at `x = c Y / (1 + c)`.
* `B_exists`: the state part `B` of the value solves `B s = g s + β E[B](s)` and is unique.
* `bellman_le`, `bellman_eq`: with `V s k = α / (1 - α β) · log k + B s`, no saving choice beats `V` in the Bellman equation, and saving `α β` of output attains it.
* `val_le`: for every history-dependent saving plan, every horizon and every state, expected utility plus the discounted terminal `V` is at most `V`.
* `limit_le`: a plan that meets transversality has limiting expected utility at most `V`.
* `policy_attains`: the `α β` rule meets transversality from every state and every `k_0 > 0` (its terminal part is at most `β^n M`), and its expected utility converges to `V`.
* `undiscounted_no_state_part_NEGATIVE` (NEGATIVE): with `β = 1` and every other `B_exists` hypothesis kept, no state part `B` solves `TB P Z α β B = B`. The discount bound `β < 1` cannot be dropped.

**Built on.** Stage 1108 (the setting), Stage 1040 (`Stochastic`, `expect`), Stage 258 (`blackwell_fixed_point`, through Stage 277's copy), Stage 1114 (the `val`, `tail`, `split` argument, here with production).


## Not claimed

Plans that violate transversality. Partial depreciation `δ < 1`, which has no closed form. CRRA levels other than log.
