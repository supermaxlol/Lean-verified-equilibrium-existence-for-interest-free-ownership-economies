# Stage 1128: HandToMouth (when consuming the wage is optimal under no borrowing)

File: [`formal/HandToMouth.lean`](../../formal/HandToMouth.lean) (5 audited declarations; imports `WorkerSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Given wage and return paths under the stated wage growth condition. Price formation is not proved.

**Results.**

* `tele_bound`: for a log worker with wages `w_t > 0`, returns `R_t > 0`, wealth `a_0 = w_0`, `a_{t+1} = R_{t+1}(a_t - c_t) + w_{t+1}` and no borrowing `c_t ≤ a_t`, the sum `Σ_{t<n} β^t (c_t - w_t)/w_t + β^n (a_n - w_n)/w_n` is at most zero at every date, provided `β R_{t+1} w_t ≤ w_{t+1}` at every date.
* `above_wage`: under no borrowing, wealth is never below the current wage.
* `hand_to_mouth_optimal`: under the same condition, consuming the wage each date is optimal among all no-borrowing plans at every horizon. No transversality condition is needed.
* `constant_case`: with a constant wage the condition is `β R ≤ 1`, Stage 908's condition.
* `saving_beats_wage_NEGATIVE` (NEGATIVE): with every other `hand_to_mouth_optimal` hypothesis kept and the wage growth condition dropped, saving part of the first wage beats consuming the wage. The condition cannot be dropped.

**Built on.** Stage 1124 (`WorkerSaving`, the binding no-borrowing limit), Stage 908 (`β R ≤ 1`), Stage 950 (the condition can fail on a transition).


## Not claimed

That the condition holds on a particular equilibrium path. Workers' behaviour when it fails at some dates (they then save; Stage 1124 gives the unconstrained rule).
