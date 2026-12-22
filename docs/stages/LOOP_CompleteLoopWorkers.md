# Workers may own claims (reversal 5, first part)

Module: `CompleteLoopWorkers.lean`. Author: Shehzad Ahmed.

Reversed choice: workers hold no claims. A worker may buy claims out of net income and sell them
later, with no borrowing.

| Result | Label | Content |
| --- | --- | --- |
| `hand_to_mouth_optimal` | PROVED | With `β R_{t+1} y_t ≤ y_{t+1}` every date, consuming income is at least as good as every no-borrowing plan at every finite horizon. |
| `saving_strictly_better_NEGATIVE` | NEGATIVE | If `β R_1 y_0 > y_1`, saving at date 0 is strictly better at horizon two. |
| `workers_choose_no_claims` | PROVED | On `CompleteLoopCore`, no disturbances, strict levy bound, `β_w ≤ min β`: zero claims is the worker's choice. |
| `workers_choose_no_claims_production` | PROVED under the named income-growth condition | Production core. |
| `worker_witness` | witness | Worker patience `1/8` on the complete core's witness. |
| `patient_worker_saves_NEGATIVE` | NEGATIVE | Worker patience `9/10` strictly gains by saving. |

Not built: the joint fixed point when patient workers save (human wealth depends on the capital path).
