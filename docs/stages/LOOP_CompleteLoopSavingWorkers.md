# Saving workers on the production path

Module: `CompleteLoopSavingWorkers.lean`. Label: **PROVED** (full depreciation). Author: Shehzad Ahmed.

Every household has log patience, starting claims and a labour share. It values its future net
wages at the coming returns (human wealth) and saves out of claims plus human wealth. Output is the
rationed output of `CompleteLoopRationed`, so the compute market clears at every capital level. The
return changes every date. The levy share follows the institution's funding, which a cost surge
raises.

With full depreciation capital income is the share `a_t = α/(1-γ-λ_t)` of the resources left to
households. The economy then splits. Wealth shares move by patience alone, and the ratio of
resources to wealth has a closed form. Only the starting shares depend on human wealth, through one
linear equation with one root.

| Result | Content |
| --- | --- |
| `log_plan_optimal` | A log saver whose wealth grows at patience times the return does at least as well, up to `β^T/(1-β)`, as any plan with no borrowing, under any changing return. |
| `humanWealth_fixed_point` | Gate D: the starting ratio `v_0` is the unique fixed point of the map that human wealth induces. |
| `saving_workers_close` | `SavingProps`: capital positive; claims clear and start at `x0_j K0`; budgets; consumption `(1-β_j)` of wealth; wealth grows at `β_j R_{t+1}`; human wealth is the value of net wages and nonnegative; optimality at every horizon; goods balance with the levy and compute at the market price; no borrowing under `PatientLabour` with a levy share that never falls. |
| `saving_chain_closes` | `SavingChain` at every date: events, evidence, recognition, escrow by ownership share, levy financing, compute clearing with its rent, positive net wages, budgets, optimality, claims clear and never negative, the institution in K_I, goods balance. |
| `lamI_mono` | The levy share never falls along the institution's path: a cost surge only raises administrative cost. |
| `saving_witness` | `witY`, levy rate `1/3200`, no cost surge, all labour with patience `1/2`: `SavingProps` and `SavingChain` hold, `v_0 = 15/17`, and the worker's claims rise from 32 to `112/3` at date 1. |
| `impatient_worker_borrows_NEGATIVE` | Drop `PatientLabour` (labour with patience `1/8`): the optimal plan holds negative claims at date 2. |

Not built: depreciation below one, and the mixed case where impatient workers sit at the
no-borrowing limit while others save.
