# Witnesses for the complete core

Module: `CompleteLoopWitnesses.lean`. Label: **PROVED** for witnesses and **NEGATIVE** for dropped-hypothesis results, copied from the per-result labels below. Author: Shehzad Ahmed.

Concrete economies for the main theorems that the witness census found without one, and NEGATIVEs
that drop one hypothesis each. Where a conclusion is long the witness is stated as the theorem's own
conclusion at the concrete economy (`type_of%`), so every hypothesis is discharged there.

| Result | Content |
| --- | --- |
| `production_worker_witness` | On `witY` (levy rate `1/2000`, no cost surge) workers' net income is a twentieth of output and positive, the return is positive, and income grows enough for patience `1/128`: the worker clause of `chain_closes` applies. |
| `production_worker_saves_NEGATIVE` | Drop income growth (patience `1/2`): a worker who saves at date 0 does strictly better. |
| `b5_witness` | `b5_same_path` and `b5_converges` on `witB5` (`witY` with one patience `1/2`). |
| `households_witness`, `household_optimal_witness`, `humanWealth_witness` | The AK household theorems at `house_reg`. |
| `complete_start_witness` | `complete_start_in_kernel` at `shrinkPar`. |
| `start_outside_kernel_NEGATIVE` | Drop `PriceCapacity` (output coefficient 8): the start is outside the kernel. |
| `survival_witness` | B3 under `altLaw`, a law that depends on the history and never draws a cost surge. |
| `nonviable_start_NEGATIVE` | From captured governance the institution survives with probability zero. |
| Instances | `dated_crra_bellman`, `step_bellman`, `book_value_exact`, `price_tendsto_book_value`, `crra_owner_choice`, `owner_bellman`, `infinitePi_eq_trajLaw`. |

`crra_chain_witness` and `rationed_chain_witness` now state the whole chain (`CRRAChainAt`,
`RationedChainAt`) at every date.

Not built: a witness for `knife_edge_forced_any_policy`, which needs the 1771 policy stock along a
knife-edge path at every date. Not built either: a NEGATIVE for `crra_slack` without `DemandAtBand`.

## Assumptions

No headline theorem is stated in this file. It supplies witnesses and NEGATIVEs for headlines in other files.
