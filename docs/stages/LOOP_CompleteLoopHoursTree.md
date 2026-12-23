# Chosen hours on the event tree

Module: `CompleteLoopHoursTree.lean`. Label: **PROVED** on finite trees. Author: Shehzad Ahmed.

`CompleteLoopTreeRange` proves existence with production on every finite event tree, with labour fixed. This module
lets households choose their hours at every node. No path is given, and neither returns nor the capital range are assumed.

| Result | Content |
| --- | --- |
| `YH_ratio_zero`, `YH_ratio_inf` | Output per unit of capital at chosen hours has no bound near zero capital and vanishes at large capital. |
| `treeE_prim`, `rentH_hyp` | The tree's conditions on technology and rent hold at chosen hours. |
| `solved_of_tree` | An equilibrium of the tree economy is one with chosen hours: cleared markets at every node, claims equal to capital, dues that add up to the levy, goods balance, and joint plans of claims and hours that no other joint plan beats. |
| `hours_tree` | Existence from primitives. One range serves every finite tree. |
| `hours_tree_witness` | Yearly numbers on the tree of the institution's shocks, for every length. Compute is scarce at the start, its rent goes to claims, and a budget cut closes financing. |
| `levy_too_large_NEGATIVE` | Drop only the bound on the levy. In every economy some levy then leaves a worker with no feasible plan. |

## Limits

- The wage levy rate and compute capacity are the same at every node. The rest of the levy is by labour share and may
  differ by node and with capital.
- Every household works, curvature is above one, and depreciation is strictly between zero and one.
- The tree is finite. Nothing is voted on.
- Wealth does not change hours. The preference rules it out.
- The witness numbers are an example and are not fitted to data.
