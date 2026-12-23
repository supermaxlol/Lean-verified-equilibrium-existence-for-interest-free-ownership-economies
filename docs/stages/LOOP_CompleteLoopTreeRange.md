# Production on the event tree, with the capital range derived

Modules: `CompleteLoopTreeRange.lean`, `CompleteLoopComputeRent.lean`, `CompleteLoopTreeRangeWitness.lean`, `CompleteLoopTreeRangeInfinite.lean`, `CompleteLoopTreeRangeInfiniteWitness.lean`. Label: **PROVED** on finite trees. With no last date: the conditions for the limit theorem of `CompleteLoopTreeInfinite` are **PROVED** here. Author: Shehzad Ahmed.

`CompleteLoopTree.tree_equilibrium` has households that may not borrow, but its conditions (`THyp`) rule
out ordinary production near zero capital. Here the production economy `prodTree` has an equilibrium on
every finite tree of shocks, and the capital range is a result.

| Result | Content |
| --- | --- |
| `euler_ge`, `child_growth` | Where a household carries out less than its limit, marginal utility is at least the discounted expected value of one more claim. Some child then has consumption at least `(β R)^{1/σ}` times that at the node. The chances drop out. |
| `clamp_hyp`, `treeEq_of_clamp` | The economy with capital read inside a band meets `THyp`. An equilibrium that stays in the band is one of the true economy. |
| `band_step` | Capital in its band at a node stays in its band at every child, at open and at closed nodes. |
| `tree_edges_exist` | Technology and patience give `m` and `M`. |
| `tree_range` | Existence for any profile of floors that falls by `1-δ` after a closed node. The levy is in goods and may differ by node. |
| `tree_from_primitives` | One `m` and one `M` serve every finite tree, whatever its length, chances, levies and closures. Capital at a node is at least `m (1-δ)^r`, with `r` the run of closures before it. |
| `tree_from_plain` | The same for rationed output with compute rent paid to the owners of capital. |
| `rent_eq_max`, `income_mono`, `income_ratio_anti` | In `CompleteLoopComputeRent`. The rent is `max 0 (γ Y_cap - c C)`. Capital income with the rent grows with capital and falls per unit of capital, also where capacity starts to bind. |
| `yearly_tree_witness` | Capital share `0.33`, compute share `0.05`, depreciation `0.08`, curvature 2, patience `0.96` and `0.94`, both working. A budget cut has chance `1/4` and closes financing. Compute is scarce at the start. One range serves every length of the tree. |

Every plan is best for true CRRA utility among feasible plans with positive consumption, and consumption is
positive at every node.

## NEGATIVE

| Result | Drops |
| --- | --- |
| `old_conditions_NEGATIVE` | On the witness economy no constants meet `CompleteLoopTree.THyp`. |
| `uniform_floor_NEGATIVE` | The closures. With financing closed at every node no positive floor holds on trees of every length. |
| `full_depreciation_floor_NEGATIVE` | `δ < 1`. A closed root leaves nothing to its children. |
| `share_alone_NEGATIVE` | Capital's own share. The rent alone rises per unit of capital between two levels. |

## No last date

| Result | Content |
| --- | --- |
| `prod_ihyp` | The production economy on the infinite tree meets the conditions `IHyp` of `CompleteLoopTreeInfinite`, when closures are rare enough: `β_j (q G_j + (1-q)/G_j) < 1` with `G_j = (1-δ)^{1-σ_j}` and `q` the largest chance of a closure after any history. |
| `infinite_from_plain` | One `m` and one `M` serve every law of shocks. For every last date the cut economy has an equilibrium in the same band, node by node. |
| `yearly_infinite_witness` | The yearly numbers above on the infinite tree. A cut closes financing after every history and the next quiet date reopens it. |
| `closed_for_good_NEGATIVE`, `only_rare_dropped_NEGATIVE` | Drops the limit on closures. With financing closed at every node and curvature 4, discounted utility falls below every bound for every household. Every other condition of `infinite_from_plain` holds there. |

The equilibrium with no last date is the limit of these cut economies, by `CompleteLoopTreeInfinite`. The
two are composed in a file of their own. The chance of a closure is bounded after every history, not only on
average. The condition on closures is sufficient, not necessary.
The levy here is at most a share of output at every capital level, so a fixed amount of goods does not fit.

## Still assumed

Rising output that falls per unit of capital, unbounded per unit near zero capital and vanishing at large
capital (theorems for rationed output). Depreciation strictly between zero and one. Patience below one.
Curvature above one for every household. Some labour for every household. Positive chances. A levy of at most
the share `lbar` of output with `α + γ + lbar < 1`.

## Limits

- The tree is finite, so there is a last date. `m` and `M` do not depend on its length. The positive level
  that consumption stays above does.
- Curvature below one, log utility and pure owners are not covered.
- The limit at a closed node is on each household, so it also stops the sale of old claims there.
- The range is proved to exist and is not computed. Uniqueness is not claimed.
- The witness numbers are an example and are not fitted to data. Rent is shown to be positive at the root only.
- The single chain still pays compute rent to nobody.
