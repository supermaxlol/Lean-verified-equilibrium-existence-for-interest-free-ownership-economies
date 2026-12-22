# The capital range derived from technology and patience

Modules: `CompleteLoopCapitalRange.lean`, `CompleteLoopCRRASummable.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

`CompleteLoopOneChain` assumed the capital range: the box `[m, M]`, the lower factor `ρlo` and a bound
`k < 1` on `β_j R^{1-σ_j}` at every return in the box. Here none of them is a hypothesis. They are
replaced by technology and patience, and the same conclusions hold.

| Result | Content |
| --- | --- |
| `cut_never_binds` | Lower edge. Capital falling to `m` would need consumption growth that the goods at `m` cannot supply. Holds for every curvature. |
| `Psi_mem` | Upper edge. Goods alone keep capital below `M` when `f(M) ≤ M`. |
| `consumption_floor` | Aggregate consumption stays above one `ε > 0` at every date and every horizon. |
| `return_floor`, `discount_bound`, `wage_bound` | Products of returns are at least `η b^{-n}`, `b` the largest patience. Discounted factors and discounted wages then have one summable bound for every horizon. This replaces `k`. |
| `edges_exist` | Output per unit of capital unbounded near zero and vanishing at infinity, depreciation above zero and patience below one give `m`, `M` and `Kg`. |
| `one_chain_from_edges` | The single chain from three conditions, each at one capital level. |
| `one_chain_from_primitives` | The single chain from technology and patience. Every clause of `OneProps` holds on a path in `[m, M]`. |
| `milestone_from_primitives` | With rationed output, the milestone chain at every date on that path. The conditions (`Plain`) mention no range. |
| `ordinary_witness` | Capital share `0.33`, compute share `0.05`, depreciation `0.08`, levy `0.02`, curvature 2, patience `0.96` and `0.94`, labour split evenly, no cost surge. |
| `step_bellman_any`, `plan_optimal_sum`, `tail_tendsto_sum` | Generic, in `CompleteLoopCRRASummable`: the CRRA optimum and whole-plan optimality when products of discounted factors are summable. Single dates may have `β R^{1-σ} ≥ 1`. |

## NEGATIVE

| Result | Drops |
| --- | --- |
| `assumed_range_empty_NEGATIVE` | On the witness economy no `m`, `M`, `ρlo`, `k`, levy bound and cap meet `CompleteLoopOneChain.OHyp`. So the assumed range excluded yearly numbers with curvature 2. |
| `no_upper_edge_NEGATIVE` | Output `31 K`: output per unit of capital does not vanish. No path of the single chain stays in any range. |
| `no_lower_edge_NEGATIVE` | Output `K`: returns stay low at low capital. No path of the single chain stays in any range. |

## Still assumed

Regular primitives, output increasing and continuous with output per unit of capital falling,
depreciation above zero and at most one, patience below one, curvatures positive and not one, labour
shares given, and a levy path whose share stays at most `lbar` with `α + γ + lbar < 1`. For rationed
output the behaviour of output per unit of capital is a theorem (`outR_ratio_zero`, `outR_ratio_inf`).

## Limits

- The range and the cap `s0` are proved to exist and are not computed.
- The no-borrowing clause of `OneProps` keeps its own conditions. With the cap near one its start
  condition asks a household with labour for about its labour share of the claims, which is strong.
- Zero depreciation is not covered.
- One equilibrium path is found. Uniqueness is not claimed.
