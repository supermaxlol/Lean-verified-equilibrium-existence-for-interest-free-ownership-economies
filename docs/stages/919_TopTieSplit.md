# Stage 919: TopTieSplit (ties at the top patience)

Status: NEGATIVE

File: [`formal/TopTieSplit.lean`](../../formal/TopTieSplit.lean) (2 audited declarations; imports Mathlib, `StationaryHolder`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 908 built the stationary state with one most patient household. Here several households
share the top patience: `β_i R = 1` for every `i` in a set `S`.

* `tie_stationary`: take any capital holdings `k_i ≥ 0` that are zero outside `S` and add up to
  `K`. Then each household in `S` holding `k_i` forever is optimal for it, and each household
  outside `S` (with `β_i R ≤ 1`) consuming its grant is optimal for it. Capital clears.
* `tie_split_free`: if two households tie at the top, then for every `θ ∈ [0, 1]` the split
  `(θ K, (1 - θ) K)` is such a stationary state. So the stationary state does not pin down how
  tied households share the capital.

So under the no-borrowing limit with ties, capital still goes only to the most patient. Among
them, the split is decided by history, not by the stationary conditions.

## Not claimed

Which split is reached from given starting wealth.
