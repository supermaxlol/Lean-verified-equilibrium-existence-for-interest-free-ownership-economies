# Stage 995: RamseyFinite (an optimal finite-horizon capital path exists, with partial depreciation)

File: [`formal/RamseyFinite.lean`](../../formal/RamseyFinite.lean) (8 audited declarations; imports Mathlib, `RamseyConcave`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Resources `f(K) = A K^α + (1-δ)K` (Stage 979) with `0 ≤ α`, `0 ≤ A` and `δ ≤ 1`. Fix a horizon
`T` and a start `K_0 ≥ 0`. A plan is a vector of capital stocks `k_0, ..., k_T` with
`k_0 = K_0` and `0 ≤ k_{t+1} ≤ f(k_t)` for `t < T`. Consumption is `c_t = f(k_t) - k_{t+1}`,
so the plan never consumes a negative amount. The value of a plan is `Σ_{t<T} β^t u(c_t)`
for a utility function `u`. Terminal capital `k_T` is free and earns nothing.

* `mem_feasible`: membership in the feasible set unfolds to the constraints above.
* `fK_continuous`: `f` is continuous for `0 ≤ α`.
* `feasible_bounded`: on a feasible plan, `0 ≤ k_t ≤ B_t`, where `B_0 = K_0` and
  `B_{t+1} = f(B_t)`.
* `feasible_compact`: the feasible set is compact.
* `exists_optimal`: for every continuous utility `u` and every `β`, some feasible plan has the
  largest value among all feasible plans.
* `terminal_zero`: with horizon at least one, `β > 0` and strictly increasing `u`, every optimal
  plan leaves zero terminal capital.

The existence result is for continuous utility on the real line. Mathlib sets `log 0 = 0`, so
log utility is not covered: the feasible set contains plans with zero consumption, and there
the formula `Σ β^t log c_t` does not mean log utility.

## Not claimed

Existence for log utility, which needs a separate argument that optimal consumption stays
positive. Any Euler equation for the finite-horizon optimum. Any link between the
finite-horizon optimum and the infinite-horizon optimum of Stage 980.

## Backfill audit

Witness: `exists_optimal_witness` applies `exists_optimal` by name at
`α = 0`, `A = 1`, `δ = 1 / 2`, `β = 1 / 2`, `K0 = 1`, `T = 1`,
`u = id`; some feasible plan has the largest value.
NEGATIVE: `exists_optimal_NEGATIVE` drops the single named hypothesis
`hK0` (`0 ≤ K0`) in the same model with `K0 = -4`; then
`f(K0) = -1`, the feasible set is empty, and no optimal plan exists.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
