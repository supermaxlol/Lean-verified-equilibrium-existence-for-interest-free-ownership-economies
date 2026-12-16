# Stage 843 — InfiniteSequential (an infinite horizon with a budget at every date)

Status: PROVED

File: [`formal/InfiniteSequential.lean`](../../formal/InfiniteSequential.lean) (2 audited declarations; imports SequentialEconomy). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Setting

Periods are `k = 0, 1, 2, …`, and each period is a Stage 840 sequential economy. Its primitives may vary from period
to period, while ownership shares stay fixed. A household values a path by `Σ β^k U_k(x_k)`, with `0 ≤ β < 1` and
`0 ≤ U_k ≤ B`.

## Proved

- **`summable_disc`**: the discounted sum converges for every path.
- **`infinite_sequential`**: an infinite-horizon equilibrium exists. At every date of every period, enterprises
  maximise value, markets clear, date budgets hold and owners are solvent. No path that satisfies every date budget
  gives higher discounted utility.

## Not claimed

- Production or storage linking one period to the next.
- Efficiency of the infinite path.
- Uniqueness.
