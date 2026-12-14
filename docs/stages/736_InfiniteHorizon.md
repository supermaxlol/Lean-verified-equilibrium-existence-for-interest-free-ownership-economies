# 736 InfiniteHorizon (D5: 708 infinite horizon)

Status: PROVED

File: [`formal/InfiniteHorizon.lean`](../../formal/InfiniteHorizon.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 2 linter warnings, not errors).

Compact action set, continuous bounded reward (`|r| ≤ Rb`), continuous deterministic transition, `0 ≤ β < 1`.
- `T`: the Bellman operator maps bounded continuous functions to bounded continuous functions (maximum theorem via
  `IsCompact.continuous_sSup`) and is a β-contraction (`T_contr`); Banach gives a unique fixed point `vstar`.
- `greedy`: a stationary policy attaining the max in the Bellman equation exists.
- `plan_le`: no plan's discounted reward over n periods exceeds `v*(x0) + β^n‖v*‖`;
  `greedy_tendsto`: the greedy plan's discounted rewards converge to `v*(x0)`. So `v*` is the optimal value and the
  greedy stationary policy attains it.
On paper only: random transitions (730 + contraction, same argument with expectations) and unbounded log rewards
(needs a weighted-norm contraction).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 739, 740: stochastic / log infinite horizon.
- Nothing in this note stays OPEN.
