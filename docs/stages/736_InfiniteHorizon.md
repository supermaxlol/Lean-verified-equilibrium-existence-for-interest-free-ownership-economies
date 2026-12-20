# 736 InfiniteHorizon (D5: 708 infinite horizon)

Status: PARTIAL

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

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`greedy_witness` applies `greedy` by name to state/action `ℝ`, action set `Icc 0 1`, constant reward `1`, unchanged state, `β = 1/2`, bound `1`: a stationary policy attains the Bellman equation in every state and `vstar H 0 = 2`.
`greedy_without_discount_NEGATIVE` drops the named hypothesis `hβ1 : β < 1` (`β = 1`) in the same model (compactness, nonemptiness, continuity, reward bound and `0 ≤ β` retained); a value function and greedy policy would satisfy `v x = 1 + 1 * v x`, impossible.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
