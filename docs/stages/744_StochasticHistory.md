# 744 StochasticHistory (history-dependent policies, 739's open item)

Status: PROVED

File: [`formal/StochasticHistory.lean`](../../formal/StochasticHistory.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

A policy `τ : List Sx → X → Act` picks the action from the shock history and the current state; from a fixed start
this is every non-anticipating policy. Reuses 739's `vstar`, `le_bell`, `Ev_add`.
- `history_le`: `JH n τ x ≤ v*(x) + βⁿ‖v*‖` for every such policy (739's induction, generalised over subtrees).
- `markov_eq`: a Markov policy is the case `τ h = τM (length h)`; values agree with 739 `J`.
- `history_limsup`: if the value converges, its limit is ≤ v*(x). With 739 `greedy_tendsto`, v* is the optimal
  value over all non-anticipating policies.

Not claimed: randomised policies; infinitely many shocks; unbounded (log) rewards with shocks (740 × 739 remains
OPEN). `history_limsup` takes convergence of the policy value as a hypothesis (it holds for bounded rewards; not
proved here).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 746: log rewards with finite shocks (746).
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02
The 740 × 744 combination (log rewards with shocks and history-dependent policies together) is closed by 746 itself.
`LogShock.JU_le`, `JL_eq` and `policy_optimal` quantify over `τ : List Sx → ℝ → ℝ`, the shock history and current
wealth. Still OPEN: randomised policies, infinitely many shocks, and the limsup version (no convergence hypothesis).
