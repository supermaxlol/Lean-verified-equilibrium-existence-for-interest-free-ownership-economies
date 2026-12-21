# Stage 480: log portfolios with overlapping payoffs

Status: PROVED

File: [`formal/OverlappingPayoffs.lean`](../../formal/OverlappingPayoffs.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 clean audits, no sorryAx).

## Setup
Stage 453 assumed each issue pays only in its own outcome state. Here issue `j` pays `R s j ≥ 0` per unit in state `s`. Spending `y_j` buys `y_j/q_j` units, wealth in state `s` is `W_s(y) = Σ_j R s j · y_j/q_j`, and expected utility is `Σ_s π_s log W_s(y)`.

## Results
- `kelly_optimal`: if `y` satisfies the first-order (Kelly) condition `Σ_s π_s R s j/(q_j W_s(y)) = λ` for every issue `j`, then `y` maximises expected log utility among all portfolios with the same total spending and positive wealth in every state.
- `kelly_lambda`: the multiplier is forced: `λ·Σy = Σπ`, so `λ = 1/S`.
- `diagonal_kelly`: with non-overlapping payoffs the proportional rule `y_j = π_j S` satisfies the condition (recovers 453).
- `example_foc`, `example_optimal`, `example_not_proportional`, `example_strict`: two equally likely states, a safe issue paying 1 in both and a risky issue paying 3 in state 0 only, prices 1, savings 4. The optimal spending is (3, 1), not the proportional (2, 2), and gives strictly higher expected utility (½ log 18 > ½ log 16).

## Reading
With overlapping payoffs, payoffs change spending even for log households, so the 453 conclusion "payoffs affect welfare, not spending" depends on the non-overlap assumption.

## Open
- Existence of a Kelly portfolio in general (interior solution).
- Existence and uniqueness of the joint issue equilibrium with overlapping payoffs (demand is no longer of the 414 log form).
- Non-log utility with overlap.

## Witness/NEGATIVE backfill
- `kelly_optimal_witness`: two-state example, optimal `exy = ![3, 1]` against proportional `![2, 2]`; hypotheses checked composing `example_foc`/`example_W`, then `kelly_optimal` applied.
- `kelly_optimal_NEGATIVE`: same payoffs/prices with named first-order hypothesis `hfoc` dropped at candidate `![2, 2]` (first-order values `5/16` vs `3/16`, no multiplier); optimality fails by composing `example_strict`.
- Composition: stage-453 diagonal case is `diagonal_kelly`; general Kelly existence and joint-equilibrium existence remain OPEN as above.
