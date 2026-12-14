# Stage 861 — AverageRewardReserveControl (undiscounted average-reward Bellman span contractions for reserve control)

Status: PROVED

File: [`formal/AverageRewardReserveControl.lean`](../../formal/AverageRewardReserveControl.lean) (6 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Control.MarkovDecision.SpanContraction`, The PaperLib contributors, Apache 2.0 license, with undiscounted reserve-control bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Extends Stage 736 (`InfiniteHorizon`, discounted `β < 1` Bellman contractions) to undiscounted (`β = 1`) long-run average-reward reserve management via the Dobrushin / minorization span-seminorm contraction.

## Proved

- **Relative Bellman span-seminorm contraction and fixed-point existence** (`spanSeminorm_relBellmanOp_sub_le`, `exists_relBellmanOp_fixedPt_of_iterates`, `exists_relBellmanOp_fixedPt_of_nullMeasurable`).
- **Sharp non-minorized boundary** (`exists_bool_nonminorized_swap_noncontractive`): explicit 2-state swap kernel failing minorization where the relative Bellman operator is non-contractive.
- **Undiscounted reserve ACOE bridges** (`undiscounted_reserve_acoe_solution`, `two_regime_reserve_acoe_and_boundary`): derive an exact average-cost optimality equation (ACOE) relative value function under uniform kernel minorization and contrast the minorized two-regime contraction against the non-minorized periodic boundary.

## Not claimed

- Average-reward optimality without uniform Doeblin minorization or ergodicity.
