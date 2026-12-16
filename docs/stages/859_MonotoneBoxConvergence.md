# Stage 859 — MonotoneBoxConvergence (Boyd–Wong nonlinear contractions and positive orthant box convergence)

Status: PARTIAL

File: [`formal/MonotoneBoxConvergence.lean`](../../formal/MonotoneBoxConvergence.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Analysis.FixedPoint.BoydWong` and `PaperLib.Analysis.FixedPoint.OrthantOrder`, The PaperLib contributors, Apache 2.0 license, with original forward-ownership bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Strengthens Stage 837 (`ForwardUnique`) and Stage 851 (`UniquenessBoundaries`) from uniqueness alone to constructive Picard-iteration convergence on compact boxes and complete metric spaces, even when the forward-valuation operator is non-Lipschitz or lacks a uniform contraction ratio.

## Proved

- **Boyd–Wong nonlinear gauge contractions** (`IsBoydWongGauge.existsUnique_fixedPoint`, `IsBoydWongGauge.existsUnique_fixedPointOn`, `not_lipschitzWith_sublinearBoydWongMap`).
- **Monotone and cooperative orthant box convergence** (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`, `existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`).
- **Ownership-GE convergence bridges** (`forward_ownership_boydWong_unique`, `positive_monotone_forward_box_convergence`, `cooperative_two_fund_return_convergence`): prove unique forward-valuation fixed points and global Picard convergence from every starting point in a positive orthant box `[a, b]` for monotone sub-homogeneous forward maps and cooperative two-fund return systems.

## Not claimed

- Convergence for non-monotone or anti-cooperative dynamics without a contraction gauge.
