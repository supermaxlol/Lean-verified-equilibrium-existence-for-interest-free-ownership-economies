# Stage 546: SelectionDrift

File: [`formal/SelectionDrift.lean`](../../formal/SelectionDrift.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

Market selection when saving rates differ.

Stage 545 assumes a common saving fraction. With fractions `b h`, `b k`, the wealth ratio moves each period by
`(b h / b k) · (π h s / π k s)`, so the log ratio gains the fixed amount `log (b h / b k)` per period.

(i) `log_ratio_sum`: along a path, the log wealth ratio is its start plus the summed `log (b h / b k) + d`.
(ii) `ratio_zero_ae`: if `KL(q‖π k) − KL(q‖π h) + log (b h / b k) > 0`, then `W k / W h → 0` almost surely.
(iii) `saver_wins_ae`: with equal beliefs, the household that saves the larger fraction takes over almost surely.

Status: PROVED under stage 545's assumptions with the saving fractions fixed. So accuracy alone does not decide
survival: a household with the true belief but a low enough saving fraction loses to one with a wrong belief who
saves more (whenever the sum above is negative, apply (ii) with the roles swapped). The case where the sum is
exactly zero is stage 557 (`KnifeEdge`).
