# Stage 664: positive saving with the surplus foreseen (sharpens stage 655)

Status: PROVED

File: [`formal/SavingPositive.lean`](../../formal/SavingPositive.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Setting (stage 654): a household with income y > 0 chooses x ∈ [0, y) to maximise log(y − x) + γ Σ π_t log(a_t x + c_t), with a_t, c_t > 0. Write D = γ Σ_t π_t a_t / c_t, the future value of the first unit saved.

- **(i) `saving_zero`, `saving_zero_unique`.** If D ≤ 1/y, zero saving is optimal, by the tangent bound log u − log v ≤ u/v − 1. By 654's `opt_unique` it is the only optimum.
- **(ii) `saving_pos`.** If D > 1/y, every optimum is strictly positive. The lower bound log u − log v ≥ 1 − v/u gives V(x) − V(0) ≥ x·b(x), where b is continuous with b(0) = D − 1/y > 0.
- **(iii) `agg_pos_of_D`.** In 654's cycle, if one household has D > 1/y at the anticipated aggregate, the aggregate saved is positive. So 510's `Good` condition (A > 0) holds at the fixed point.

**Criterion:** saving is positive exactly when the first unit saved is worth more tomorrow than today, γ Σ π a/c > 1/y. It always holds when foreseen outside income c is small relative to y.

**Overlap note (2026-12-01):** stage 655 `SurplusPositive` already proved (ii) and the aggregate statement, using derivatives. What is new here is the converse (i): if D ≤ 1/y, zero is the unique optimum. So D > 1/y is necessary as well as sufficient. The proofs here are derivative-free.
