# Stage 522: UnequalGrowth

Status: PARTIAL

File: [`formal/UnequalGrowth.lean`](../../formal/UnequalGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

Growth with different saving rates.

Scale follows total savings and beliefs are common, as in stage 511; saving rates `β_h` may differ. Write `w_s` for
output and `σ₀` for surplus per unit of total savings.

(i) `step_formula`: next savings are `β_h ((1−τ)(S_h w_s + ς_h A σ₀) + τ A (w_s + σ₀)/N)`.
(ii) `total_bounds`, `path_bounds`: the total grows by a factor between `β_min (w_s + σ₀)` and `β_max (w_s + σ₀)`.
(iii) `full_pool_exact`: with full pooling the factor is exactly `mean(β) (w_s + σ₀)`.
(iv) `perron`: if output per unit is the same in all states and everyone has some surplus or pooled income, there are
     shares that reproduce themselves, with a growth factor `λ`.
(v) `sandwich`, `exact_rate`: then from any starting distribution the long-run growth rate is exactly `log λ`.
(vi) `lambda_bounds`: `λ` lies between `β_min (w + σ₀)` and `β_max (w + σ₀)`.

Limits: with output varying across states and incomplete pooling only the bounds in (ii) are proved; the exact rate is
then a growth rate of a product of random matrices. Different beliefs are covered only by the wider bounds of stages
505 and 515.
