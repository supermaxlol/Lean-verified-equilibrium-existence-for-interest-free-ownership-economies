# Stage 1004: LabourAggregate (aggregate labour supply over household types)

File: [`formal/LabourAggregate.lean`](../../formal/LabourAggregate.lean) (7 audited declarations; imports Mathlib, `LabourAllTypes`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Stage 1003 gave the hours `lopt w m φ = max 0 ℓ*` of one household type. Here there are finitely
many types `i`, each with population mass `μ i ≥ 0`, leisure weight `φ i > 0` and non-labour
income `m i ≥ 0`. At the wage `w > 0`, aggregate labour supply is

  `Lsup w = Σ μ_i lopt w (m i) (φ i)`.

* `lopt_continuousOn`: one type's hours are continuous in the wage on `(0, ∞)`.
* `lopt_monotone_wage`: one type's hours never fall when the wage rises. The reason is that
  `ℓ* = 1 / (1 + φ) - φ m / ((1 + φ) w)` and `φ m ≥ 0`.
* `Lsup_continuousOn`: aggregate supply is continuous in the wage on `(0, ∞)`.
* `Lsup_monotone`: aggregate supply never falls when the wage rises.
* `Lsup_bounds`: `0 ≤ Lsup w ≤ Σ μ_i`.
* `Lsup_lt_total`: if some type has positive mass, `Lsup w < Σ μ_i`. Nobody works every hour.
* `Lsup_wage_only`: if every type has `m i = 0`, then `Lsup w = Σ μ_i / (1 + φ_i)`, whatever
  the wage.

## Not claimed

Any property of the wage itself. Here the wage is a given positive number. Stage 1006 sets it from production.
