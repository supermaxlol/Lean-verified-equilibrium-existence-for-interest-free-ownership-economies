# Stage 1004: LabourAggregate (aggregate labour supply over household types)

File: [`formal/LabourAggregate.lean`](../../formal/LabourAggregate.lean) (9 audited declarations; imports Mathlib, `LabourAllTypes`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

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

## Backfill audit

Witness: `Lsup_bounds_witness` applies `Lsup_bounds` by name with one
type (`Fin 1`) of mass `2`, non-labour income `0`, leisure weight `1`,
at wage `3`, so aggregate supply lies between `0` and total mass.
NEGATIVE: `Lsup_bounds_NEGATIVE` drops the single named hypothesis
`hμ` (nonnegative masses) in the same model; with mass `-1` instead,
aggregate supply is `-1 / 2`, so the lower bound fails without `hμ`
(`hm`, `hφ`, `hw` still hold). Label: the formal header carries no
explicit status label, so the note label PROVED is retained and
flagged as unmatched in the header, not upgraded. Not compiled in
this backfill round; no CI verdict in evidence.
