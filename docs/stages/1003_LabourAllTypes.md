# Stage 1003: LabourAllTypes (labour for every household type)

File: [`formal/LabourAllTypes.lean`](../../formal/LabourAllTypes.lean) (9 audited declarations; imports Mathlib, `LabourChoice`, `LabourIncomeEffect`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Stage 953 solved the interior case `φ m ≤ w` and Stage 954 the corner `w ≤ φ m`. Here both are
put into one closed form. With wage `w > 0`, non-labour income `m ≥ 0` and leisure weight
`φ > 0`, the chosen hours are

  `lopt = max 0 ℓ*`, with `ℓ* = (w - φ m) / ((1 + φ) w)`.

So the household works `ℓ*` when `φ m < w` and does not work when `φ m ≥ w`.

* `lopt_interior`: when `φ m ≤ w`, `lopt = ℓ*`.
* `lopt_corner`: when `w ≤ φ m`, `lopt = 0`.
* `lopt_mem`: `0 ≤ lopt < 1` for every household type.
* `lopt_optimal`: `u(ℓ) ≤ u(lopt)` for every `ℓ ∈ [0, 1)` with `m + w ℓ > 0`.
* `wage_only`: with `m = 0`, `lopt = 1 / (1 + φ)`, whatever the wage.
* `lopt_antitone_income`: more non-labour income never means more hours.
* `works_iff`: the household works a positive amount exactly when `φ m < w`.

The side condition `m + w ℓ > 0` in `lopt_optimal` matters only when `m = 0` and `ℓ = 0`. There
consumption is zero, and Mathlib sets `log 0 = 0`, so the formula `u(0)` is not the true
utility. Every other feasible choice satisfies it.

## Not claimed

Uniqueness of the maximiser, and labour supply inside the full economy, where `w` and `m` depend on the capital stock.

## Backfill audit

Witness: `lopt_optimal_witness` applies `lopt_optimal` by name at
`w = 2`, `m = 1`, `φ = 1` and comparison hours `ℓ = 0`, so
`u(0) ≤ u(lopt)`. NEGATIVE: `lopt_optimal_NEGATIVE` drops the single
named hypothesis `hφ` (a positive leisure weight) in the same model
`w = 2`, `m = 1`; with `φ = -1`, `lopt = 0` and `u(0) = 0`, but
`u(1 / 2) = 2 log 2 > 0`, so the conclusion fails without `hφ`.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
