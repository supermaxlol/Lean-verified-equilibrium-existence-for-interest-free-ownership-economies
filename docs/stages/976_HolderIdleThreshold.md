# Stage 976: HolderIdleThreshold (when the holder works, in terms of deep parameters only)

Status: PROVED

File: [`formal/HolderIdleThreshold.lean`](../../formal/HolderIdleThreshold.lean) (6 audited declarations; imports Mathlib, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence.

At the patient stationary stock `k* = K*_δ` (Stage 966), write `w = (1-α)A k*^α` for the wage
and `ρ = (R(k*) - 1) k*` for the holder's net capital income per unit of labour.

* `ratio`: `α w (1 - β) = (1 - α) ρ (1 - β(1-δ))`. The ratio `ρ / w` does not depend on `A`.
* `works_iff`: the holder's hours are non-negative (Stage 965) exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `works_strict_iff`: the strict version.
* `labour_share`: labour's share of net output is
  `w/(ρ + w) = (1-α)(1-β(1-δ)) / ((1-α)(1-β(1-δ)) + α(1-β))`.

So whether the capital holder works depends only on `α, β, δ`, its leisure weight `φ` and worker
labour `L_w`, not on productivity `A`.

## Not claimed

Any statement away from the stationary state.

## Backfill audit

Witness: `works_iff_witness` applies `works_iff` by name at
`α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0`, `φ = 1`, `Lw = 10`: the
holder's hours are non-negative exactly when the deep-parameter
inequality holds. NEGATIVE: `works_iff_NEGATIVE` drops the named
hypothesis `hA` (`0 < A`) at the same `α`, `β`, `δ`, `φ` and `Lw`
with `A = 0`; both `wk` and `rho` are `0`, so the left-hand inequality
holds while `5 / 2 ≤ 1 / 4` fails and the equivalence breaks.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
