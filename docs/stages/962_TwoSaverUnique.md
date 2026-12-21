# Stage 962: TwoSaverUnique (the two-saver split is unique)

Status: PROVED

File: [`formal/TwoSaverUnique.lean`](../../formal/TwoSaverUnique.lean) (4 audited declarations; imports Mathlib, `TwoSaverSplit`). Not compiled in this backfill round; no CI verdict in evidence.

Continuing Stage 961. Write `D(x) = κ₁ x + κ₂ (1 - x)` and `c = (1 - λ) γ / 2`.

* `fixed_poly`: `g(x) = x` gives `h(x) = (1 + γ) x D(x) - (1 + λγ) κ₁ x - c D(x) = 0`.
* `unique`: if `κ₁, κ₂ > 0`, `γ > 0` and `λ < 1`, at most one share in `[0, 1]` is a fixed point.

The reason: `h` is a quadratic with `h(0) = -c κ₂ < 0` and `h(1) = c κ₁ > 0`, so it crosses zero
once on `[0, 1]`. Together with Stage 961, the stationary split of two savers exists and is
unique, and the more frugal saver holds more than half.

## Not claimed

Convergence of the share path to this split from any start. That is open.

## Backfill audit

Witness: `unique_witness` applies `unique` by name at `κ₁ = 1 / 2`,
`κ₂ = 1 / 4`, `γ = 1`, `λ = 1 / 2`, for any two fixed shares in
`[0, 1]`. NEGATIVE: `unique_NEGATIVE` drops the named hypothesis `hl1`
(`λ < 1`) at the same saving fractions and issuance growth with
`λ = 1`; both zero and one are then fixed shares, so uniqueness fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
