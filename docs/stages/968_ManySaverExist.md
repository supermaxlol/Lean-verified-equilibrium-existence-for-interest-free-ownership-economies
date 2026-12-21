# Stage 968: ManySaverExist (many savers: a stationary split exists)

Status: PROVED

File: [`formal/ManySaverExist.lean`](../../formal/ManySaverExist.lean) (5 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 967: `n` households with saving fractions `κ_i > 0`, issuance `γ > 0`, and the
part `1 - λ > 0` of new shares spread equally.

* `den_mono`: each `den_i(M)` rises with the saving mass `M`.
* `F_low`: at `M = κ_max` every share is at most `1/n`, so `F(κ_max) ≤ 1`.
* `exists_fixed`: some split on the simplex is stationary. The proof finds a mass `M` with
  `F(M) = 1` by the intermediate value theorem on `[M₁, κ_max]`, where
  `M₁ = (1 + λγ) κ_max / (1 + γ - (1-λ)γ/n)` makes the most frugal saver's share exactly `1`.

## Not claimed

Uniqueness is Stage 969. Convergence of the `n`-saver path from any start is not proved for `n > 2`.

## Backfill audit

Witness: `exists_fixed_witness` applies `exists_fixed` by name for
two households each saving one half, at `γ = 1` and `λ = 0`.
NEGATIVE: `den_mono_NEGATIVE` drops the named hypothesis `hl0`
(`0 ≤ λ`) in `den_mono` in the same model with `λ = -2`; the
denominator falls as the saving mass rises from one to two.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
