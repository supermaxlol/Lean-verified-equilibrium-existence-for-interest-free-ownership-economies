# Stage 986: ManySaverRatio (many savers: a Lyapunov ratio that shrinks every period)

File: [`formal/ManySaverRatio.lean`](../../formal/ManySaverRatio.lean) (9 audited declarations; imports Mathlib, `ManySaverInvariant`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Setting of Stages 984 and 985, with `κ_i > 0`, `γ > 0` and `0 ≤ λ < 1`. Let `s*` be the
stationary split (Stage 985) and `M* = ∑ κ_j s*_j` its saving mass. Write

`w_i = (1 + λγ) κ_i / ((1 + γ) M*)` and `ρ = (1 + λγ) κ_max / ((1 + γ) M*)`.

* `weight_lt_one`, `rate_lt_one`: every `w_i` is in `(0, 1)`, and so is `ρ = max_i w_i`.
* `step_mix`: for any split `s` with saving mass `M > 0`, each new share is a mix of the old share
  rescaled by `M*/M` and the stationary share:
  `stepK(s)_i = w_i (M*/M) s_i + (1 - w_i) s*_i`.
* `ratio_step`: suppose `lo s*_i ≤ s_i ≤ hi s*_i` for every `i`, with `lo > 0`. Then the new split
  satisfies the same kind of bounds with `lo'`, `hi'` such that
  `hi'/lo' - 1 ≤ ρ (hi/lo - 1)`.

So `V(s) = max_i (s_i/s*_i) / min_i (s_i/s*_i)`, the largest over smallest ratio to the stationary
split, is a Lyapunov function: `V - 1` falls at least by the factor `ρ < 1` every period. This holds
for every number of savers, three included, and does not assume the stationary split is stable.

## Not claimed

The limit of the path (Stages 987 and 988).

## Builds on

Stage 985 (`ManySaverInvariant`, imported) and Stage 984 (`ManySaverMap`).

## Backfill audit

Witness: `ratio_step_witness` applies `ratio_step` by name at two
households, `γ = 1`, `λ = 0`, saving fractions `![5 / 8, 1 / 4]`,
stationary split `![2 / 3, 1 / 3]`, current split `![1 / 2, 1 / 2]`,
`lo = 3 / 4`, `hi = 3 / 2`. NEGATIVE: `ratio_step_NEGATIVE` drops the
single named hypothesis `hf` (stationarity of the reference split) in
the same model with reference and current split `![0, 1]` and
`lo = hi = 1`; household `0`'s new share `1 / 4` cannot be at most
`hi' * 0`, so the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
