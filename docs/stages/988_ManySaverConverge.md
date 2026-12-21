# Stage 988: ManySaverConverge (many savers: the share path reaches the stationary split from any start)

File: [`formal/ManySaverConverge.lean`](../../formal/ManySaverConverge.lean) (8 audited declarations; imports Mathlib, `ManySaverStable`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Setting of Stages 984 to 987: `n` households save fixed fractions `κ_i > 0`, new issuance grows the
share base by `γ > 0`, and the part `1 - λ > 0` of it is shared equally. Let `f = c / (1 + γ)`
be the equal-issuance floor of Stage 985 and `ρ < 1` the factor of Stage 986.

* `path_shift`: the path from `x_0` read from date `k` on is the path from `x_k`.
* `global_rate`: from every starting split on the simplex, including splits where some households
  hold nothing, `|x_{t+1,i} - s*_i| ≤ ρ^t (1/f² - 1) s*_i` at every date. The bound does not depend
  on the start.
* `converges`: so every share converges to its stationary value.
* `converges_unique`: there is exactly one stationary split, and every path on the simplex
  converges to it.
* `three_converges`: the case of three households.

This answers the question left open by Stages 964 and 969: with any number of savers, the unique
stationary split is reached from any start, at a geometric rate. The two-saver result of Stage 964
is the case `n = 2`.

## Not claimed

Convergence when saving fractions change over time (Stage 991), when some household saves nothing,
or when `γ = 0` or `λ = 1` (Stage 989 shows what fails there).

## Builds on

Stage 987 (`ManySaverStable`, imported), Stages 984 to 986, and the open questions of Stages 964
(`TwoSaverConverge`) and 969 (`ManySaverUnique`).

## Backfill audit

Witness: `global_rate_witness` applies `global_rate` by name at two
households, `γ = 1`, `λ = 0`, saving fractions `![5 / 8, 1 / 4]`,
stationary split `![2 / 3, 1 / 3]`, starting split `![1, 0]`, `t = 0`,
household `0`. NEGATIVE: `global_rate_NEGATIVE` drops the single named
hypothesis `hf` (stationarity of the reference split) in the same
model with reference and starting split `![0, 1]`; household `0` holds
`1 / 4` after one date while the bound is a multiple of the reference
share `0`, so the bound fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
