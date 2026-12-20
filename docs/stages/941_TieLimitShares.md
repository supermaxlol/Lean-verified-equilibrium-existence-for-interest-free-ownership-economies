# Stage 941: TieLimitShares (where tied savers end up)

Status: PROVED

File: [`formal/TieLimitShares.lean`](../../formal/TieLimitShares.lean) (5 audited declarations; imports Mathlib, `TieConvergence`). Backfill additions not compiled in this round; no CI verdict in evidence.

On Stage 940's path, with `S` nonempty, `γ > 0` and `λ < 1`:

* `share_identity`: each saver's share is the average saver share plus its average gap to the
  others, `s_i = (M + Σ_{j ∈ S} (s_i - s_j)) / k`.
* `share_limit`: every saver's share tends to `M / k = ((1 + λ γ) + k c) / ((1 + γ) k)`.
* `floor_after_one`: every non-saver holds the floor `c / (1 + γ)` from date one on.

So the path settles: the tied savers end with equal shares, and everyone else with the floor.
Which of Stage 930's continuum of rest points is reached is the equal one, for this class of
paths.

## Not claimed

The limit when the tied savers save unequal fractions.

## Backfill audit

Witness: `share_limit_witness` applies `share_limit` at two savers,
`γ = 1`, `λ = 0`, `q = 1 / 2`, starting shares `3 / 4` and `1 / 4`;
saver `0`'s share tends to `1 / 2`. NEGATIVE: `share_limit_NEGATIVE`
drops the named hypothesis `hl1 : lam < 1` at the same numbers with
`λ = 1`; the shares stay `3 / 4` and `1 / 4` from date one on, so saver
`0`'s share does not tend to `1 / 2`. No existing statement changed.
Label flag: the formal header carries no status label; the note label
PROVED is retained, not upgraded. Additions not compiled in this round;
no CI verdict in evidence.
