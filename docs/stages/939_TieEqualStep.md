# Stage 939: TieEqualStep (tied savers with equal saving fractions: one step)

Status: PROVED

File: [`formal/TieEqualStep.lean`](../../formal/TieEqualStep.lean) (10 audited declarations; imports Mathlib, `ConstrainedShares`). Backfill additions not compiled in this round; no CI verdict in evidence.

Stage 930 showed that under a tie at the top patience, resting ownership is not pinned down by
the rest-point condition alone. This stage and the next three study the path. Let a set `S` of
households save the same fraction `q > 0` of their holdings, and let everyone else save nothing
(Stage 924: only the most patient hold). Write `m = Σ_{j ∈ S} s_j` for the savers' total share and
`c = (1 - λ) γ / n` for the equal part of issuance.

* `save_in`, `save_out`: after saving, a saver in `S` holds `s_i / m` of the carried shares and
  everyone else holds nothing.
* `diff_step`: for two savers `i, j ∈ S`, the gap after one step is `(1 + λ γ) / (1 + γ)` times
  the old gap divided by `m`.
* `mass_step`: after one step the savers hold `((1 + λ γ) + |S| c) / (1 + γ)` in total, whatever
  the start.
* `step_out`: after one step every non-saver holds the floor `c / (1 + γ)`.

## Not claimed

That equal saving fractions follow from the tied households' optimal plans;
Stage 919 shows any split of the capital is optimal, so this is one case among many.

## Backfill audit

Witness: `diff_step_witness` applies `diff_step` at two savers, `γ = 1`,
`λ = 0`, `q = 1 / 2`, shares `3 / 4` and `1 / 4`; the one-step gap is
`1 / 4`. NEGATIVE: `diff_step_NEGATIVE` drops the named hypothesis
`hi : i ∈ S` at the same numbers with only household `1` saving; the
formula would give gap `1` and the actual gap is `-1 / 2`. No existing
statement changed. Label flag: the formal header carries no status label;
the note label PROVED is retained, not upgraded. Additions not compiled
in this round; no CI verdict in evidence.
