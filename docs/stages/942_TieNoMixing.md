# Stage 942: TieNoMixing (without equal issuance, the starting split persists)

Status: NEGATIVE

File: [`formal/TieNoMixing.lean`](../../formal/TieNoMixing.lean) (4 audited declarations; imports Mathlib, `TieConvergence`). Backfill additions not compiled in this round; no CI verdict in evidence.

Stage 940's convergence needs the equal part of issuance, `c = (1 - λ) γ / n > 0`. This stage
shows that it is needed.

* `gap_frozen`: if `λ = 1` (all new shares pro rata), the gap between any two tied savers after
  date one never changes: `s_{t+1,i} - s_{t+1,j} = s_{1,i} - s_{1,j}` for every `t`.
* `no_convergence`: so if two tied savers differ at date one, their shares never come together.

So it is the equal part of issuance, not saving or the tie itself, that pulls the tied savers to
equal ownership. With purely pro-rata issuance the split they start from lasts forever.

## Not claimed

Anything about unequal saving fractions.

## Backfill audit

Witness: `no_convergence_witness` applies `no_convergence` at two savers,
`γ = 1`, `λ = 1`, `q = 1 / 2`, starting shares `3 / 4` and `1 / 4`, with
date-one shares `3 / 4` and `1 / 4` by `step_in`; the gap does not tend
to zero. NEGATIVE: `no_convergence_NEGATIVE` drops the named hypothesis
`hne` that the date-one shares differ, at the same numbers with saver `0`
on both sides of the gap; the gap is identically zero and tends to zero,
so the conclusion fails. No existing statement changed. Label flag: the
formal header carries no status label; the note label NEGATIVE is
retained, not upgraded. Additions not compiled in this round; no CI
verdict in evidence.
