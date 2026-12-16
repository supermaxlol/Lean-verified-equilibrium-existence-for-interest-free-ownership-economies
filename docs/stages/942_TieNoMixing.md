# Stage 942: TieNoMixing (without equal issuance, the starting split persists)

Status: NEGATIVE

File: [`formal/TieNoMixing.lean`](../../formal/TieNoMixing.lean) (2 audited declarations; imports Mathlib, `TieConvergence`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 940's convergence needs the equal part of issuance, `c = (1 - λ) γ / n > 0`. This stage
shows that it is needed.

* `gap_frozen`: if `λ = 1` (all new shares pro rata), the gap between any two tied savers after
  date one never changes: `s_{t+1,i} - s_{t+1,j} = s_{1,i} - s_{1,j}` for every `t`.
* `no_convergence`: so if two tied savers differ at date one, their shares never come together.

So it is the equal part of issuance, not saving or the tie itself, that pulls the tied savers to
equal ownership. With purely pro-rata issuance the split they start from lasts forever.

## Not claimed

Anything about unequal saving fractions.
