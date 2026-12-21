# Stage 940: TieConvergence (tied savers converge to equal ownership)

Status: PROVED

File: [`formal/TieConvergence.lean`](../../formal/TieConvergence.lean) (6 audited declarations; imports Mathlib, `TieEqualStep`). Backfill additions not compiled in this round; no CI verdict in evidence.

Take Stage 939's path: savers in `S` save the same fraction `q > 0`, others save nothing, then
issuance `(γ, λ)` with `0 ≤ γ`, `0 ≤ λ ≤ 1`. Start from any shares `s_0` with `Σ_{j ∈ S} s_{0,j} > 0`.
Write `a = 1 + λ γ`, `c = (1 - λ) γ / n`, `k = |S|`, and `ρ = a / (a + k c)`.

* `mass_pos`, `mass_val`: the savers' total stays positive, and from date one equals
  `M = (a + k c) / (1 + γ)`.
* `gap_decay`: for any two savers `i, j ∈ S` and every date `t`,
  `s_{t+1,i} - s_{t+1,j} = ρ^t (s_{1,i} - s_{1,j})`.
* `gap_vanishes`: if `S` is nonempty, `γ > 0` and `λ < 1`, then `ρ < 1` and the gap tends to zero.

So under a tie, with equal saving fractions, the equal part of issuance makes ownership among the
tied savers converge, geometrically, to equal shares. This is a convergence result from an
arbitrary start, for this class of paths.

## Not claimed

Unequal saving fractions among the tied savers; that equal fractions are
what the tied households choose.

## Backfill audit

Witness: `gap_vanishes_witness` applies `gap_vanishes` at two savers,
`γ = 1`, `λ = 0`, `q = 1 / 2`, starting shares `3 / 4` and `1 / 4`; the
gap tends to zero. NEGATIVE: `gap_vanishes_NEGATIVE` drops the named
hypothesis `hl1 : lam < 1` at the same numbers with `λ = 1`; by
`gap_decay` the gap stays `1 / 2` and does not tend to zero. No existing
statement changed. Label flag: the formal header carries no status label;
the note label PROVED is retained, not upgraded. Additions not compiled
in this round; no CI verdict in evidence.
