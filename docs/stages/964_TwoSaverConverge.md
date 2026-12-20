# Stage 964: TwoSaverConverge (the two-saver share path reaches the unique split from any start)

Status: PROVED

File: [`formal/TwoSaverConverge.lean`](../../formal/TwoSaverConverge.lean) (5 audited declarations; imports Mathlib, `TwoSaverMonotone`, `TwoSaverUnique`). Not compiled in this backfill round; no CI verdict in evidence.

Two households save the fractions `κ₁, κ₂ > 0`. New issuance grows the share base by `γ > 0`, and
the part `1 - λ > 0` of it is shared equally.

* `limit_fixed`: if the share path converges, its limit is a fixed point of `g`.
* `converges`: from every starting share `x₀ ∈ [0, 1]`, the share path converges to the unique
  split `x*` of Stages 961 and 962.
* `converges_frugal`: if `κ₂ < κ₁`, the share of household 1 converges to a limit strictly
  between `1/2` and `1`.

The argument: `g` is increasing (Stage 963), so the path moves one way and stays in `[0, 1]`. A
bounded monotone path converges. Its limit is a fixed point by continuity, and the fixed point is
unique by Stage 962.

## Not claimed

A rate of convergence, and the case of three or more savers.

## Backfill audit

Witness: `converges_frugal_witness` applies `converges_frugal` by name
at `κ₁ = 1 / 2`, `κ₂ = 1 / 4`, `γ = 1`, `λ = 1 / 2`, starting share
one half. NEGATIVE: `converges_frugal_NEGATIVE` drops the named
hypothesis `hl1` (`λ < 1`) at the same parameters with `λ = 1`; a limit
strictly between one half and one would be a fixed point by
`limit_fixed`, which Stage 961's NEGATIVE rules out.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
