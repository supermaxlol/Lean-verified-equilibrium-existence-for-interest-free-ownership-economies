# Stage 755 — MedianStrategyProof: the median retention vote is strategy-proof

Status: PROVED

File: [`formal/MedianStrategyProof.lean`](../../formal/MedianStrategyProof.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

## Statement
712 sets the retention rate to the lowest weighted median `rmed w t` of reported ideal rates `t_k ∈ [0, 1]`.
- `rmed_strategyproof`: if household `i`'s preference `U` is single-peaked at its true ideal `t_i` (712's form), then
  for every report `r ∈ [0, 1]`, `U(rmed w (t with t_i := r)) ≤ U(rmed w t)`.
- `concave_strategyproof`: the same for values concave on `[0, 1]` and maximised at `t_i` (723/745's setting), via
  712's `sp_of_concave`.
So truth-telling is weakly dominant, and the 711/712 voted retention is the outcome of truthful voting.

## Proof
Let `m` be the truthful median and `m'` the median after `i` reports `r`. Write `Low(t, x)` for "at least half the
weight has ideal at or below `x`"; `rmed` is the least `x ∈ [0, 1]` with `Low(t, x)`.
- `m < t_i`: `i` is not counted in the lower set at `m`, so changing `i`'s report cannot remove anyone from it;
  `Low(t', m)` holds and `m' ≤ m < t_i`. Single-peaked: `U(m') ≤ U(m)`.
- `m > t_i`: the lower set of `t'` at `m'` sits inside the lower set of `t` at `c = max(m', t_i)` (others unchanged,
  `t_i ≤ c`). So `Low(t, c)` holds and `m ≤ c`. `c = t_i` would give `m ≤ t_i`, so `c = m'` and `m ≤ m'`. Then
  `t_i < m ≤ m'` and `U(m') ≤ U(m)`.
- `m = t_i`: `i` already gets its peak.

## Not claimed / OPEN
- Coalitional manipulation (groups misreporting together). For the median rule with single-peaked preferences this
  is known to be group strategy-proof as well (Moulin 1980), but it is not formalised here.
- Strict incentives (weak dominance only).
- Single-peakedness beyond 745's setting (CRRA, one-period affine payouts): 757.
- 754b's reserve loop needs retention `> 0`; `rmed` can be 0 if half the weight wants zero retention. Using
  `rmed` there needs ideals bounded away from 0 (or the floor `max(ε, rmed)`, which is still strategy-proof since
  it is a monotone transform of the median, but that is not formalised).

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/MedianStrategyProof.lean`;
added `MedianStrategyProof.rmed_strategyproof_witness` (two voters
`Fin 2`, weights `![1,1]`, ideals `![0,1]`, voter 0 with single-peaked
`U a = -|a|` reporting `1`; `rmed_strategyproof` applied by name) and
`MedianStrategyProof.rmed_strategyproof_without_single_peaked_NEGATIVE`
(same model with `U a = a`, dropping the named hypothesis `hsp`;
truthful median `≤ 0`, median after the report `≥ 1`, so misreporting
strictly gains), each with a qualified `#print axioms`. Note label
PROVED aligns with the module header (Status: PROVED); no mismatch.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
