# Stage 625 — BirkhoffNonErgodic

Status: PROVED

File: [`formal/BirkhoffNonErgodic.lean`](../../formal/BirkhoffNonErgodic.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

Stationary returns without ergodicity (T only measure-preserving on a finite measure).

- `D_null`: for a < b, the invariant set where sums of φ − b and of a − φ are both unbounded above is null
  (Garsia's lemma from 624, now stated for finite measures, applied on the restricted measure).
- `converges`: S n / n converges a.s. for bounded measurable φ, no ergodicity; the limit is `lim φ` (a limsup).
- `lim_T_eq`: the limit is invariant along convergent orbits. `integral_lim`: ∫ lim φ = ∫ φ for every invariant
  finite measure (dominated convergence).
- `shares_nonergodic`: if the expected log-return gap of a non-contributor k against h is negative on every
  invariant event of positive measure, k is driven out a.s.
- `shares_pos_prob`: if only the overall expected gap is negative, k is driven out with positive probability.

Also changed: 624's general section now assumes a finite measure (probability only where ergodicity is used).
Not covered: unbounded log returns.
