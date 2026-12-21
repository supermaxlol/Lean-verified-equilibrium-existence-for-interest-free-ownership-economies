# Stage 625 — BirkhoffNonErgodic

Status: PARTIAL

File: [`formal/BirkhoffNonErgodic.lean`](../../formal/BirkhoffNonErgodic.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 5 linter warnings, not errors).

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

## Witness and NEGATIVE

Witness: `shares_nonergodic_witness` (added in this round; none was
present). Two households starting at `![1/2, 1/2]`, no contributions, the
one-point finite measure space with `T = id` (measure-preserving, no
ergodicity assumed) and returns `![2, 1]`, so on every invariant event of
positive measure the expected log-return gap is `-log 2` times its
measure; `shares_nonergodic` is applied by name and almost surely
`x n 1 / x n 0` tends to `0`.

NEGATIVE: `shares_nonergodic_hgap_drop_NEGATIVE` (added in this round).
The same households, start, zero contributions and one-point stationary
environment with both return factors equal to `1`, dropping the named
hypothesis `hgap` (on the invariant event `univ`, of measure `1`, the
expected gap is `0`, not negative); `hT`, `hG`, `hgmin`, `hGb`, `hE`,
`hx0` and `hek` are retained. The conclusion fails: the ratio is
constantly `1`, not tending to `0`.

Limits: the witness space is a single point, so it does not probe
genuinely non-ergodic stationary returns with several invariant
components, `converges`/`integral_lim` for non-constant functions, or
`shares_pos_prob`; the NEGATIVE drops `hgap` by equalising returns, not
by a gap that is negative overall but non-negative on one component.
The label above is corrected from PROVED to PARTIAL to match the file
header (unbounded log returns are not covered). The audit count above is
the actual 6 `#print axioms` declarations (4 before this round, plus the
two added here).
