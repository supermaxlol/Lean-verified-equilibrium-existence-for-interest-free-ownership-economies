# Stage 624 — BirkhoffBounded

Status: PARTIAL

File: [`formal/BirkhoffBounded.lean`](../../formal/BirkhoffBounded.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 9 linter warnings, not errors).

Birkhoff's pointwise ergodic theorem for bounded measurable functions (not in Mathlib), and its use for shares.

- `maximal` (Garsia): with M n = max_{k≤n} S k, ∫_{M n > 0} φ ≥ 0.
- `bdd_above_ae`: if a > ∫φ, Birkhoff sums of φ − a are bounded above a.s. (unbounded set is invariant; ergodicity
  gives measure 0 or 1; measure 1 contradicts the maximal lemma via monotone convergence).
- `birkhoff`: S n / n → ∫φ a.s., for T measure-preserving and ergodic, φ bounded measurable.
- `shares_ergodic`: stationary ergodic returns g_t = G(T^t ω) in [gmin, Gmax], gmin > 0: a household that never
  contributes and has lower expected log return than h is driven out (x_n k / x_n h → 0) a.s., whatever the others
  contribute. Discharges stage 623's law-of-large-numbers hypothesis.

Not covered: unbounded integrable functions; non-ergodic stationary returns (the limit is then the conditional
expectation on invariant sets; not proved).

## Witness and NEGATIVE

Witness: `shares_ergodic_witness` (added in this round; none was
present). Two households starting at `![1/2, 1/2]`, no contributions, the
one-point probability space with `T = id` (measure-preserving and
ergodic, checked in the proof) and returns `![2, 1]`; `shares_ergodic`
is applied by name and almost surely `x n 1 / x n 0` tends to `0`.

NEGATIVE: `shares_ergodic_hgap_drop_NEGATIVE` (added in this round). The
same households, start, zero contributions and one-point ergodic
environment with both return factors equal to `1`, dropping the named
hypothesis `hgap` (`log 1 = log 1`); `hT`, `herg`, `hG`, `hgmin`, `hGb`,
`hE`, `hx0` and `hek` are retained. The conclusion fails: the ratio is
constantly `1`, not tending to `0`.

Limits: the witness space is a single point, so it does not probe
genuine ergodicity, the maximal lemma or `birkhoff` for non-constant
functions; the NEGATIVE drops `hgap` by equalising returns, not by
reversing the gap, and does not test dropping ergodicity (stage 625).
The label above is corrected from PROVED to PARTIAL to match the file
header (unbounded integrable functions are not covered). The audit count
above is the actual 5 `#print axioms` declarations (3 before this round,
plus the two added here).
