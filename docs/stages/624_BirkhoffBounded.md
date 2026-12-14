# Stage 624 — BirkhoffBounded

Status: PROVED

File: [`formal/BirkhoffBounded.lean`](../../formal/BirkhoffBounded.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 9 linter warnings, not errors).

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
