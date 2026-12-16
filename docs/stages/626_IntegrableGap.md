# Stage 626 — IntegrableGap

Status: PROVED

File: [`formal/IntegrableGap.lean`](../../formal/IntegrableGap.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 7 linter warnings, not errors).

Unbounded log returns. Driving a non-contributor out needs only a one-sided drift of its cumulative log-return gap
to −∞, which follows from Garsia's maximal lemma for integrable functions.

- `maximal'`: Garsia's lemma for integrable φ on a finite invariant measure.
- `Unb_invariant'`: invariance of the unbounded-sums set, no bound on φ.
- `drift`: if ∫_A φ < 0 on every invariant event A of positive measure, S_n φ → −∞ a.s. (no ergodicity, no bound).
- `drift_ergodic`: ergodic case, ∫φ < 0 suffices.
- `shares_drift` / `shares_ergodic_int`: returns G > 0 with integrable log-return gap log G k − log G h; a
  non-contributor with negative expected gap (on every invariant event; or overall, if ergodic) is driven out a.s.

Supersedes the boundedness assumption of 624 (iv) and 625 (iv) for the share results; 624–625 still give the
two-sided convergence of averages, which needs bounded φ as drafted.
