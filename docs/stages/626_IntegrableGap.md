# Stage 626 — IntegrableGap

Status: PARTIAL

File: [`formal/IntegrableGap.lean`](../../formal/IntegrableGap.lean`). Axiom audits: 6 qualified `#print axioms` (`IntegrableGap.maximal'`, `IntegrableGap.drift`, `IntegrableGap.shares_drift`, `IntegrableGap.shares_ergodic_int`, `IntegrableGap.shares_ergodic_int_witness`, `IntegrableGap.shares_ergodic_int_hneg_drop_NEGATIVE`); `evidence/axioms/IntegrableGap.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `drift` assumes a finite measure, measure-preserving `T`, measurable integrable `φ`, and `hneg` — negative integral on every invariant measurable event of positive measure; `shares_drift`/`shares_ergodic_int` additionally assume `G > 0`, measurability and integrability of the log-return gap, nonnegative contributions with `k` contributing `0`, and a positive start (the ergodic form replaces `hneg` by ergodicity plus a negative overall gap integral). The conclusion is the a.s. drift/ratio-to-`0` only; no rate, no two-sided average convergence, and no conclusion when the gap integral is nonnegative.

## Witness and NEGATIVE

`shares_ergodic_int_witness`: one-point space, `T = id` (ergodic), households starting at `![1/2, 1/2]`, no contributions, returns `G = ![2, 1]`; `shares_ergodic_int` applied by name gives `x n 1 / x n 0 → 0` a.s. `shares_ergodic_int_hneg_drop_NEGATIVE`: same model with returns equalised at `![1, 1]`; all other hypotheses retained, `hneg` dropped (gap integral `log 1 - log 1 = 0`), and the ratio is constantly `1`, so the conclusion fails.
