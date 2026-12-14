# Stage 628 — KnifeBounded (any bounded move law)

Status: PROVED

File: [`formal/KnifeBounded.lean`](../../formal/KnifeBounded.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

**Statement.** Let the one-period log ratios X_i be real, i.i.d. and bounded by c, with mean zero and P(X_0 ≠ 0) > 0. Their law is otherwise arbitrary. Then almost surely the walk S_n:
- exceeds every level infinitely often;
- falls below every level infinitely often;
- returns to [−c, c] infinitely often.

**What is new:** stages 592/594 assumed finitely many states; this stage removes that assumption.

**Proof:**
1. M_n = Σ_{i<n} X_{i+1} is a martingale for the natural filtration (Mathlib `condExp_natural_ae_eq_of_lt`).
2. Some η > 0 has P(|X_0| > η) > 0. By the second Borel–Cantelli lemma (Mathlib `measure_limsup_eq_one`), |X_{n+1}| > η infinitely often, almost surely. So M does not converge.
3. Mathlib's one-sided martingale bound for bounded increments: bounded above ⇔ convergent ⇔ bounded below. So M, and hence S = X_0 + M, is unbounded on both sides.
4. Stage 594's deterministic crossing lemma then gives the returns to [−c, c].

**Not claimed:**
- return to arbitrarily small windows for a general law (finitely many states: stage 627);
- unbounded moves (the general Chung–Fuchs theorem).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 629, 633: small windows; unbounded moves.
- Nothing in this note stays OPEN.
