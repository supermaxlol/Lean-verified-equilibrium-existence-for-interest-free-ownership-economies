# Stage 630 — KnifeDichotomy

Status: PROVED

File: [`formal/KnifeDichotomy.lean`](../../formal/KnifeDichotomy.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

**Claim.** For i.i.d. real moves bounded by c with P(X ≠ 0) > 0: almost surely the walk returns within every δ > 0
infinitely often **if and only if** the mean is zero.

- `escape`: a nonzero mean gives |S_n| → ∞ a.s. (Mathlib `strong_law_ae`: S_n/n → m, so |S_n| > n|m|/2 eventually).
- `dichotomy`: "if" = stage 629 `ae_all_windows`; "only if" = `escape`.
