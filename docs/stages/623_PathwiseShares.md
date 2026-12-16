# Stage 623 — PathwiseShares

Status: PROVED

File: [`formal/PathwiseShares.lean`](../../formal/PathwiseShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

Who is driven out, on every path, for ANY return and contribution process (dependent, non-stationary, adversarial).
Shares follow stage 531 from a start with all shares positive; g t h > 0, e t h ≥ 0.

- `pos`, `sum_one`: shares stay positive and sum to one.
- `ratio_bound`: a non-contributor k has x_n k / x_n h ≤ (x_0 k / x_0 h) · ∏_{t<n} g_t k / g_t h, against any h.
- `ratio_zero`: if the cumulative log-return gap Σ_{t<n} (log g_t k − log g_t h) → −∞, then x_n k / x_n h → 0,
  whatever h and the others contribute.
- `gap_of_avg`: the gap → −∞ whenever average log returns converge with ℓ k < ℓ h.
- `share_one`: if all others never contribute and each falls behind h, then x_n h → 1.
- `ratio_zero_ae`: almost-sure version for any return process obeying a law of large numbers for log returns.

Extends 605/607 beyond i.i.d. returns. For stationary ergodic returns the law of large numbers is Birkhoff's
pointwise ergodic theorem, which is not in Mathlib and is NOT proved here: that case is a hypothesis.
