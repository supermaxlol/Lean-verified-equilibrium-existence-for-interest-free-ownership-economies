# Stage 623 — PathwiseShares

Status: PARTIAL

File: [`formal/PathwiseShares.lean`](../../formal/PathwiseShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 3 linter warnings, not errors).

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

## Witness and NEGATIVE

Witness: `ratio_zero_witness` (added in this round; none was present).
Two households starting at `![1/2, 1/2]`, no contributions, returns
`![2, 1]` every period, so the cumulative log-return gap of household `1`
against household `0` is `-n * log 2`; `ratio_zero` is applied by name
and `x n 1 / x n 0` tends to `0`.

NEGATIVE: `ratio_zero_hgap_drop_NEGATIVE` (added in this round). The same
households, start and zero contributions with both return factors equal
to `1`, dropping the named hypothesis `hgap` (the cumulative gap is
constantly `0`); `hx0`, `hg`, `he` and `hek` are retained. The
conclusion fails: the ratio is constantly `1`, not tending to `0`.

Limits: the witness returns are constant in time, so it does not probe
dependent or adversarial return processes, `share_one` or
`ratio_zero_ae`; the NEGATIVE drops `hgap` by equalising returns, not by
reversing the gap. The label above is corrected from PROVED to PARTIAL
to match the file header (the Birkhoff law-of-large-numbers case is a
hypothesis here, discharged only in stage 624). The audit count above is
the actual 5 `#print axioms` declarations (3 before this round, plus the
two added here).
