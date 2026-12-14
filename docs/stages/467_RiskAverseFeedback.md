# Stage 467: risk aversion in the holdings-feedback dynamic

Status: PARTIAL

File: [`formal/RiskAverseFeedback.lean`](../../formal/RiskAverseFeedback.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
This is the pro-rata-to-holdings dynamic of stage 462 (`lam = 0`) with a mean-variance penalty `v ≥ 0` on payout risk. Household `i` contributes `θ x_i / (κ + v x_i²)`, and the contribution buys new holdings: `u_i' = u_i + θ x_i / (κ + v x_i²)`.

## Results
- `rstep_eq`: `u_i' = u_i (1 + θ / (N (κ + v x_i²)))`, where `N = Σ u_j`. The growth factor is smaller for larger holders whenever `v > 0`.
- `x_nonneg`, `x_le_one`, `rstep_pos`, `pos_iter`: shares stay in `[0, 1]` and holdings stay positive at every date.
- `ratio_eq_of_v_zero`: with `v = 0`, all holdings grow by the same factor, which recovers stage 462 (shares frozen).
- `ratio_step`: if `u_i ≤ u_j`, then `u_j'/u_i' ≤ u_j/u_i`. A larger holder's lead never widens.
- `order_step`, `order_iter`: if `v ≤ κ`, the ranking of holdings is preserved at every date.
- `ratio_antitone`: if `v ≤ κ`, the ratio of a larger to a smaller holding is non-increasing along the whole path.

## Reading
Risk aversion acts as an equalising force. Large holders bear more payout risk per unit, so they contribute less relative to their holdings, and the share gap cannot grow. Under risk neutrality (stage 462) initial inequality is permanent. Under risk aversion it is at least non-increasing.

## Open
- Strict decrease of the ratio, and its limit (does it reach equality?).
- `v > κ`, where the ranking of holdings could reverse.
- Risk aversion combined with `lam > 0` mixed payouts.
