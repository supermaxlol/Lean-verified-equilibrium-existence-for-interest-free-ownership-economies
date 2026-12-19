# Stage 644 — BeliefLink

Status: PARTIAL

Scope check: Says 528's market is no longer an assumption, yet equilibrium optima and clearing are assumed. The claims below are limited to what the Lean states.


File: [`formal/BeliefLink.lean`](../../formal/BeliefLink.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 4 linter warnings, not errors).

**Closes:** two items, under spanning.
- Stage 528: "the log-utility portfolio rule is taken as the model here, not derived from stage 522's economy, and linking the two is open."
- Stage 536: "that stage 522's prices have this form remains OPEN."

## Setting

- Households buy firm shares `v h` at prices `q`, for any payoff matrix `R s j`.
- Each household has log utility and beliefs `π h` (positive, summing to one).
- Each spends its savings `S h > 0` and is at an interior optimum (stage 643's `Optimum`; a short-sale ban is allowed when holdings are positive).
- Payoffs clear: `∑_h pay(v h) s = Rt s · ∑ S`.
  - If share markets clear against a supply `X0`, then `Rt s = pay R X0 s / ∑ S`.

## Results

1. **`log_price`** (no spanning needed): `q j = ∑_s (S_h π_h(s) / c_h(s)) R s j`. So each household follows the log rule `c = Sπ/p_h` at its own state prices `p_h`. The proof uses stage 643's first-order condition; for log utility the multiplier is exactly `1/S_h`.
2. **`span_inj`:** with spanning, state prices representing `q` are unique (sum-of-squares argument).
3. **`common`:** so with spanning, all households have the same state prices.
4. **`wealth_eq`:** every household's payoff equals stage 528's `W Rt S π h s`.
5. **`price_eq`:** the common state prices are exactly `P s / Rt s`.

## Consequence

Under spanning, stage 528's market is the equilibrium outcome of the firm-share economy with log households. It is no longer an assumption. This carries over to everything built on 528: its exact growth results, 535's expected selection, and 545's almost-sure selection.

## Not claimed

- **Without spanning:** (1) still holds household by household, but state prices can differ across households and 528's formula can fail.
- **Equilibrium existence:** not proved here; it is assumed.
