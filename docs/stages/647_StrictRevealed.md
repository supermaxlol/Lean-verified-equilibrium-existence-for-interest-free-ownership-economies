# Stage 647: StrictRevealed

Status: PARTIAL

File: [`formal/StrictRevealed.lean`](../../formal/StrictRevealed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 12 linter warnings, not errors).

**Question (Gap D):** Stage 637 rationalised each Debreu consumer `x_k(p) = w(p)(e_k − p_k p)` with a utility that is continuous, monotone and quasi-concave. Can that utility be made STRICTLY quasi-concave, so that each choice is unique?

**Construction:** Take a flattening `h` that is
- continuous and strictly convex,
- zero at 0 and positive everywhere else,
- of slope below one,
- and compatible with the trades (★): `∑_s q_s h(x_s(p) − x_s(q)) ≤ ε²(1 − q·p)` on `P`.

Then set

`U(y) = inf_{q∈P} [ −q_k + ψ(∑_s q_s φ(y_s − x_s(q))) ]`

where `φ(t) = t − h(t)` and `ψ` is the kink with slope `1/ε` for gains and `1/W` for losses.

**Results:**
- `U_trade`: `U(x(p)) = −p_k`.
- `rational_strict`: every other bundle in the budget is strictly worse, so the choice is unique.
- `strict_qc`: `U` is strictly quasi-concave. The infimum is attained on the compact set `P`, and the score is strictly concave.
- `strict_mono`: `U` is strictly monotone.
- `continuous`: `U` is continuous.

**Not claimed:** concave utilities. The concave Afriat route can fail for infinite data.

**Overlap:** This extends 637, which gives the weak (non-strict) version, and 372 (`ContinuousMantel`). It does not duplicate either.
