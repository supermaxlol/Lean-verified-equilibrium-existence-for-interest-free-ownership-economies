# Stage 722 — KellyClosed

Status: PROVED

File: [`formal/KellyClosed.lean`](../../formal/KellyClosed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 14 linter warnings, not errors).

B3 part 1: closed graph of the period equilibrium once prices and wealth are floored.

## Results
1. `foc_iff`: given `u ≥ 0` and `resv ≤ q`, `0 < u j → resv j = q j` ⇔ `u j (q j − resv j) = 0`.
2. `resvE_eq`: with state wealth ≥ ε, `resv` equals `resvE` (divides by `max(W, ε)`, continuous everywhere).
3. `kelly_closed`: payoffs/beliefs/savings continuous in τ ⇒ `{(τ, q, u) : Kelly, q ≥ ε, W ≥ ε}` is closed.
4. `seleq_closed`: the same for the full period equilibrium `SelEq` (all households Kelly, markets clear).

## Not claimed / OPEN
- Uniform positive floors on equilibrium prices and state wealth for 507 setups (516's interior bound, on paper),
  and a compact range of equilibrium outcomes, in Lean. With these, 651 `cont_of_unique` applies with no extra
  hypotheses.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 724, 729: floors from primitives; continuity wiring.
- Nothing in this note stays OPEN.
