# Stage 611 — ShareForgetting

Status: PROVED

File: [`formal/ShareForgetting.lean`](../../formal/ShareForgetting.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 3 linter warnings, not errors).

It imports stage 608.

Setting: every household contributes at least `ε > 0` in every period, and returns satisfy `g ≤ G`. Write `R` for
the largest ratio of ratios `(x_i/y_i)/(x_j/y_j)` between two share vectors, and `θ̄ = G/(G + ε) < 1`.

* `B_le`: stage 608's one-step bound satisfies `B − 1 ≤ θ̄ (M/m − 1)`. So `R' − 1 ≤ θ̄ (R − 1)`, a uniform
  linear contraction. Unlike the paper argument in 608, it needs no share floor and no compactness. The key identity
  is `(1 + θ(qm − 1)) − (1 + θ(q − 1))(1 − θ(1 − m)) = −(1 − θ)θ(1 − m)(q − 1) ≤ 0`, where `q = M/m`.
* `step`, `forget`: if two share paths are driven by the same returns and contributions, then
  `R_n − 1 ≤ θ̄^n (R_0 − 1)`.
* `close`: `|x_n h − y_n h| ≤ θ̄^n (R_0 − 1)` for every household.

This holds on every path, for returns with any dependence or chosen by an adversary, so i.i.d. returns are not
needed for forgetting. This partly answers "returns that are not i.i.d.": the initial distribution of ownership is
forgotten geometrically whatever the return process.

Still OPEN in Lean: the stationary law. For i.i.d. returns, `close` is exactly the contraction hypothesis of the
classical theorem (Diaconis–Freedman 1999); the existence of a unique stationary law and convergence in law follow on
paper but are not formalized. With dependent returns, no stationary law is claimed.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 618, 620, 640: stationary law.
- Nothing in this note stays OPEN.
