# Stage 616 — IntermittentForgetting

Status: PARTIAL

File: [`formal/IntermittentForgetting.lean`](../../formal/IntermittentForgetting.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 13 linter warnings, not errors).

It imports 610, 611.

Open item addressed: households that contribute only some of the time. Stage 610 gave them a share floor; this stage
shows the shares still forget their start.

Argument. In rescaled coordinates w_t = S_t · (x_t/y_t) (`bridge`), one period is w' = C + Θ(w − C), with
C = Σ y_h w_h the y-weighted average of the ratios. A household that does not contribute has Θ = 1 and keeps its
ratio. A contributor has Θ ≤ θ̄ = G/(G+ε). So:
- the range [m, M] of ratios never widens (`upper_inv`, `lower_inv`);
- with weights y_h ≥ φ, the average sits at least φ(M − w_D k) below the top in every period of the window
  (`avg_le_final`);
- once a household has contributed, it stays a(M − w_D k) below the top, a = (1 − θ̄)φ (`upper_gap`; `lower_gap`
  by negation);
- adding the two gaps: (1 + a)(w_D i − w_D k) ≤ (1 − a)(M − m) (`block`).

For share paths (`forget_block`, `forget_iter`): returns g ∈ [g_min, G] with g_min > 0, contributions e ≥ 0, each
household contributes at least ε in every D-period window, and the reference path has a share floor φ (stage 610 gives
one after K periods). Then every ratio of ratios is at most 1 + κⁿ(R − 1) after n windows, κ = (1 − a)/(1 + a) < 1.
This holds on every path, for any return process.

Consequence (on paper): with i.i.d. states, 612–615 apply to D-period windows, giving a unique stationary law for
the window chain. Not in Lean. Unbounded gaps remain OPEN.
