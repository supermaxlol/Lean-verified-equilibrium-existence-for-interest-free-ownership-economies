# Stage 616 — IntermittentForgetting

Status: PARTIAL

File: [`formal/IntermittentForgetting.lean`](../../formal/IntermittentForgetting.lean). Axiom audits: 6 qualified `#print axioms` (`IntermittentForgetting.block`, `IntermittentForgetting.bridge`, `IntermittentForgetting.forget_block`, `IntermittentForgetting.forget_iter`, `IntermittentForgetting.forget_iter_witness`, `IntermittentForgetting.forget_iter_hwin_drop_NEGATIVE`); `evidence/axioms/IntermittentForgetting.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `forget_iter` assumes a reference path `yy` above a floor `φ > 0` at every date, returns `gmin ≤ g ≤ G` with `gmin > 0`, contributions `e ≥ 0` with at least `ε > 0` from every household in every `D`-window (`hwin`), both paths following `next`, and an initial ratio bound `Rb (x 0) (yy 0) R`. It is a pathwise ratio bound, not by itself a stationary-law or convergence statement; the i.i.d.-window consequence above is on paper in this stage (stage 619 formalises the bounded-gaps window chain). Unbounded gaps between contributions remain OPEN.

## Witness and NEGATIVE

`forget_iter_witness`: two households, `g = 1`, `x = yy = ![1/2, 1/2]`, `e = 1`, `φ = 1/2`, `gmin = G = ε = 1`, `D = 1`, `R = 3`; `forget_iter` applied by name gives ratio bound `1 + (3/5)^n * (3 - 1)` after `n` windows. `forget_iter_hwin_drop_NEGATIVE`: same returns, reference path, floor and bounds, but `x = ![3/4, 1/4]` and `e = 0`; every other hypothesis is retained, `hwin` is dropped, and the conclusion fails after one window (ratio of ratios `3 > 11/5`).
