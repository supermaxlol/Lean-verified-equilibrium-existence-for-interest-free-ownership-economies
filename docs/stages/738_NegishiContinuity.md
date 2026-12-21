# 738 NegishiContinuity — continuity of the spending shares in the Negishi weights (D1, 737's hypothesis)

Status: PROVED

File: [`formal/NegishiContinuity.lean`](../../formal/NegishiContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 10 linter warnings, not errors).

737 proved Negishi weights exist (Brouwer, harfe/fixed-point-theorems-lean4) given that each spending share
Φ_h(w) at the weighted planner optimum is continuous in the weights. 738 derives that continuity from theorems
already in the program; nothing new is assumed:

- (i) `argmax_image_continuous`: closed graph of the argmax = 257 `MaximumTheorem.argmax_closedGraph` (fixed compact
  choice set, so lower hemicontinuity is trivial); the projection along the compact choice set is a proper map
  (Mathlib `IsProperMap.prodMap`); continuity = 651 `EquilibriumContinuity.cont_of_unique`.
- (ii) `wealth_unique`: all maximisers of Σ_h w_h Σ_s π_h(s) log(W_h(s)+y_h) − costs over 490's feasible set share one
  wealth profile (strict concavity of log + convex quadratic costs; the 386 `planner_unique` argument for this planner).
  Needs w_h, π_h(s), y_h > 0.
- (iii) `negishi_shares_continuous`: a maximiser exists for every positive weight profile (257 `argmax_nonempty`,
  490 feasible set compact), and the wealth profile and every Φ_h(w) = Σ_s π_h(s) W_h(s)/(W_h(s)+y_h) are continuous.

With y_h > 0 the log is finite at zero wealth, so no wealth floor is needed (unlike 490/724).

- (iv) `planner_vi_y`: the y-planner's variational inequality, Σ_j Σ_h (resvY_h,j − marginal cost_j)(v_hj − u_hj) ≤ 0
  for every feasible v, i.e. the planner's first-order conditions are the households' first-order conditions at the
  income-adjusted reservation prices `resvY` (728). Same proof as 490 `planner_vi`, with log(W + y).

Still OPEN for full D1: the price step (490 `column`/`sel_exists` analogue: one price per asset equal to resvY wherever
the holding is positive), the positive lower bound phimin on Φ_h over the weight box (needs planner wealth bounded away
from zero, a 724-type floor; Φ_h ≤ 1 is immediate), and wiring (iii) into 737 `weights_exist`.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 742, 747, 748, 749: price step and full D1.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label: PROVED, as in this note (the file header defers to the note for the label; no mismatch, no label change).
`negishi_shares_continuous_witness` applies `negishi_shares_continuous` by name to one household/state/asset (all `Unit`), `θ = 1`, `K = 0`, `c = 0`, `π = 1`, `R = 1`, `y = 1`: a maximiser selection for every positive weight profile with continuous wealth profile and spending shares.
`argmax_image_without_unique_NEGATIVE` drops the named hypothesis `huniq` in `argmax_image_continuous`, with constant objective `F = 0`, `B = Icc 0 1`, `g = id`, selection `sel p = if p ≤ 0 then 0 else 1` (every `sel p` proved a maximiser; continuity of `F`/`g` and closedness/compactness of `B` retained in the model); `g ∘ sel` is discontinuous at `0`.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
