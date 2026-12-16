# Stage 785 — StepSlope: step uniqueness without the monotone ratio

Status: PARTIAL

File: [`formal/StepSlope.lean`](../../formal/StepSlope.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 9 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

656/665 prove the foreseen-surplus step of 654 unique when the ratio `r(A) = c(A)/a(A)` does not fall. Under
increasing returns to pooling, `a` rises with `A`, so `r` can fall, and 665 left uniqueness open. This stage
settles the one-state case (no idiosyncratic risk) exactly.

## Results
- `sav_opt`, `sav_mem`, `f_eq_V`: with one state, 654's problem has the closed-form optimum
  `sav = max 0 ((γ y − c/a)/(1+γ))`.
- `savr_slope`: if the ratio falls at most at rate `k`, saving rises at most at rate `k/(1+γ)`.
- `step_unique`: if `Σ_h k_h/(1+γ_h) < 1`, the step is unique. The ratio may FALL (increasing returns) as long as
  it falls slowly enough. Setting `k_h = 0` recovers 656/665.
- `continuum` + `continuum_opt` + `a_strictMono` (NEGATIVE, sharp): take one household, γ=1, y=2, c=1 and
  `a(A) = 1/(2−2A)`, so returns are strictly increasing. Then EVERY `A ∈ (0,1)` is a self-confirming step. Here
  `k/(1+γ) = 1` exactly, so the bound in `step_unique` cannot be weakened to `≤ 1`.

## Item 9 status
- One-state case: CLOSED (sharp condition, with a counterexample at the boundary).
- Multi-state case with increasing returns: OPEN. It needs a bound on how the optimum moves with `a` and `c`
  state by state.
