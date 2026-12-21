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

## Witness / NEGATIVE backfill (check-first, this round)

A sharpness NEGATIVE was already present (`continuum`,
`continuum_opt`), but no concrete witness applying `step_unique`
by name; added `StepSlope.step_unique_witness` (one household,
`γ = 1`, `y = 2`, ratio `r A = 1 - A/2` falling at rate
`k = 1/2`, so `k/(1+γ) = 1/4 < 1`: `A = 2/3` is a step and any
two steps coincide, by `step_unique` applied by name) and
`StepSlope.step_unique_without_slope_bound_NEGATIVE` (same
household with `r A = 2 - 2A`, `k = 2`, dropping the named
hypothesis `hK : ∑ h, k h / (1 + γ h) < 1` with the other
hypotheses retained; both `1/4` and `1/2` are steps, so
uniqueness fails — the `continuum` boundary stated for
`step_unique` itself), each with a qualified `#print axioms`.
**Label mismatch flagged:** this note said PARTIAL while the
module header carried no status label; the header has been
aligned to `Status: PARTIAL.` so header and note agree (the
multi-state case above stays OPEN). Honest status of this round:
the additions are **not compiled** (no local compile run) and
the new axiom audits are **not in evidence** until a compile/CI
verdict covers them; the compiled/audit evidence above is for
the pre-existing declarations.
