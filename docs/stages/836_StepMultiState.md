# Stage 836 — StepMultiState (uniqueness of the foreseen-surplus step with several states and increasing returns)

Status: PROVED

File: [`formal/StepMultiState.lean`](../../formal/StepMultiState.lean) (8 theorems; imports ForeseenSurplus, StepSlope). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

785 proved that the one-state step is unique when `Σ_h k_h/(1+γ_h) < 1`, and that the bound is sharp. With several
states the optimal saving has no closed form.

## Proved

**`V_eq`, `isOpt_of_V`.** 654's value equals `W(x) + const` with `W(x) = log(y − x) + γ Σ_t π_t log(x + r_t)` and
`r_t = c_t/a_t`, so the optimum depends on the ratios only.

**`tang`.** `W(z) − W(w) ≤ (z − w) φ(w)` with `φ(w) = γ Σ_t π_t/(w + r_t) − 1/(y − w)`. **`phi_above`,
`phi_below`**: at any point above an optimum `φ ≤ 0`; at any point below it `φ ≥ 0`.

**`shift`.** If every ratio falls by at most `e ≥ 0`, the optimal saving rises by at most `e`. The proof compares the
slopes at the two optima and uses neither a closed form nor a derivative of the optimum.

**`step_unique_multi`.** If each household's ratios fall at most at rate `k_h` in every state as the anticipated
aggregate rises (`r_ht(A) − r_ht(B) ≤ k_h (B − A)` for `A ≤ B`) and `Σ_h k_h < 1`, at most one anticipated aggregate
equals the aggregate saved. Ratios may fall, so returns to pooling may increase.

## Not claimed

- That `Σ_h k_h < 1` is the weakest condition for a given distribution of states. With one state the weaker
  `Σ_h k_h/(1+γ_h) < 1` suffices (785), and at equality uniqueness fails (785 `continuum`).
