# Stage 836 — StepMultiState (uniqueness of the foreseen-surplus step with several states and increasing returns)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/StepMultiState.lean`](../../formal/StepMultiState.lean) (10 theorems; imports ForeseenSurplus, StepSlope). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness836` module, so an in-file pair was added. `step_unique_multi_witness` applies `step_unique_multi` by name at two households and two states with `γ = 0`, `π = 0`, `r = 1`, `y = 2`, `k = 1 / 4` and optimal saving `σ = 0`. `step_unique_multi_NEGATIVE` keeps those primitives but takes `σ h A = A / 2`, dropping the single named hypothesis `hσ` (optimality of `σ`); both `A = 0` and `B = 1` then equal the aggregate saved, so uniqueness fails.
