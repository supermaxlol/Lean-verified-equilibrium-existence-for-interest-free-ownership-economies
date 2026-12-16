# Stage 641 — WindowDependent

Status: PARTIAL

File: [`formal/WindowDependent.lean`](../../formal/WindowDependent.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 8 linter warnings, not errors).

**Relation to 622:** stage 622 `EnvStationary` already closed dependent windows a.s. and in law (Loynes–Brandt). This stage is its PATHWISE complement: every statement holds on each individual path, under explicit recurrence conditions on that path.

**Setting.** The windows form a two-sided sequence `ω : ℤ → A` and may have any dependence. Every argument is pathwise.

## (A) Abstract result, for any stage-618 `Contracting T K C κ`

Define `X ω t = Zlim T x₀ (past ω t)`, where `past ω t i = ω(t−1−i)`. Then:

- **`X_step`:** `X(t+1) = T(ω t)(X t)`.
- **`forward_dist`:** every forward path started in `K` is within `C κⁿ` of `X` at time `n`. This holds because a forward composition is a backward composition over `past ω n`.
- **`unique`:** every two-sided solution in `K` equals `X`.
- **`law_shift`:** if the law of `ω` is shift-invariant, so is the law of `X`.

## (B) Windows with a contribution floor in every window (stage 619)

`window_step`, `window_unique` and `window_forward` instantiate (A) through `WindowStationary.contracting`.

## (C) Intermittent contributions (stage 621's good windows `Gd`) with dependent windows

Assume the path has infinitely many good windows in the past. By `past_Ω₀`, this does not depend on the time `t` at which it is checked. Then:

- **`Xg_step`:** `Xg` solves the dynamics.
- **`unique_gap`:** `Xg` is the unique two-sided solution in the simplex. The proof uses 621's uniform `back_dist`.
- **`forward_gap`:** if good windows also recur in the future, every forward path from the simplex converges to `Xg`.
- **`law_shift_gap`:** if the windows are stationary, so is `Xg`.

**Probabilistic input.** For a stationary ergodic window law with P(good) > 0, good windows recur infinitely often almost surely in both directions (Birkhoff, stage 635). This step is on paper only; the Lean draft takes the recurrence conditions as hypotheses.

**Not claimed:** an explicit formula for the law.
