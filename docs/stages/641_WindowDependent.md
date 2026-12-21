# Stage 641 — WindowDependent

Status: PARTIAL

File: [`formal/WindowDependent.lean`](../../formal/WindowDependent.lean). Axiom audits: 9 qualified `#print axioms` (`WindowDependent.unique`, `WindowDependent.forward_tendsto`, `WindowDependent.law_shift`, `WindowDependent.window_unique`, `WindowDependent.unique_gap`, `WindowDependent.forward_gap`, `WindowDependent.law_shift_gap`, `WindowDependent.unique_witness`, `WindowDependent.unique_hYK_drop_NEGATIVE`); `evidence/axioms/WindowDependent.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first seven, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): the abstract results assume a stage-618 `Contracting` map and a starting point in `K`; the intermittent-contribution results assume the pathwise recurrence hypotheses (infinitely many good windows in the past, and in the future for `forward_gap`), whose almost-sure occurrence under a stationary ergodic law is not proved in this stage. No explicit formula for the stationary law is claimed, and stage 622 already covers dependent windows almost surely and in law.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `unique`. `unique_witness`: halving map `x ↦ x / 2` on `K = [-1, 1]` with `C = 2`, `κ = 1 / 2` (contraction checked in the proof, backward compositions `x / 2 ^ n`), single window type `Unit`; headline applied by name to the constant zero two-sided solution. `unique_hYK_drop_NEGATIVE`: same map, `K`, starting point and window sequence, `hc` and `hYs` retained, named hypothesis `hYK` dropped via `Y t = (1 / 2) ^ t`, which leaves `K` (`Y (-2) = 4`) and differs from `X` at `t = 0`. The model is one-dimensional with a trivial window type: it checks non-vacuity of the abstract `unique` and the necessity of `hYK`, and does not instantiate the window (`window_unique`), gap (`unique_gap`/`forward_gap`) or law (`law_shift`) results.
