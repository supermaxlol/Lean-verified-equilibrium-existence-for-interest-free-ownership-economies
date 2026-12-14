# Stage 619 — WindowStationary

Status: PROVED

File: [`formal/WindowStationary.lean`](../../formal/WindowStationary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 13 linter warnings, not errors).

Setting: periods are grouped into windows of length `D`. Windows are i.i.d. with any law `ν`. Inside a window,
periods may be dependent and households may skip contributions. Every household contributes at least `ε > 0`
in some period of every window. Returns satisfy `gmin ≤ g ≤ G`, contributions `e ≥ 0`, and `∑g + ∑e ≤ Dt`.

Results:
- (i) `run_decay` / `run_contrib`: within a period a share falls by at most the factor `c = gmin/Dt`, and a
  contribution lifts it to at least `ε/Dt`. Both reuse stage 610 (`step_lower`, `contrib_floor`).
- (ii) `maps_Sx`: after one window, every share vector lies in `K = {x ≥ φK, ∑x = 1}`, where `φK = (ε/Dt) cᴰ`.
- (iii) `window_contract`: for starts in `K`, one window maps the ratio bound `R` to `1 + κ(R − 1)`, with
  `κ = (1 − a)/(1 + a)` and `a = (1 − G/(G+ε)) φK cᴰ`. The proof applies stage 616 `forget_block` to the
  window repeated periodically.
- (iv) `contracting`: stage 618's hypotheses hold, with `C = 1/φK² − 1`.
- (v) `stationary`, `unique`, `converge`: the window chain has a unique stationary law carried by `K`, and
  converges to it in law.

This closes the bounded-gaps case for intermittent contributions. **Unbounded gaps remain OPEN.**
