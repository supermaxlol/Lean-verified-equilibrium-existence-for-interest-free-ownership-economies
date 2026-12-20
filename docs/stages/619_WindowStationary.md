# Stage 619 — WindowStationary

Status: PARTIAL (aligned to the `formal/WindowStationary.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/WindowStationary.lean`](../../formal/WindowStationary.lean). Axiom audits: 7 qualified `#print axioms` (`WindowStationary.window_contract`, `WindowStationary.contracting`, `WindowStationary.stationary`, `WindowStationary.unique`, `WindowStationary.converge`, `WindowStationary.converge_witness`, `WindowStationary.converge_hwin_drop_NEGATIVE`); `evidence/axioms/WindowStationary.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first five, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

This closes the bounded-gaps case for intermittent contributions, under the hypotheses below. **Unbounded gaps remain OPEN.**

Limits (actual): `stationary`/`unique`/`converge` assume `WBounds gW eW D gmin G ε Dt` (in particular every household contributes at least `ε > 0` in some period of every `D`-window, `hwin`; returns `gmin ≤ g ≤ G`, `∑g + ∑e ≤ Dt`), `Nonempty B`, i.i.d. windows of law `ν`, and joint measurability `hΦ` of the one-period map in `(window, shares)`. Starts and reference start must lie in `K = Kset (φK gmin ε Dt D)`; `unique` is uniqueness among stationary laws carried by `K`; `converge` tests bounded continuous nonnegative functions only, with no rate. Windows are i.i.d. as units — dependence inside a window is allowed, dependence across windows is not covered. Unbounded contribution gaps remain OPEN.

## Witness and NEGATIVE

`converge_witness`: two households, one window type (`Fin 1`, Dirac law), `D = 1`, `gW = eW = 1`, `gmin = G = ε = 1`, `Dt = 4` (so `φK 1 1 4 1 = 1/16`), reference start and start `fun _ => 1/2`; `converge` applied by name. `converge_hwin_drop_NEGATIVE`: same returns and bounds but `eW = 0`; the other `WBounds` fields, joint measurability and both `Kset` memberships retained, `hwin` dropped, and convergence fails from `![3/4, 1/4]` for the first-share test function `witnessF` (window map is the identity on share vectors, integral stays `3/4` against backward-limit value `1/2`).
