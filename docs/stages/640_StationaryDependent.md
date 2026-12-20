# Stage 640 — StationaryDependent

Status: PARTIAL (aligned to the `formal/StationaryDependent.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/StationaryDependent.lean`](../../formal/StationaryDependent.lean). Axiom audits: 6 qualified `#print axioms` (`StationaryDependent.X_step`, `StationaryDependent.forward_tendsto`, `StationaryDependent.unique`, `StationaryDependent.law_shift`, `StationaryDependent.unique_witness`, `StationaryDependent.unique_hYφ_drop_NEGATIVE`); `evidence/axioms/StationaryDependent.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Setting.** Every household contributes ≥ ε; states form a two-sided sequence ω : ℤ → A with ANY dependence. X ω t = Zlim(past ω t), where past ω t lists the states before t (612's backward limit).
**Claims.** (i) `X_step`: X solves the share dynamics for all t ∈ ℤ, above the floor ε/D, as a function of the past. (ii) `forward_close`/`forward_tendsto`: every forward path from shares above the floor satisfies |x_n − X_n| ≤ θ̄ⁿ(1/φ² − 1) on every path (611 `forget`). (iii) `unique`: any two-sided solution above the floor equals X (612 `Z_close`). (iv) `law_shift`: if the law of ω is shift invariant, so is the law of the process X.
**Result.** For stationary dependent returns there is exactly one stationary share process among contributors, and every start converges to it geometrically, path by path. Closes the stationary-law item left open by 611/612/638. Not claimed: a closed form for the law.

**Note:** stage 622 `EnvStationary` already gives the a.s./in-law version via windows; this stage is the pathwise special case with contributions in every period.

Limits (actual): the stage assumes `Bounds g e G ε D` — every household contributes at least `ε > 0` in every state, returns in `[0, G]`, per-state totals at most `D` — and starts/solutions above the floor `ε/D` summing to one (`hxφ`, `hx1`, `hYφ`, `hY1`, `hYs`). `law_shift` additionally takes measurability of the shift and of `X` and shift-invariance of the state law as hypotheses (`hT`, `hXm`, `hinv`); no explicit formula for the stationary law is claimed.

## Witness and NEGATIVE

`unique_witness`: two households, one state, `g = e = 1`, `G = ε = 1`, `D = 4`, start `![1/2, 1/2]`; the constant process `1/2` is a two-sided solution above the floor, and `unique` applied by name identifies it with `X`. `unique_hYφ_drop_NEGATIVE`: same bounds, start and state sequence with the two-sided solution `witnessY` (deviation `(1/3)^t` from `1/2`); `hb`, `hxφ`, `hx1`, `hY1`, `hYs` retained, `hYφ` dropped (`witnessY 0 1 = -1/2 < 1/4`), and `witnessY ≠ X`. The witness is a single-state model: it does not exhibit genuinely dependent states or the law-shift conclusion.
