# Stage 618 — LetacGeneral

Status: PARTIAL (aligned to the `formal/LetacGeneral.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/LetacGeneral.lean`](../../formal/LetacGeneral.lean). Axiom audits: 6 qualified `#print axioms` (`LetacGeneral.Zlim_fixed`, `LetacGeneral.stationary`, `LetacGeneral.unique`, `LetacGeneral.converge`, `LetacGeneral.converge_witness`, `LetacGeneral.converge_close_drop_NEGATIVE`); `evidence/axioms/LetacGeneral.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

General Letac principle for an i.i.d. random map `T : A → Y → Y` on a complete metric space `Y`.
Hypotheses (`Contracting T K C κ`): `K` closed, each `T a` maps `K` into `K` and is continuous on `K`,
`0 ≤ κ < 1`, and backward compositions satisfy `dist(Zb n ω x, Zb n ω y) ≤ C κⁿ` for `x, y ∈ K`.

Results:
- `Zb_cauchy`, `Zlim`, `Zlim_indep`: backward compositions converge to a limit that does not depend on the start in `K`.
- `stationary`: the law of the limit is stationary.
- `unique`: it is the only stationary law carried by `K`.
- `converge`: the forward chain converges in law to it from every start in `K`.

Stages 613–615 are the special case `T a x = next x (g a) (e a)`. Stage 619 uses the general form.

Limits (actual): everything is conditional on `Contracting T K C κ` — `K` closed and invariant, each `T a` continuous on `K`, and the uniform geometric merging bound `close` on every path with `κ < 1` — plus joint measurability `Measurable (Ψ T)` and i.i.d. states of law `ν`. `unique` is uniqueness only among stationary laws carried by `K`; `converge` is convergence in law from starts in `K`, tested against bounded continuous nonnegative functions (`f : Y →ᵇ ℝ≥0`) via Lebesgue integrals, with no rate. Whether a given economic map satisfies `Contracting` is not discharged in this stage (stage 619 does it for the bounded-gaps window map).

## Witness and NEGATIVE

`converge_witness`: one state (`Fin 1`, Dirac law), `Y = ℝ`, `K = Set.Icc 0 1`, `C = 1`, `κ = 1/2`, halving map `witnessMap a y = y / 2` (`witnessMap_contracting`, since `Zb witnessMap n ω x = x / 2^n`); `converge` applied by name from start `1`, reference start `0`. `converge_close_drop_NEGATIVE`: same `K`, `C`, `κ`, law and starts, but identity map `negativeMap a y = y`; `closed`, `maps`, `cont`, `κ0`, `κ1`, measurability and start memberships retained, the `close` field dropped (starts `0`, `1` still at distance `1 > 1/2` at `n = 1`), and convergence in law fails for `witnessF y = min |y| 1` (integral stays `1`, backward-limit law gives `0`).
