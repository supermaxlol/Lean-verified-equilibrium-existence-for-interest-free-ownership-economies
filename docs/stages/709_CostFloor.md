# Stage 709 — CostFloor

Status: PROVED

File: [`formal/CostFloor.lean`](../../formal/CostFloor.lean). Axiom audits: 4 qualified `#print axioms` (`CostFloor.cap_floor`, `CostFloor.self_sustaining_cost`, `CostFloor.qX_le_witness`, `CostFloor.qX_le_hXK_drop_NEGATIVE`); `evidence/axioms/CostFloor.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

688's open item: the investment floor when EVERY project has positive unit cost. 688's note said this holds "only above a threshold"; that was too pessimistic. In equilibrium, savings must be spent on new units (`budget_sum`), so investment cannot stop while savings are positive.

## Results
1. `qX_le`: off capacity, q_j X_j ≤ c_j X_j + X_j²/θ_j.
2. `cap_floor`: ΣX ≥ min(ΣS/(2 cm), min(θ0 cm, K0)), with cm = highest unit cost.
3. `sav_step_cost`, `self_sustaining_cost`: if a(1 + μ/(2cm)) ≥ 1, aggregate savings never fall below min(ΣS_0, 2cm·min(θ0 cm, K0)) > 0, along every path.

## Correction to 688's note
The "threshold" caveat is removed: 688's floor holds for all savings levels without a costless project, with constants from the highest unit cost.

Limits (actual): `cap_floor` takes a supplied equilibrium `e : Eqm (eco Q) S q u` and supplied bounds `hcm`, `hθ0`, `hc`, `hθ`, `hK` on costs, supply slopes and capacities; `self_sustaining_cost` takes supplied `PrimC` data, saving bound `ha`/`hγ`, the growth condition `hab`, and a supplied step path `hstep`/`hpos`. Neither an equilibrium nor `PrimC`/path data is constructed in this file. The file header label is PROVED and this note already said PROVED.

## Witness and NEGATIVE

`qX_le_witness`: step (i) `qX_le` applied by name at `θ = 1`, `K = 10`, `c = 1`, `q = 3`, `X = 2`, where the off-capacity bound is tight (`3 * 2 = 1 * 2 + 2 ^ 2 / 1`). `qX_le_hXK_drop_NEGATIVE`: same `θ`, `c`, `q` with `K = 1`, so `X = 1`; `hθ`, `hX` retained, `hXK : X < K` dropped, and the bound fails (`3 > 1 + 1`). This witnesses step (i) only, not a concrete `Eqm`/`PrimC` instance for `cap_floor`/`self_sustaining_cost`.
