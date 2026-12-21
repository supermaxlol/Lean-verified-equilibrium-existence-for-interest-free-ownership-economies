# Stage 664: positive saving with the surplus foreseen (sharpens stage 655)

Status: PARTIAL (aligned to the `formal/SavingPositive.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/SavingPositive.lean`](../../formal/SavingPositive.lean). Axiom audits: 5 qualified `#print axioms` (`SavingPositive.saving_zero_unique`, `SavingPositive.saving_pos`, `SavingPositive.agg_pos_of_D`, `SavingPositive.saving_pos_witness`, `SavingPositive.saving_pos_hD_drop_NEGATIVE`); `evidence/axioms/SavingPositive.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Setting (stage 654): a household with income y > 0 chooses x ∈ [0, y) to maximise log(y − x) + γ Σ π_t log(a_t x + c_t), with a_t, c_t > 0. Write D = γ Σ_t π_t a_t / c_t, the future value of the first unit saved.

- **(i) `saving_zero`, `saving_zero_unique`.** If D ≤ 1/y, zero saving is optimal, by the tangent bound log u − log v ≤ u/v − 1. By 654's `opt_unique` it is the only optimum.
- **(ii) `saving_pos`.** If D > 1/y, every optimum is strictly positive. The lower bound log u − log v ≥ 1 − v/u gives V(x) − V(0) ≥ x·b(x), where b is continuous with b(0) = D − 1/y > 0.
- **(iii) `agg_pos_of_D`.** In 654's cycle, if one household has D > 1/y at the anticipated aggregate, the aggregate saved is positive. So 510's `Good` condition (A > 0) holds at the fixed point.

**Criterion:** saving is positive exactly when the first unit saved is worth more tomorrow than today, γ Σ π a/c > 1/y. It always holds when foreseen outside income c is small relative to y.

**Overlap note (2026-12-01):** stage 655 `SurplusPositive` already proved (ii) and the aggregate statement, using derivatives. What is new here is the converse (i): if D ≤ 1/y, zero is the unique optimum. So D > 1/y is necessary as well as sufficient. The proofs here are derivative-free.

Limits (actual): `saving_pos` assumes `γ ≥ 0`, `π ≥ 0`, `a, c > 0` statewise, `y > 0`, the strict criterion `hD : 1 / y < γ * ∑ t, π t * (a t / c t)`, and a supplied optimum `x ∈ [0, y)`; existence of the optimum is stage 654's `opt_exists`, not proved here. The aggregate statement assumes every household's saving is its optimum at the anticipated aggregate.

## Witness and NEGATIVE

`saving_pos_witness`: one state (`Fin 1`), `γ = π = c = y = 1`, `a = 2` (so `D = 2 > 1`); optimum from `opt_exists`, positivity by `saving_pos` applied by name. `saving_pos_hD_drop_NEGATIVE`: same parameters except `a = 1/2` (so `D = 1/2`); all other hypotheses retained, `hD` dropped, `x = 0` optimal by `saving_zero`, and `0 < x` fails.
