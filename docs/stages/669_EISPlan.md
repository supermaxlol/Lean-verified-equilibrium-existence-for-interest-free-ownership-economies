# Stage 669: consumption and saving with any elasticity of intertemporal substitution (517's EIS = 1 limit, household level)

Status: PARTIAL (aligned to the `formal/EISPlan.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/EISPlan.lean`](../../formal/EISPlan.lean). Axiom audits: 5 qualified `#print axioms` (`EISPlan.plan_optimal`, `EISPlan.consumption_unique`, `EISPlan.foc_solution`, `EISPlan.plan_optimal_witness`, `EISPlan.plan_optimal_hfoc_drop_NEGATIVE`); `evidence/axioms/EISPlan.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile verdict was obtained in the backfill round.

Stage 517 valued consumption now and wealth later by log c + γ·log CE, which fixes the elasticity at one. Here the felicity is U(c) = c^ρ/ρ with ρ = 1 − 1/ψ, for any elasticity ψ > 0, ψ ≠ 1. Wealth later is any certainty equivalent M that is homogeneous of degree one: CRRA (516/660), risk neutral (659), or mixed (661/668). m is the best certainty equivalent per unit spent at prices q, attained by a portfolio z* (from 660/668).

- **(i) `tangent`, `tangent_strict`.** U lies below its tangent lines, strictly away from the point of tangency. The proof uses Bernoulli for 0 < ρ < 1, and exp ≥ 1 + x with log x ≤ x − 1 for ρ < 0.
- **(ii) `plan_optimal`.** The first-order plan is the best affordable plan. By homogeneity, the portfolio problem separates: only m matters.
- **(iii) `consumption_unique`.** Every equally good plan has the same consumption.
- **(iv) `foc_solution`.** Consumption is c₀ = y / (1 + (γ·m^ρ)^ψ), with 0 < c₀ < y. At ψ = 1 this is 517's y/(1 + γ).
- **(v) `attained`.** The plan (c₀, (y − c₀)·z*) is affordable and reaches the bound.

**Still OPEN:** with ψ ≠ 1, the saving rate depends on prices through m. So the market step, a Fisher market with price-dependent budgets, is not proved here.

Limits (actual): `plan_optimal` assumes `ρ < 1`, `ρ ≠ 0`, `γ > 0`, `m > 0`, the supplied bound `M z ≤ m * ∑ j, q j * z j` for every nonnegative portfolio (attainment by a portfolio `z*` is from 660/668, not proved here), a first-order consumption `c₀ ∈ (0, y)` satisfying `hfoc`, and a competitor with `c > 0`, `M z > 0` that is affordable. The market step with price-dependent budgets remains OPEN, as above.

## Witness and NEGATIVE

`plan_optimal_witness`: one issue (`Fin 1`), `ρ = -1`, `γ = 1`, `y = 2`, `m = 1`, `q = 1`, linear `M z = z 0` (bound with equality), `c₀ = 1` satisfying the first-order condition, against the plan `c = 1`, `z = 1`; `plan_optimal` applied by name. `plan_optimal_hfoc_drop_NEGATIVE`: same model and plan with `c₀ = 1/2`; every other hypothesis retained, `hfoc` dropped (`(1/2)^(-2) = 4 ≠ 4/9`), and optimality fails since `U (-1) c = -1/c` gives `-2` against `-2 - 2/3`.
