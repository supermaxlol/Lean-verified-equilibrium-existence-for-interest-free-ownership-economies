# Stage 425: uniqueness of the multi-issue equilibrium beyond log households

Status: PROVED

File: [`formal/BeyondLogUniqueness.lean`](../../formal/BeyondLogUniqueness.lean). Status: **proved** (9 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 11 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Results
In all of these, demand for issue j depends only on its own price ("separable").
- `separable_unique_strict`: if demand is strictly decreasing in its own price, the stage-414
  equilibrium is unique.
- `separable_unique_spending`: if spending q·f(q) is nonincreasing, the equilibrium is unique.
  - `log_is_special` and `log_spending_antitone` show that stage 421 (log households) is the
    constant-spending case.
- CRRA saving demand `crraSave w β γ q = w / (q + (q/β)^(1/γ))`:
  - it satisfies the budget (`crra_budget`) and the first-order condition (`crra_foc`);
  - it is strictly decreasing for every γ > 0 (`crraSave_strictAnti`);
  - so with any finite number of CRRA households per issue, each with its own wealth,
    patience and γ, the equilibrium is unique (`crra_unique`).
- `flat_demand_two_equilibria` (counterexample): with demand fixed at capacity, prices 1 and 2
  are both equilibria. The monotonicity condition cannot simply be dropped.

## Not claimed
- Uniqueness when demand for one issue responds to the prices of other issues (cross-price
  substitution). Separability means segmented, per-issue budgets.
- That the CRRA closed form is the household's optimum. Only the first-order condition and the
  budget are proved here; the optimality step (strict concavity) is standard and not re-proved.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage425_witness_separable_unique` applies `separable_unique_strict` to the one-issue model `θ = K = 1`, demand `1/x`, equilibrium price `1`, and pins every equilibrium price to `1`.
* NEGATIVE: `stage425_negative_drop_strictAnti` drops `hf` (strictly decreasing separable demand) in the same `θ = K = 1` model: flat demand `1` has equilibria at prices `1` and `2`.
* Hollow test: the witness conclusion pins an arbitrary equilibrium price, and the NEGATIVE exhibits two distinct equilibria; neither is a supplied hypothesis or unfolded definition.
* Composition: OPEN. The witness does not compose separable uniqueness with CRRA optimality/existence (stage 426) on the same demand system, and the NEGATIVE does not show strict decrease is necessary beyond the flat-demand failure. Label unchanged: PROVED.
