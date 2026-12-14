# Stage 425: uniqueness of the multi-issue equilibrium beyond log households

Status: PROVED

File: [`formal/BeyondLogUniqueness.lean`](../../formal/BeyondLogUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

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
