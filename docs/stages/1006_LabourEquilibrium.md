# Stage 1006: LabourEquilibrium (labour market equilibrium within a period)

File: [`formal/LabourEquilibrium.lean`](../../formal/LabourEquilibrium.lean) (5 audited declarations; imports Mathlib, `LabourAggregate`, `FactorPrices`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Capital `K > 0` is given, and so are the non-labour incomes `m i ≥ 0` of the household types of
Stage 1004. Firms pay the wage of Stage 1005, `wage(L) = (1 - α) A K^α L^(-α)`. Labour clears when
the labour firms use equals the labour households supply at that wage:

  `L = Lsup (wage L)`.

* `wage_continuousOn`: the wage is continuous in `L` on `(0, ∞)`.
* `Lsup_ge_wage_only`: a type with no non-labour income supplies `μ_i / (1 + φ_i)` at every wage.
  So aggregate supply is at least that much.
* `exists_equilibrium`: if some type has `m i = 0` and `μ i > 0`, a clearing `L` exists, with
  `μ_i / (1 + φ_i) ≤ L ≤ Σ μ_j`.
* `equilibrium_unique`: two positive clearing levels of labour are equal.
* `exists_unique_equilibrium`: so there is exactly one positive clearing `L`.

The existence proof uses the intermediate value theorem on `h(L) = Lsup (wage L) - L` over
`[μ_i / (1 + φ_i), Σ μ_j]`. Uniqueness holds because more labour lowers the wage, a lower wage
never raises supply, and so `h` is strictly decreasing.

## Not claimed

Existence when every type has positive non-labour income. Then supply is zero at low wages, so the lower bound used here fails. That case needs a separate lower bound for supply at high wages, that is near `L = 0`. Also not claimed: that incomes `m i` or capital `K` are set in the same equilibrium, or anything about the path of `K` over time.
