# Stage 921: WageGrant (grants paid as wages from production)

Status: PROVED

File: [`formal/WageGrant.lean`](../../formal/WageGrant.lean) (5 audited declarations; imports Mathlib, `ProductionHolder`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 908 and 917 took each household's grant as given. Here the grant is the household's wage.
Output is `A K^α` with one unit of labour split equally among the `N` households. Capital earns its
marginal product and labour earns the rest, `w(K) = (1 - α) A K^α`.

* `euler_exhaust`: capital income plus wages is all of output, `mpk(K) K + w(K) = A K^α`.
* `wage_pos`: the wage is positive.
* `wage_stationary`: Stage 917 holds with each grant equal to the wage share `w(K*) / N`. The most
  patient household holds `K*`, and every other household's best plan is to live on its wage.
* `resources_clear`: in that state total consumption equals output. The holder consumes its
  capital income plus its wage, the others consume their wage, and nothing is left over.

So the grant is no longer a free parameter. It is paid out of production, and the stationary
state under no borrowing closes: prices, holdings, plans and resources all agree.

## Not claimed

Depreciation (Stage 922), unequal labour endowments, and the path to this
state from other starting wealth.
