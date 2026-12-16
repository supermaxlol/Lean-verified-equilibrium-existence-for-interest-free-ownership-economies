# Stage 916: ModifiedGoldenRule (the return on capital from production)

Status: PROVED

File: [`formal/ModifiedGoldenRule.lean`](../../formal/ModifiedGoldenRule.lean) (4 audited declarations; imports Mathlib). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Output `A K^α`, `0 < α < 1`; gross return `R(K) = 1 + α A K^(α - 1)`.

* `kstar_pos`, `mpk_pos`: the stock `K* = (α A β / (1 - β))^(1/(1 - α))` and the marginal product
  are positive.
* `golden_rule`: `β R(K*) = 1`.
* `golden_unique`: `K*` is the only positive stock with `β R(K) = 1`.

## Not claimed

Depreciation; wages from production as grants.
