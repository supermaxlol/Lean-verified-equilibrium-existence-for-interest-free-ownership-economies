# Stage 937: DynamicEfficiency (no over-accumulation)

Status: PROVED

File: [`formal/DynamicEfficiency.lean`](../../formal/DynamicEfficiency.lean) (4 audited declarations; imports Mathlib, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The golden-rule stock `K_gold = (α A / δ)^(1 / (1 - α))` is where the marginal product of capital
equals wear, `mpk(K_gold) = δ`. In the standard theory it gives the most consumption
`A K^α - δ K` that can be kept up forever; that maximum is not proved here. This stage compares it with the stationary stock `K*_δ` of Stage 922.

* `net_return`: at `K*_δ`, `mpk - δ = (1 - β) / β`. The net return is positive and set by
  patience alone.
* `above_wear`: so `δ < mpk(K*_δ)`.
* `golden_mpk`: `mpk(K_gold) = δ`.
* `below_golden`: for `δ > 0`, `K*_δ < K_gold`.

So the economy holds less capital than the golden rule. It does not save too much: an
interest-free ownership economy run by the most patient household is dynamically efficient in
this sense.

## Not claimed

That consumption rises along every path toward `K_gold`, and anything off
the stationary state.
