# Stage 932: PatienceSpillover (a more patient holder raises everyone's wage)

Status: PROVED

File: [`formal/PatienceSpillover.lean`](../../formal/PatienceSpillover.lean) (4 audited declarations; imports Mathlib, `ProductionHolder`, `WageGrant`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

In the stationary state of Stages 917 and 921 the capital stock is set by the patience `b` of the
most patient household. This stage compares two economies that differ only in `b`.

* `kstar_mono`: a more patient top household means a strictly larger capital stock `K*`.
* `wage_mono`: the wage `(1 - α) A K^α` rises strictly with `K`.
* `spillover`: so every non-holder's consumption, its wage share `w(K*) / n`, is strictly higher
  when the holder is more patient.
* `return_falls`: and the gross return `R* = 1 / b` is strictly lower.

So concentration of capital in the most patient household is not a loss for the others in this
model: the more patient that household is, the more capital there is and the higher the wage.

## Not claimed

A welfare ranking across economies for the holder itself, or for
households with different patience.
