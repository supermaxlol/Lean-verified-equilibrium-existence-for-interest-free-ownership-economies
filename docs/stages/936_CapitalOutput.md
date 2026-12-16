# Stage 936: CapitalOutput (the capital-output ratio)

Status: PROVED

File: [`formal/CapitalOutput.lean`](../../formal/CapitalOutput.lean) (2 audited declarations; imports Mathlib, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

At the stationary capital stock `K*_δ` of Stage 922:

* `kstar_pow`: `K*_δ^(1 - α) = α A β / (1 - β (1 - δ))`.
* `capital_output`: `K*_δ / Y = α β / (1 - β (1 - δ))`, where `Y = A K*_δ^α`.

So the ratio of capital to output depends only on the capital share `α`, patience `β` and wear
`δ`. Productivity `A` changes the scale of the economy, not this ratio.

## Not claimed

Paths away from the stationary state.
