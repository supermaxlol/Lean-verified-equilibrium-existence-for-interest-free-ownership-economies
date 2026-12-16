# Stage 959: SolowBridge (the optimal path is a fixed-share path)

Status: PROVED

File: [`formal/SolowBridge.lean`](../../formal/SolowBridge.lean) (3 audited declarations; imports Mathlib, `SolowConverge`, `TransitionPath`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 945 solved the optimal path when capital wears out fully (`δ = 1`). Stages 951 and 952 studied
paths that invest a fixed share `s` of output. The two meet here.

* `step_eq`: with `δ = 1` and `s = αβ`, one step of the fixed-share rule is one step of the optimal
  path.
* `path_eq`: the two paths agree at every date.
* `rest_eq`: their rest stocks agree, `K_s = K*`.

So the optimal path of Stage 945 invests the share `αβ` of output at every date, and Stage 952's
convergence covers it as a special case.

## Not claimed

That a fixed share is optimal when `δ < 1`. It is not, in general.
