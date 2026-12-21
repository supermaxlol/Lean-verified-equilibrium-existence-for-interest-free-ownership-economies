# Stage 566: CohortNondegenerate

File: [`formal/CohortNondegenerate.lean`](../../formal/CohortNondegenerate.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

Label: **proved**, under the assumptions below.

The no-issuance system is nondegenerate.

At `e = 0` the cohort system of stage 565 is `ρ t ^ p = ∑_j π j T_j(t)/T_j(0)` (`t = 1..N`), where
`T_j(t) = ∑_{t ≤ k ≤ N} B_j^k ρ k`, after merging households of equal patience into classes `j < m` with patience
`B_0 < … < B_{m-1}`. A direction `X` (with `X 0 = 0`, the normalisation) solves the *linearised* system if

  `p ρ t^(p-1) X t = ∑_j π j (D_j(t)/T_j(0) − T_j(t) D_j(0)/T_j(0)^2)`,  `D_j(t) = ∑_{t ≤ k ≤ N} B_j^k X k`,

which is the directional derivative of both sides at `ρ` in the direction `X`.

`nondegenerate`: the only solution is `X = 0`. Proof: differencing in `t` gives the secant recursion of stage 397
with `E t = p ρ t^(p-1) X t`, `r t = ρ t`, and forcing `u t = ∑_j −(π_j/T_j(0)^2 · D_j(0)) B_j^t`. The fixed-point
equation gives weights `W t ≤ ρ t^(p-1) < p ρ t^(p-1)`, so the signs of `X` propagate strictly (`RecS`). Stage 397's
`core_general` then gives `X = 0`.

Status: PROVED (linear-algebraic form). That this formula is the Fréchet derivative of the system, and the lower
bound `c ‖X‖ ≤ ‖Φ' X‖` that stage 564 needs, are stage 570 (`FrechetLink`). Gap B for all issuance levels stays
OPEN.

Witness/NEGATIVE backfill: `nondegenerate_witness` applies the headline at horizon `1`, one class, patience `1`, weight `2`, constant path `1`, `p = 2`, for every linearised direction. `nondegenerate_NEGATIVE` drops `1 < p` (`hp`) with `p = 1 / 2`: constant path still solves the system and the step direction solves the linearised system without vanishing. Label unchanged: PROVED linear-algebraic form; Fréchet link stage 570, general issuance OPEN.
