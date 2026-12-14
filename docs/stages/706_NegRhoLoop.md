# Stage 706 — NegRhoLoop

Status: PARTIAL

File: [`formal/NegRhoLoop.lean`](../../formal/NegRhoLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Closes 696's two open items in part: uniqueness for EIS below one (ρ<0) and wiring the return to the period equilibrium.

## Results
1. `kap_split`: κ = γ^{1/(1−ρ)} m^{ρ/(1−ρ)}; for ρ<0 the exponent lies in (−1,0).
2. `kap_cross`, `sr_cross`: if total return m(S)·S does not fall with S, the savings rate grows strictly slower than saving.
3. `loop_unique_neg`: ρ<0 and S ↦ m(S)·S nondecreasing (return elasticity ≥ −1) ⇒ the saving fixed point is unique.
4. `wired_exists`: m(S) = V(x(S)) read off a unique period equilibrium (closed graph, compact range) is continuous, so a saving fixed point exists.
5. `wired_unique`: unique on either side of ρ=0 under the matching condition.

## Not claimed / OPEN
- ρ<0 with total return FALLING in saving (elasticity < −1): uniqueness OPEN, no counterexample built.
- Instance check of uniqueness + closed graph + compact range for every 507 setup: PROVED ON PAPER only.
