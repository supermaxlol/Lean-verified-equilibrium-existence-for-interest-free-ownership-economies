# Stage 695 — ReactivePlan

Status: PARTIAL

File: [`formal/ReactivePlan.lean`](../../formal/ReactivePlan.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Environments that react to the household's own plan (677 open item; conceptual basis: the feedback-sufficiency result in the cybernetics repository, not imported).

## Results
1. `Pol`: policies choose a rate κ and shares θ given the environment e and wealth W; the environment moves by T(e, κ, θ, s).
2. `scale_val`: if the reaction T depends on the plan but not on wealth size, rescaling wealth by t rescales value by t^ρ.
3. `best_scale`: optimal policies rescale, so the optimal rate and shares do not depend on wealth.
4. The atomistic case (environment unaffected by the household) is 694.

## Not claimed / OPEN
- Reactions that depend on wealth size (a large household moving prices) — OPEN.
- A closed form for the value coefficient C(n, e) — OPEN.

## Update 2026-12-02
No closed form is expected for the value coefficient under general or persistent reaction. It solves a nonlinear
finite fixed-point system. The answer is the characterisation already proved: the exact `Σ_{k≤n} a^k` when reaction
is linear on constants (719/733 `Bm_exact`), the bounds `Σ alo^k ≤ B_n ≤ Σ ahi^k` (733), and the limit as the unique
fixed point (741). Labelled "no closed form expected", not OPEN.
