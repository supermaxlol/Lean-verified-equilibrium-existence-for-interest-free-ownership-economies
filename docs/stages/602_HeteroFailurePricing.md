# Stage 602 — HeteroFailurePricing

Status: PROVED

File: [`formal/HeteroFailurePricing.lean`](../../formal/HeteroFailurePricing.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 1 linter warning, not errors).

Pricing of correlated failure with different beliefs, different risk aversions (1 + δ_h, δ_h > −1) and incomplete
markets, from each household's optimality conditions (`CrraOverlap.Kkt`, satisfied in stage 524's equilibrium,
which with storage (601) allows joint failure). Kernel M_s = S·W_s^(−1−δ)/E_π[W^(−δ)].
(i) held projects priced at E_π[M R_j], others at least that; (ii) held storage priced at E_π[M], held projects at
storage price × E_Q[R_j] with Q = πM/E_π[M]; (iii) a state where every project pays least (joint failure) is the
household's worst state and Q weights it at least at its believed probability: failure priced at a premium by every
holder; (iv) S ≤ E_π[M]·E_π[W]: each household's portfolio sells at a discount to storage-valued expected payoff.

Not claimed: a common kernel across households (incomplete markets), or common overweighting.
Closes the pricing part of "different beliefs with incomplete markets / different γ" for correlated failure.
