# Stage 602: HeteroFailurePricing

Status: PARTIAL. No common kernel across households and no common overweighting are claimed.

File: [`formal/HeteroFailurePricing.lean`](../../formal/HeteroFailurePricing.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 1 linter warning, not errors).

Pricing of correlated failure with different beliefs, different risk aversions (1 + δ_h, δ_h > −1) and incomplete
markets, from each household's optimality conditions (`CrraOverlap.Kkt`, satisfied in stage 524's equilibrium,
which with storage (601) allows joint failure). Kernel M_s = S·W_s^(−1−δ)/E_π[W^(−δ)].
(i) held projects priced at E_π[M R_j], others at least that; (ii) held storage priced at E_π[M], held projects at
storage price × E_Q[R_j] with Q = πM/E_π[M]; (iii) a state where every project pays least (joint failure) is the
household's worst state and Q weights it at least at its believed probability: failure priced at a premium by every
holder; (iv) S ≤ E_π[M]·E_π[W]: each household's portfolio sells at a discount to storage-valued expected payoff.

Not claimed: a common kernel across households (incomplete markets), or common overweighting.
Closes the pricing part of "different beliefs with incomplete markets / different γ" for correlated failure.

## Witness and NEGATIVE

Witness: `price_held_witness`.
Two states, beliefs `![1/2, 1/2]`, storage paying `1` in both states
and a risky project paying `![0, 2]` (joint failure in state `0`);
holdings `u = ![1, 1]`, savings `S = 1`, wealth `![1, 3]`, `δ = 0`,
KKT prices `q = ![2/3, 1/3]` checked field by field.
`price_held`, `price_storage`, `price_measure`, `worst_overweight`
and `portfolio_discount` are applied by name.

NEGATIVE: `worst_overweight_hδ_drop_NEGATIVE`.
Same beliefs, payoffs, holdings and savings with `δ = -2`, dropping
the named hypothesis `hδ : -1 < δ`; belief, savings, KKT (at the
`δ = -2` prices `q = ![2/5, 3/5]`) and worst-state hypotheses are
retained. Kernel `![1/5, 3/5]`, so `Q 0 = 1/4 < 1/2 = π 0`: the
worst state is underweighted and overweighting fails.

Limits: one household, two states, two projects; KKT conditions are
supplied and checked, not derived from an equilibrium here. No
common kernel across households is claimed. Label unchanged:
PROVED for the stated results, PARTIAL as programme scope per the
module header.
