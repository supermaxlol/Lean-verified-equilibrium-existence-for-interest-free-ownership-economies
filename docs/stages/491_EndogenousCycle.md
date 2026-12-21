# Stage 491: EndogenousCycle

Status: PROVED

File: [`formal/EndogenousCycle.lean`](../../formal/EndogenousCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 14 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

A recurring ownership economy whose investment is determined inside it.

Each period starts with household savings `S_h > 0`. The stage-490 equilibrium then fixes, jointly,
which projects are financed, the capacity of each, the issue prices and who owns what. A state `s`
is realised. Household `h` receives the state payoff of its holdings plus a share `ς_h` of the
founders' surplus (issue proceeds less real cost, carried over). A pooling rule sends the fraction
`τ` of every income to a mutual pool that is divided equally; household `h` saves the fraction `β_h`
of the result, and that is next period's `S_h`.

(i) `step_exists`, `step_unique`: from positive savings a next state exists, is positive, and does
    not depend on which equilibrium is selected.
(ii) `path_exists_unique`: for every sequence of realised states there is exactly one path of
     savings, all positive.
(iii) `accounts`: total income plus real cost equals total output plus total savings spent.
(iv) `total_step`, `total_bounded`: `Σ S' ≤ b (M + Σ S)`, so with `b < 1` totals stay bounded, where `M` bounds
     output at full capacity and `b` bounds the saving rates.
(v) `share_floor`: with pooling, every household's share of next savings is at least
    `β_h τ / (N b)` whatever state is realised.
(vi) `expansion_threshold`: with two projects of equal payoffs, one costless to start and one with
     start-up marginal cost `c`, the second is financed exactly when total savings exceed `θ c²`.
     Reinvested income therefore decides which projects are financed next.

Given from outside: the project list, payoffs per unit, beliefs, the saving rates, the pooling
rate and the sequence of realised states. Saving rates and the pooling rate are rules, not
household choices, and no claim is made that totals grow. Effort, voting and claim disputes are
not part of this stage.

## Witness/NEGATIVE backfill
- `path_exists_unique_witness`: concrete `witnessEconomy` (two states/issues, one household, `θ = K = ![3, 1]`, `c = ![0, 1/2]`, payoffs `![![1, 3], ![1, 0]]`, beliefs `![1/2, 1/2]`, saving/pooling rates `1/2`), initial savings `4`, constant realised state `0`; hypothesis checked and `path_exists_unique` applied.
- `path_exists_unique_NEGATIVE`: same economy and realised states with named hypothesis `hS0` dropped at initial savings `-4`; the conclusion's positivity clause already fails at `t = 0`.
- Composition: `path_exists_unique` composes `step_exists`/`step_unique`, hence stage-490 `sel_exists`/`sel_unique`. Saving/pooling rates remain rules, not choices, as above.
