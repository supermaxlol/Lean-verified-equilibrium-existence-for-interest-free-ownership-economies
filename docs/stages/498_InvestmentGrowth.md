# Stage 498: InvestmentGrowth

Status: PARTIAL. Gap: scale following savings is assumed.

File: [`formal/InvestmentGrowth.lean`](../../formal/InvestmentGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 12 clean audits, no sorryAx).

Label: **partial**. Gap: scale following savings is assumed.

When the ownership economy grows.

With fixed technology stage 491 bounds total savings, so it cannot grow for ever. Here productive
scale follows investment: in a period with total savings `A = Σ S`, project `j` has `θ_j = A θ⁰_j` and
capacity `A K⁰_j` (learning or crowding-in from aggregate investment, assumed, not derived).

(i) `scale_eqm`: multiplying savings, `θ` and capacities by `g` keeps prices and multiplies holdings by `g`.
(ii) `gstep_homogeneous`: next savings are homogeneous of degree one in current savings, so growth
     depends on the distribution of savings and the realised state, not on the level.
(iii) `gpath_exists_unique`: each sequence of states gives exactly one path.
(iv) `one_project_growth`: with one project without start-up cost, a common saving rate `β` and
     `√θ⁰ ≤ K⁰`, total savings grow by exactly `β (R_s √θ⁰ + 1/2)` in state `s`, whatever the number of
     households, beliefs, pooling rate and distribution.
(v) `growth_path`, `grows_iff`: totals are the product of these factors; in a state repeated for
     ever they tend to infinity when the factor exceeds one and stay at or below their start otherwise.

Growth is therefore conditional: it needs the scale effect and a factor above one. Without the scale
effect stage 491's bound applies. Nothing here says that real economies satisfy either.

## Witness/NEGATIVE backfill
- `gstep_homogeneous_witness`: concrete `growthWitnessEconomy` (one state/project/household, `θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`, beliefs `![1]`, saving rate `1/2`, pooling `0`), savings `![4]`, state `0`, scale `g = 2`; a step exists by `gstep_exists` and `gstep_homogeneous` is applied.
- `gstep_homogeneous_NEGATIVE`: same economy/savings/state/step, named hypothesis `hg` (`0 < g`) dropped at `g = -1`; scaled savings total `-4`, so the `0 < ∑ h, S h` inside `GStep` fails and the scaled step does not exist.
- Composition: `gstep_homogeneous` itself composes `step_scale`/`scale_eqm` with the rescaling of `scale`. Growth still needs the assumed scale effect and a factor above one, as above; no real-economy claim.
