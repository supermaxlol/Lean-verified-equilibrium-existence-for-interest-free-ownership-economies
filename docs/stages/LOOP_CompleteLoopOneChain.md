# One economy: CRRA households who work, save and own

Module: `CompleteLoopOneChain.lean`. Label: **PROVED** under an assumed capital range (named gap below). Author: Shehzad Ahmed.

CRRA owners and saving workers now share one capital path. Every household has its own curvature,
patience, starting claims and labour share. It values future net wages at the coming returns (human
wealth) and saves a CRRA fraction of total wealth, claims plus human wealth. Depreciation is any rate
in `[0, 1]`. Output is any increasing continuous function; the milestone uses the rationed output of
`CompleteLoopRationed`, so the compute market clears at every capital level. The levy share follows
the institution's path.

The unknown is the capital vector. A self-map on a box of capital vectors gives a fixed point at
every horizon (Brouwer), and a diagonal limit gives an infinite-horizon path. Saved fractions need only
stay below one, so they may exceed capital's share `α/(1-γ)`: the product of the saving rate and human
wealth is capped at `shi/(1-shi)`, a cap that never binds at a fixed point (`gT_fix`), and in the limit the
bounded human-wealth recursion is summed by `hasSum_of_rec`.

| Result | Content |
| --- | --- |
| `fixed_point_exists` | A fixed point of the capital map at every horizon. |
| `one_chain_exists` | An infinite-horizon equilibrium path, with human wealth in `[0, gmax - 1]` and the wealth-weighted saved fraction in `[ρlo/(1+ρlo), shi]`. |
| `one_chain_closes` | `OneProps`: claims start at `x0_j K0` and clear; budgets; each household's wealth grows at its saved fraction times the return; human wealth is the value of net wages and nonnegative; goods balance; each saved fraction is the CRRA one-step optimum; whole-plan optimality; no borrowing under the conditions of `no_borrowing`. |
| `crra_plan_optimal`, `crra_tail_le` | Generic: the closed-form CRRA plan out of total wealth beats every plan with the same starting claims, claims never negative and the same budget, over any horizon (rival plans cannot borrow), up to the tail `β^T c_T^{-σ} Ω_T`, which is at most its date-0 value times `r^T`, `r = k^{1/σ} < 1`. Reuses `CrraGeneralSigma.crra_supergradient_general`. |
| `household_plan_optimal`, `tailJ_tendsto` | The generic result for every household on the equilibrium path, with the tail tending to zero. |
| `no_borrowing` | No household borrows when all share one curvature, labour sits with the most patient, and each household with labour starts with claims of at least `ℓ_j (1 - 1/gmax)`. `FjL_nonneg_iff` gives the exact condition in general. |
| `one_chain_milestone` | With rationed output and the institution's levy path, the milestone chain holds at every date on the same path: events, evidence, recognition, escrow by ownership share, levy financing, compute clearing and its rent, positive net wages, the viable institution, goods balance with the levy and compute. |
| `one_chain_witness` | Two households with curvature 2, depreciation `1/2`, patience `1/8` and `1/4`, the second holding all the labour and `3/4` of the claims; no cost surge, so the levy share is `1/8` at every date. Applies `one_chain_milestone`, and gives a path where the worker holds strictly positive claims at every date. |
| `patient_witness` | Patience `1/2` and `3/5`, curvature 2, depreciation `1/2`, the cap `shi = 9/10` above capital's share `2/3`, capital up to 4096. The conditions hold, no cap below capital's share can hold for this economy (`witQ_beyond_capital_share`), and `one_chain_milestone` applies. |
| `patience_without_curvature_NEGATIVE` | Drop the shared curvature: at return 9, `σ = 1/2, β = 1/4` saves `9/16`, while `σ = 2, β = 1/2` saves `(1/18)^{1/2}`, less. The `no_borrowing` argument needs one curvature. |

Existence and optimality now cover ordinary patience, but the no-borrowing result is weak there: its
start condition uses the bound `gmax = 1/((1-shi) amin)`, which is 60 at `shi = 0.95`, `amin = 1/3`, so
a household with labour must start with claims of about 98% of its labour share. The exact condition
(`FjL_nonneg_iff`) uses the actual ratio at each date. The event tree, with no borrowing inside each
household's choice, is the proper answer.

Allowed levy paths: any path whose share stays at most `lbar`, with `α + γ + lbar < 1`.

Remaining gap: the capital range. `OHyp.top`, `OHyp.bot` and the fields of `RHyp` (the box
`[m, M]`, the lower factor `ρlo` and the bound `k` on `β_j R^{1-σ_j}`) are assumed, not derived from
technology and patience. That derivation is the next step.

Remaining gap: compute's rent. When capacity binds, compute's rent is paid at the market price but no
household receives it, so goods balance counts it as a use. When capacity does not bind, the rent is
zero and nothing is lost.

Not built: a CRRA instance of borrowing when an impatient household holds labour (the log case is
`CompleteLoopSavingWorkers.impatient_worker_borrows_NEGATIVE`), and an instance where the capacity
bound binds.
