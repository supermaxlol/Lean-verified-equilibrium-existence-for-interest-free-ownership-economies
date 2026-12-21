# Stage 510: ForeseenCycle

Status: PROVED

File: [`formal/ForeseenCycle.lean`](../../formal/ForeseenCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The recurring cycle with a foreseen pool.

Common beliefs. `E : Economy Sx J Unit` gives projects, payoffs, beliefs and the pooling rate `τ = E.τ > 0`;
its saving rate and surplus share are not used. A period starts with savings `S_h ≥ 0` with positive
total `A`. The market portfolio is the one-household equilibrium at savings `A`, and household `h` holds the
fraction `S_h/A` of every issue. Portfolio payoffs are pooled at rate `τ`; founders' surplus is paid in fixed
shares. Each household then saves the stage-509 amount, foreseeing the pool in the next period.

(i) `shares_clear`, `income_foreseen`: the fractions clear the market, and the pooled part of income is exactly
    what stage 503 says the household foresaw.
(ii) `wstep_exists`, `wstep_good`, `wstep_unique`: exactly one next state, again nonnegative with positive total.
(iii) `wpath_exists_unique`: exactly one path for each sequence of realised states.
(iv) `waccounts`: resource accounts.
(v) `wplan_optimal`: at every step, each household's consumption, saving and portfolio is optimal among
     affordable plans given the others' savings, including households that save nothing.

Limits: common beliefs; next period's surplus share is not foreseen; utility looks one period ahead; the
rate is given, not voted, and taken as independent of own plans.

## Witness/NEGATIVE backfill
- `wstep_exists_witness`: concrete `foreseenWitnessEconomy` (one state/project, `θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`, beliefs `![1]`, pooling `τ = 1/2`), two households with `ς = ![1/2, 1/2]`, `γ = ![1, 2]`, admissible savings `![2, 2]`, state `0`; every hypothesis checked and `wstep_exists` applied.
- `wstep_exists_NEGATIVE`: same economy/`ς`/`γ`/state, named hypothesis `hS` (`Good S`) dropped at `S = ![-2, -2]` (total `-4`); no step exists, since its one-household equilibrium budget would spend `-4` at positive prices on nonnegative holdings.
- Composition: `wstep_exists` composes `sel_exists`, `winc_pos` and stage 509's `profile_exists`. Common beliefs, unforseen surplus share, given rate, as above.
