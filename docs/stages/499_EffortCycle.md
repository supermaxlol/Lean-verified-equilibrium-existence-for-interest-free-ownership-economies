# Stage 499: EffortCycle

Status: PROVED

File: [`formal/EffortCycle.lean`](../../formal/EffortCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Effort, private losses, the voted pool and chosen saving in one cycle.

Stage 497 runs on a fixed payoff matrix; stage 495 determines that matrix from managers' effort and
the pay contract. Here the recurring economy of stage 497 runs on the owners' payoffs of stage 495.

(i) `withEffort`: the economy whose unit payoffs to owners are those under the contract owners
    unanimously prefer, with each manager choosing effort optimally.
(ii) `output_split`: output under chosen effort is owners' payoff plus managers' pay, in every state.
(iii) `effort_cycle`: from any positive savings, each sequence of states gives exactly one path.
(iv) `full_accounts`: household incomes, private losses, managers' pay and real costs add up to
     output under chosen effort plus savings spent, in every period of the cycle.
(v) `effort_bound`: the bound on total savings with managers' effort.

Limits: managers consume their pay outside the household sector; otherwise as in stages 495 and 497.
## Witness/NEGATIVE backfill
- `effort_cycle_witness`: stage-491 `EndogenousCycle.witnessEconomy` (two states/issues, one household), `κ = m = 1`, `z = 1/2`, `γ = 1`, initial savings `4`, constant realised state `0`; all hypotheses checked and `effort_cycle` applied.
- `effort_cycle_NEGATIVE`: same model with named hypothesis `hS0` dropped at initial savings `-4`; the conclusion's positivity clause already fails at `t = 0`.
- Composition: `effort_cycle` composes stage-497 `vpath_exists_unique` on the `withEffort` owners' payoffs from stage 495. Managers consuming pay outside the household sector remains a limit as above.
