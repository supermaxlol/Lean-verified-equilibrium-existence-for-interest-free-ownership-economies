# Stage 499: EffortCycle

Status: PROVED

File: [`formal/EffortCycle.lean`](../../formal/EffortCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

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
