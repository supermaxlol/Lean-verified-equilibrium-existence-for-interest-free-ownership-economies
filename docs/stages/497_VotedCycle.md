# Stage 497: VotedCycle

Status: PROVED

File: [`formal/VotedCycle.lean`](../../formal/VotedCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 11 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The recurring economy with private losses, a voted pool and chosen saving.

Stage 491 took the saving and pooling rates as rules. Here each period runs as follows. Savings fix the
stage-490 equilibrium. Before the state is known, households vote on a pooling rate (stage 494),
with equal votes. A state is realised; household `h` keeps the fraction `z h s ∈ (0,1]` of its
portfolio payoff, the rest being a private loss, and receives its share of founders' surplus. The
pool operates at the voted rate. Household `h` then consumes and saves by stage 493.

(i) `loss_neutral`: private losses do not change the household's optimal portfolio, so the
    equilibrium of stage 490 stands when portfolios are chosen on own payoffs.
(ii) `rate_undefeated`: the rate used is in `[0,1]` and no rival rate defeats it.
(iii) `saving_optimal`: the saving rule is the household's optimum at next period's prices.
(iv) `vpath_exists_unique`: each sequence of states gives exactly one path of savings, all positive
     (given the rule that selects among undefeated rates).
(v) `vaccounts`: incomes, private losses and real costs add up to output plus savings spent.
(vi) `pool_balances`: the pool pays out exactly what it collects.
(vii) `vtotal_step`: total savings are bounded as in stage 491.

Limits: households do not foresee the pool or the surplus when choosing portfolios and saving, and
do not foresee future votes. `E.β`, `E.τ` of stage 491 are not used. The project list, unit payoffs,
beliefs, `z`, and founders' shares are primitives. No growth claim.
