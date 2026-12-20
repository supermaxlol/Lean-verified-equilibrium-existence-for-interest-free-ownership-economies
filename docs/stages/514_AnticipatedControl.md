# Stage 514: AnticipatedControl

Status: PROVED

File: [`formal/AnticipatedControl.lean`](../../formal/AnticipatedControl.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 9 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Prices that anticipate how projects will be run.

In stage 501 unit holders vote on designs after prices are set, and prices do not anticipate the vote. Here each
project can be run under any mixture of finitely many designs `D t` (stage 501 is the case of two designs), households
share beliefs `π`, total savings are `A`, and supply has start-up and convex costs and a capacity limit.

(i) `planner`, `planner_vi`: the programme over design-specific capacities has a maximiser, with its variational
    inequality.
(ii) `exists_eq`: an equilibrium `AEq` exists: prices, total holdings and mixtures such that holdings satisfy the
     Kuhn–Tucker conditions at the payoffs of the chosen mixtures, supply clears, and no design is worth more than
     the price of its project.
(iii) `no_design_better`: at these prices no affordable portfolio under any other mixtures gives higher expected log
      wealth than the market portfolio under the chosen mixtures.
(iv) `unanimous`: a holder of any positive fraction of the market prefers the chosen mixtures to every alternative,
     project by project or jointly. So the vote is unanimous and prices anticipate it.
(v) `wealth_unique`: state wealth, total capacities and the prices of financed projects are unique.

Limits: common beliefs and proportional owners. Founders' surplus and private losses are excluded. With different
beliefs owners disagree, and prices that anticipate a majority vote remain open.

Witness/NEGATIVE (fix pass): `exists_eq_witness` (one state/project/design, payoff `2`, `A = 1`); `exists_eq_hcov_drop_NEGATIVE` drops `hcov` with `hpay` retained — uncovered state wealth is `0`, so no `AEq` exists. Axiom audits for both added.
