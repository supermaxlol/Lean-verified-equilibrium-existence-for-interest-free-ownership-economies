# Stage 504: CrraOverlap

Status: PROVED

File: [`formal/CrraOverlap.lean`](../../formal/CrraOverlap.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Non-log utility with overlapping payoffs.

Household `h` has constant relative risk aversion `1 + δ_h`, with `δ_h > 0` differing across households,
and its own beliefs. Payoffs overlap freely. Supply is that of stage 490 (start-up cost, convex cost,
capacity). Since the portfolio budget is fixed, the household maximises the log of its certainty
equivalent, `logU = −(1/δ) log Σ π W^{−δ}`.

(i) `grad`: the gradient bound of `logU`, with the gap a sum of nonnegative log terms.
(ii) `crra_optimal`: portfolios satisfying the Kuhn–Tucker conditions minimise `Σ π W^{−δ}` among
     affordable portfolios, i.e. maximise expected utility `−(1/δ) Σ π W^{−δ}`.
(iii) `planner_exists`, `planner_vi`: the savings-weighted programme `Σ S_h logU_h − costs` has a
      maximiser with positive state wealth, and its variational inequality.
(iv) `crra_exists`: hence an equilibrium exists.
(v) `crra_unique`: state wealth, capacities and prices of financed projects are unique.

Assumptions: `π h s > 0`, `Σ_s π h s = 1`, `S_h > 0`; `R ≥ 0`, every state covered, every issue pays somewhere.

Not proved: relative risk aversion below one (the wealth floor used here fails), other utility
functions, and use of this equilibrium in the multi-period cycle, where saving would no longer be a
constant fraction.
