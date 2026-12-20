# Stage 1067: FinancingClaims (Financing claims, waterfalls and loss)

File: [`formal/FinancingClaims.lean`](../../formal/FinancingClaims.lean) (24 audited declarations; imports Mathlib, `EnterpriseInvest`, `RightsObligations`, `ClaimsCycle`, `ReserveExit`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Obligations become claims that can be sold or turned into ownership units. Pools pay claims through a priority waterfall, and losses run through absorbers.

**Results.**

* `assign_keeps`, `total_assign`, `claims_total`, `claims_source`: selling a claim changes only its holder; totals are kept.
* `sale_zero_sum`, `sale_gain_nonneg`, `units_value`: claim sales add to zero with no rate of interest; units issued at value are worth the claim.
* `waterfall_sum`, `waterfall_le`, `senior_first`, `exhaustion`: a waterfall pays the smaller of pool and claims, never overpays, pays seniors first, and either pays all claims or uses up the pool.
* `loss_conservation`: a loss splits into absorbed and uncovered parts that add back to it. Loss is reassigned, never removed.
* `par_trilemma`: assets below par claims, with no outside absorber, leave some holder below par. `reserved_par`: full reserves make par feasible. `nav_total`: pro rata payment at net asset value pays out exactly the assets.

* `claims_pool_composition`: `claims_total` composed with Stage 502's `pool_bound_502`, applied in the proof (not merely cited); witness with one obligation of `7`, pool `5` against claims `10`; NEGATIVE drops `0 ≤ pool` at claims total `0` and the pool bound fails. PARTIAL integration: `issue_raises`, `pro_rata_502`, `full_run_1033` and `run_incentive_1033` remain aliases not used in proofs.

**Built on.** Stage 1012 (`issue_raises`), Stage 502 (`pool_bound_502`, `pro_rata_502`), Stage 1033 (`full_run_1033`, `run_incentive_1033`).

Status: **PROVED**.

## Not claimed

Claim prices or unit values. Their link to the equilibrium prices of Stage 1024. The safe-asset frontier.
