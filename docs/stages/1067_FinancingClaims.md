# Stage 1067: FinancingClaims (Financing claims, waterfalls and loss)

File: [`formal/FinancingClaims.lean`](../../formal/FinancingClaims.lean) (26 audited declarations; imports Mathlib, `EnterpriseInvest`, `RightsObligations`, `ClaimsCycle`, `ReserveExit`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Obligations become claims that can be sold or turned into ownership units. Pools pay claims through a priority waterfall, and losses run through absorbers.

**Results.**

* `assign_keeps`, `total_assign`, `claims_total`, `claims_source`: selling a claim changes only its holder; totals are kept.
* `sale_zero_sum`, `sale_gain_nonneg`, `units_value`: claim sales add to zero with no rate of interest; units issued at value are worth the claim.
* `waterfall_sum`, `waterfall_le`, `senior_first`, `exhaustion`: a waterfall pays the smaller of pool and claims, never overpays, pays seniors first, and either pays all claims or uses up the pool.
* `loss_conservation`: a loss splits into absorbed and uncovered parts that add back to it. Loss is reassigned, never removed.
* `par_trilemma`: assets below par claims, with no outside absorber, leave some holder below par. `reserved_par`: full reserves make par feasible. `nav_total`: pro rata payment at net asset value pays out exactly the assets.

* `claims_pool_composition`: `claims_total` composed with Stage 502's `pool_bound_502`, applied in the proof (not merely cited); witness with one obligation of `7`, pool `5` against claims `10`; NEGATIVE drops `0 ≤ pool` at claims total `0` and the pool bound fails. PARTIAL integration: `issue_raises`, `pro_rata_502`, `full_run_1033` and `run_incentive_1033` remain aliases not used in proofs.

**Built on.** Stage 1012 (`issue_raises`), Stage 502 (`pool_bound_502`, `pro_rata_502`), Stage 1033 (`full_run_1033`, `run_incentive_1033`).

Status: the formal header states no PROVED/PARTIAL label (claim prices, unit
values and their link to Stage 1024 equilibrium prices not claimed; the
composition is labelled PARTIAL integration in-file). Label mismatch flagged:
this note previously said **PROVED**, which has no counterpart in the formal
header; no label is upgraded or asserted beyond the header. Witness and
NEGATIVE were already in-file (`witness_waterfall_sum`, applying
`waterfall_sum` by name at pool `5`, claims `[3, 4]`, and
`par_trilemma_NEGATIVE`, dropping the named hypothesis `hpay` while the
shortfall hypothesis still holds; also the `claims_pool_composition`
witness/NEGATIVE pair), so this round changed only this note (label
alignment; audited count corrected 24 to 26, the number of qualified
`#print axioms` lines). Flagged for the coordinator: the existing
`claims_pool_composition_NEGATIVE` uses claims total `L = 0`, so
`ClaimsCycle.frac (-5) 0` evaluates through Lean's division-by-zero
convention; it is not counted here as a clean same-model NEGATIVE, and no
replacement was added this round under the check-first rule.

## Not claimed

Claim prices or unit values. Their link to the equilibrium prices of Stage 1024. The safe-asset frontier.
