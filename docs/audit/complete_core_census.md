# Complete core witness and NEGATIVE census

Source commit 27a09cd on the loop work. Read only. No Lean file edited. Headlines are the main results named in the LOOP stage notes.

Headlines listed: 42. Flagged headlines: 34. Unflagged headlines: 8.

| File | Headline | Witness | NEGATIVE | Dropped hypothesis | Flag |
| --- | --- | --- | --- | --- | --- |
| CompleteLoopCRRA.lean | crra_owner_choice:91 | crra_witness:288, optimality leg only | log_rule_breaks_crra_euler_NEGATIVE:262 | sigma = 1 log rule | FLAG: witness does not state the full owner-choice conclusion. NEGATIVE tests the old log rule, not one dropped headline hypothesis. |
| CompleteLoopCRRA.lean | crra_loop_closes:220 | crra_witness:288 | crra_fails_without_kappa_bound:369 | hk, beta g^(1-sigma) < 1 |  |
| CompleteLoopCRRADated.lean | dated_crra_bellman:177 | none | constant_rule_fails_NEGATIVE:314 | constant return rule | FLAG: no witness. NEGATIVE does not drop PathHyp or state failure of the dated Bellman conclusion. |
| CompleteLoopCRRADated.lean | step_bellman:210 | none | none | none | FLAG: no witness. No NEGATIVE. |
| CompleteLoopCRRAInfinite.lean | crra_infinite_equilibrium:280 | crra_infinite_witness:312 | crra_infinite_fails_without_bot_NEGATIVE:379 | Bot lower band |  |
| CompleteLoopCRRAInfinite.lean | crra_slack:436 | crra_slack_witness:464 | none | none | FLAG: no NEGATIVE dropping DemandAtBand. |
| CompleteLoopCRRAProduction.lean | crra_production_equilibrium:328 | crra_production_witness:438 | crra_production_fails_without_bot_NEGATIVE:451 | hbot, Bot lower band | FLAG: witness applies fixed_point_exists, not crra_production_equilibrium by name. |
| CompleteLoopChain.lean | chain_closes:87 | chain_witness:150 | cost_surge_NEGATIVE:192 | hLevy levy bound | FLAG: NEGATIVE does not restate the other headline hypotheses. |
| CompleteLoopChainCRRA.lean | crra_chain_closes:58 | crra_chain_witness:131 | crra_chain_cost_surge_NEGATIVE:148 | hLevy levy bound | FLAG: witness conclusion is only IsInfEq. NEGATIVE does not state failure of the full chain conclusion or restate other hypotheses. |
| CompleteLoopClaims.lean | date_market_exists:72 | claims_witness:138 | exchange_not_book_value_NEGATIVE:125 | zero outside income floor | FLAG: NEGATIVE assumes iota > 0 and proves price below one. It does not drop one named headline hypothesis. |
| CompleteLoopClaims.lean | price_tendsto_book_value:114 | none | exchange_not_book_value_NEGATIVE:125 | iota = 0 limit point | FLAG: no concrete witness. NEGATIVE is the positive-floor boundary, not a dropped hypothesis. |
| CompleteLoopClaims.lean | book_value_exact:199 | none | exchange_not_book_value_NEGATIVE:125 | zero outside income | FLAG: no witness applying book_value_exact. NEGATIVE does not drop one named headline hypothesis. |
| CompleteLoopCore.lean | loop_closes_quantities:337 | complete_witness:609, through loop_closes_complete | complete_fails_without_levy_bound:631 | hLevy levy bound | FLAG: NEGATIVE conclusion is failure of CompleteProperties, not CompleteQuantities alone. |
| CompleteLoopCore.lean | loop_closes_complete:443 | complete_witness:609 | complete_fails_without_levy_bound:631 and complete_fails_without_capacity:670 | hLevy, then hCap PriceCapacity |  |
| CompleteLoopCore.lean | joint_fixed_point:495 | complete_witness:609 | free_map_not_unique_NEGATIVE:537 | jointMap path form | FLAG: NEGATIVE changes the map to freeMap. It does not drop one named headline hypothesis. |
| CompleteLoopDisturbanceLaw.lean | institution_survives_forever:60 | none | none | none | FLAG: no witness. No NEGATIVE. |
| CompleteLoopDisturbanceLaw.lean | chain_survives_forever:108 | none | always_surge_NEGATIVE:132 | hc, no cost-surge mass | FLAG: no concrete law witness applying the headline. |
| CompleteLoopHouseholds.lean | humanWealth_fixed_point:183 | household_witness:525, values only | fails_without_patient_labour:572 | PatientLabour | FLAG: witness does not apply the headline. NEGATIVE does not test this headline. |
| CompleteLoopHouseholds.lean | household_optimal:308 | none | fails_without_patient_labour:572 | PatientLabour | FLAG: no witness. NEGATIVE does not test optimality. |
| CompleteLoopHouseholds.lean | households_close:425 | household_witness:525, hypotheses and no-borrowing only | fails_without_patient_labour:572 | PatientLabour | FLAG: witness does not apply households_close. PatientLabour is not a named households_close hypothesis. |
| CompleteLoopJoins.lean | kern_eq_successorKernel:133 | w3_witness:196, kernel leg only | w3_NEGATIVE:209 | kernel membership | FLAG: witness does not state the equality. NEGATIVE does not drop one named headline hypothesis. |
| CompleteLoopJoins.lean | kernel_recursive:178 | w3_witness:196 | w3_NEGATIVE:209 | successor kernel membership hs |  |
| CompleteLoopJoins.lean | complete_start_in_kernel:245 | none | none | none | FLAG: no witness. No NEGATIVE. |
| CompleteLoopJoins.lean | clearing_at:499 | b1_witness:581 | b1_pinned_price_NEGATIVE:607 | unit-cost price capacity | FLAG: NEGATIVE drops a price condition that is not a clearing_at hypothesis. |
| CompleteLoopJoins.lean | b1_loop_closes:546 | b1_witness:581 | b1_pinned_price_NEGATIVE:607 | unit-cost price capacity | FLAG: NEGATIVE does not drop one named b1_loop_closes hypothesis or state full conclusion failure. |
| CompleteLoopJoins.lean | w4_rent_upkeep:625 | w4_witness:638 | w4_slack_NEGATIVE:651 | binding capacity, positive rent | FLAG: binding capacity is not a named w4_rent_upkeep hypothesis. |
| CompleteLoopJoins.lean | b5_same_path:357 | none | b5_unequal_patience_NEGATIVE:394 | hbeta, equal patience | FLAG: no witness. |
| CompleteLoopJoins.lean | b5_converges:378 | none | b5_unequal_patience_NEGATIVE:394 | hbeta, equal patience | FLAG: no witness. NEGATIVE tests same-path form, not convergence failure. |
| CompleteLoopJoins.lean | b2_claim_price:441 | none | b2_NEGATIVE:452 | q = 1 book value | FLAG: no witness. q = 1 is the equivalence conclusion, not a headline hypothesis. |
| CompleteLoopProduction.lean | loop_closes_production:459 | production_witness:736 | production_fails_without_demand_bound:792 and production_fails_without_levy_bound:827 | hD DemandAtBand, then hLevy |  |
| CompleteLoopProduction.lean | prod_joint_fixed_point:604 | production_witness:736 | production_fails_without_demand_bound:792 | hD DemandAtBand | FLAG: NEGATIVE conclusion is ProdProperties failure, not fixed-point failure stated directly. |
| CompleteLoopTrajLaw.lean | trajLaw_const_eq_infinitePi:127 | b4_witness:204 | persistent_shocks_NEGATIVE:227 | history-independent constant law |  |
| CompleteLoopTrajLaw.lean | infinitePi_eq_trajLaw:182 | b4_witness:204, constant-law form | persistent_shocks_NEGATIVE:227 | history-independent law | FLAG: witness does not apply infinitePi_eq_trajLaw by name. |
| CompleteLoopWorkers.lean | hand_to_mouth_optimal:73 | worker_witness:270, through workers_choose_no_claims | saving_strictly_better_NEGATIVE:131 | hgrow income growth |  |
| CompleteLoopWorkers.lean | workers_choose_no_claims:194 | worker_witness:270 | patient_worker_saves_NEGATIVE:285 | hle, worker patience at most every owner patience | FLAG: NEGATIVE does not restate the other headline hypotheses. |
| CompleteLoopWorkers.lean | workers_choose_no_claims_production:242 | none | none | none | FLAG: no witness. No NEGATIVE. |
| EndogenousLoopKappa.lean | settlement_exact_iff_pinned:215 | kappa_household_witness:711 | adopted_kappa_not_pinned_NEGATIVE:262 and adopted_kappa_underfunds:274 | pinned kappa profile | FLAG: NEGATIVEs test the adopted profile. They do not drop one named headline hypothesis. |
| EndogenousLoopKappa.lean | capital_law_sums_optimal_saving:306 | kappa_household_witness:711 | adopted_kappa_underfunds:274 | pinned kappa profile | FLAG: NEGATIVE tests settlement funding, not this capital-law identity. |
| EndogenousLoopKappa.lean | owner_bellman:317 | kappa_household_witness:711, aggregate leg only | none | none | FLAG: witness does not state the full owner Bellman conclusion. No NEGATIVE. |
| EndogenousLoopKappa.lean | successor_optimal_iff_equal_patience:373 | kappa_household_witness:711, unequal patience leg | kappa_household_witness:711 | equal patience | FLAG: no separate NEGATIVE theorem. The witness file statement carries the unequal-patience leg. |
| EndogenousLoopKappa.lean | knife_edge_forced_any_policy:518 | none | policy_stock_fails_when_shrinking:444 | beta_i g = 1 knife edge | FLAG: no witness. NEGATIVE is a supporting stock result, not a dropped-hypothesis statement of the headline. |
| EndogenousLoopKappa.lean | loop_closes_fixed_capacity_indexed:573 | indexed_witness:672 | loop_fails_without_indexed_funding:690 | hidx IndexedFunding |  |
