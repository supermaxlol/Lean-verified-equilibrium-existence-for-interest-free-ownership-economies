# Compute rent census

Main table base: `054b102`.
Votes table base: `0caadce`.
Scope: theorem and lemma statements only.
Search terms: `goods`, `Settlement`, `unitCost`, `clearPC`, `compute_share`, `rent`, `P.γ *`.
Equivalent spellings were also checked where the statement used them.
One row is one distinct compute term in one balance or constraint.
A theorem with several such terms has several rows.
Definitions, proof-only terms and mere positivity are excluded.
Factor-share identities alone are excluded.
They are included only when tied to a goods, resource, budget or income balance.
Predicate-only references are excluded when the balance is hidden in a definition.
`unsure` means the statement does not name the receiver or does not split running cost from rent.

## Main at 054b102

Files checked: 1,889.
Rows: 257.
Running cost only: 93.
Full share: 94.
Full share, rent paid to a named receiver: 18.
Unsure: 52.

```tsv
file	line	theorem	exact compute term	label
AutonomousCapitalInvestment.lean	200	headline_bridge	ComputeCapitalTransition.resourceCost A α β K0 θ lam h t	running cost only
CRRAComputeHouseholds.lean	124	crra_demand	p * computeDemand σ θ p e	full share
CRRAComputeHouseholds.lean	441	crra_demand_witness	1 * computeDemand 2 (1 / 2) 1 1	full share
CRRAComputeHouseholds.lean	456	crra_demand_negative_theta_one	1 * computeDemand 2 1 1 1	full share
CanonicalBridge1804.lean	201	profit_leg	(bridgeState G par t z).div	unsure
CanonicalEconomicState.lean	346	coherent_register_book	s.budget.inputCost s.date	running cost only
CanonicalJointTuple.lean	637	equilibrium_derived_coordinates	(z t).div * (z t).x i	full share, rent paid to a named receiver: (z t).m i
ClearingWithDerivedIncomes.lean	71	clearing_with_derived_incomes_PARTIAL	(p - JointComputeFactorChoice.unitCost q a) * C	full share, rent paid to a named receiver: cons + invG
ClearingWithDerivedIncomes.lean	71	clearing_with_derived_incomes_PARTIAL	GoodsComputeResourceConstraint.resourceCostOf q a C	running cost only
ClearingWithDerivedIncomes.lean	71	clearing_with_derived_incomes_PARTIAL	p * C	full share
ClearingWithDerivedIncomes.lean	71	clearing_with_derived_incomes_PARTIAL	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C	full share
ClearingWithDerivedIncomes.lean	300	headline_witness	GoodsComputeResourceConstraint.resourceCostOf (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (1 / 4)	running cost only
ComputeAuditBudgetEquilibrium.lean	320	audit_budget_financed	lines.inputCost t	running cost only
ComputeAugmentedProduction.lean	180	euler_augmented	rC A α γ K L C * C	full share
ComputeAugmentedProduction.lean	241	euler_augmented_extends_factor_prices	rC A α γ K L C * C	full share
ComputeBudgetWalrasConsistency.lean	230	walras_identity	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeBudgetWalrasConsistency.lean	330	walras_inequality	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeBudgetWalrasConsistency.lean	330	walras_inequality	s.budget.distributions t	full share, rent paid to a named receiver: ctx.expenditure + ctx.savings
ComputeBudgetWalrasConsistency.lean	447	budget_consistency_telescope	(σ 0).budget.inputCost t	running cost only
ComputeBudgetWalrasConsistency.lean	566	walras_redundancy_joined	GoodsComputeResourceConstraint.resourceCostOf q a C	running cost only
ComputeBudgetWalrasConsistency.lean	723	par_accounting_breaks_walras	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeBudgetWalrasConsistency.lean	866	income_clause_dropped_walras_positive_NEGATIVE	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeCapitalTransition.lean	128	spending_split	resourceCost A α β K0 θ lam h t	running cost only
ComputeClaimsFinanceabilityBridge.lean	464	audit_budget_in_frontier	b.inputCost t	running cost only
ComputeClaimsFinanceabilityBridge.lean	791	recognised_not_financeable	lines.inputCost t	running cost only
ComputeCompetitionWelfare.lean	350	competition_not_viability	b.inputCost t	running cost only
ComputeControllerPrivateBenefits.lean	300	fee_incidence_dated	lines.inputCost t	running cost only
ComputeEquilibriumViability.lean	852	owrv_constant_regression	b.inputCost t	running cost only
ComputeEquilibriumViability.lean	1690	boundaries_wave10	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeEquityIssueClearing.lean	310	proceeds_identity	bgt.inputCost t	running cost only
ComputeEscrowReserveWaterfall.lean	575	conservation_across_containers	X.budget.inputCost t	running cost only
ComputeEscrowReserveWaterfall.lean	618	escrow_not_reserve	budget.inputCost 0	running cost only
ComputeFeasibleStateInvariant.lean	385	feasible_projection_regressions	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only
ComputeFirmBudgetPath.lean	158	budget_identity	b.inputCost t	running cost only
ComputeFirmBudgetPath.lean	175	horizon_accounting	b.inputCost t	running cost only
ComputeFirmBudgetPath.lean	307	distributions_bounded	b.inputCost t	running cost only
ComputeFirmBudgetPath.lean	321	capex_funded	b.inputCost t + b.maintenance t	running cost only
ComputeFirmBudgetPath.lean	411	payout_unfunds_path	b.inputCost t	running cost only
ComputeFirmBudgetPath.lean	444	reserve_double_count	b.inputCost t	running cost only
ComputeGovernanceAppeals.lean	427	appeal_financing	lines.inputCost t	running cost only
ComputeIndustryGE.lean	68	outputs_clear	M / unitCost q a	running cost only
ComputeInvestmentFundingClearing.lean	373	insolvency_boundary	b.inputCost t	running cost only
ComputeInvestmentFundingClearing.lean	418	cheap_equity_not_cheap_capacity	ComputeCapitalTransition.resourceCost A α β K0 θ lam h t	running cost only
ComputeMarketClearingMap.lean	627	clearing_spending_share	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K ctx.labour	full share
ComputeProjectViabilityPath.lean	402	constant_case_1139	b.inputCost t	running cost only
ComputeSystemViability.lean	452	owrv_bridge_system	(sysBudget b R).inputCost t	running cost only
Connect1811_1812.lean	305	factor_exhaustionCD	rentCCD p t z * z.Kc	full share
Connect1811_1812.lean	712	headline_PARTIAL	rentCCD p t z * z.Kc	full share
DatedJointExistence.lean	686	canonical_m_leg_iff	(toCanonical par entryCost sectorTech z).div * (toCanonical par entryCost sectorTech z).x i	full share, rent paid to a named receiver: (toCanonical par entryCost sectorTech z).m i
DeterministicEndogenousEquilibrium.lean	634	regression1256Boundaries	γ * Y	full share
DividendWageDerivationJoint.lean	100	dividend_wage_from_one_state_supplied_bundle	ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C * C	full share
DynamicComputeEquilibriumState.lean	618	register_budget_book_coherence	s.budget.inputCost t	running cost only
DynamicOperatorMarketClearing.lean	238	net_eq_rent	(E.p t - c j t) * E.x j t	full share
DynamicOperatorMarketClearing.lean	301	clearing_not_reproduction	b.inputCost t	running cost only
ESCBookBudgetDynamics.lean	406	receipts_from_clearing	q.p * q.C	full share
ESCBookBudgetDynamics.lean	716	regressions	lines.inputCost t	running cost only
ESCDerivedComputeFinanceEquilibrium.lean	367	equilibrium_accounting	e.operatingCost	unsure
ESCDerivedComputeFinanceEquilibrium.lean	1102	headline_witness	witnessEsc.operatingCost	unsure
ESCDerivedComputeFinanceEquilibrium.lean	1125	he_drop_NEGATIVE	witnessEscBad.operatingCost	unsure
ESCIntegratedSettlementEquilibrium.lean	227	package_receipts_split	pkg.quantities.p * pkg.quantities.C	full share
ESCIntegratedSettlementEquilibrium.lean	332	package_equilibrium_accounting	pkg.equilibrium.operatingCost	unsure
ESCIntegratedSettlementEquilibrium.lean	397	package_funding_identity	pkg.quantities.inputBill	running cost only
ESCIntegratedSettlementEquilibrium.lean	418	package_distribution_residual	pkg.quantities.inputBill	running cost only
ESCIntegratedSettlementEquilibrium.lean	436	package_successor_cash	pkg.quantities.inputBill	running cost only
ESCIntegratedSettlementEquilibrium.lean	655	esc_integrated_settlement_equilibrium	pkg.quantities.inputBill	running cost only
EconomicEventRecognition.lean	435	package_receipts_from_clearing	pkg.quantities.p * pkg.quantities.C	full share
EconomicEventRecognition.lean	690	negative_imperfect_gates_shortfall	salesOf pkg	full share
EconomicEventRecognition.lean	718	economic_event_recognition	pkg.quantities.p * pkg.quantities.C	full share
EndToEndEconomicCaseStudy.lean	207	ready_iff	e.dividendPool	unsure
EndToEndEconomicCaseStudy.lean	252	dividend_eq	e.dividendPool	unsure
EndToEndEconomicCaseStudy.lean	304	household_budget	e.dividendPool	full share, rent paid to a named receiver: e.consumption + e.saving
EndToEndEconomicCaseStudy.lean	448	ready_case_field_projection_bundle	e.dividendPool	unsure
EndToEndEconomicCaseStudy.lean	758	case_witness	witnessEconomy.dividendPool	unsure
EndogenousComputeSubscriptions.lean	169	subscriptions_endogenous	pp * CRRAComputeHouseholds.computeDemand σ θ pp e	full share
EndogenousDateConsistency.lean	697	derived_selection_exists	GoodsComputeResourceConstraint.resourceCostOf par.q par.a	running cost only
EndogenousDateConsistency.lean	697	derived_selection_exists	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K	full share
EndogenousDateConsistency.lean	900	domain_conditions_necessary	γ * Y	full share
EndogenousDateConsistency.lean	1001	consistency_regressions	par.γ * outputAt par s sel / par.θ	full share
EndogenousDateConsistency.lean	1414	hspend_necessary_same_witness	par.γ * outputAt par s sel / par.θ	full share
EndogenousFactorAndGoodsPrices.lean	539	vector_clearing_identities	p * C	running cost only
EndogenousFactorAndGoodsPrices.lean	539	vector_clearing_identities	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
EndogenousFactorAndGoodsPrices.lean	627	derived_vector_prices	p * C	running cost only
EndogenousFactorAndGoodsPrices.lean	627	derived_vector_prices	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
EndogenousFactorPriceClearing.lean	253	clearing_identities	(p - JointComputeFactorChoice.unitCost q a) * C	full share, rent paid to a named receiver: cons + invG
EndogenousFactorPriceClearing.lean	253	clearing_identities	p * C	full share
EndogenousFactorPriceClearing.lean	253	clearing_identities	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
EndogenousFactorPriceClearing.lean	470	clearing_of_price	JointComputeFactorChoice.unitCost q a * FirmOptimalComputeDemand.Cstar A α γ K L p	running cost only
EndogenousFactorPriceClearing.lean	525	slack_clearing_joint	p * C	running cost only
EndogenousFiniteHorizonExistence.lean	423	acceptance_tests_wave11	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C / par.θ	full share
EndogenousFiniteHorizonExistence.lean	580	boundaries_wave11	γ * Y	full share
EndogenousIncomeExpenditureSaving.lean	198	income_aggregate	D	full share, rent paid to a named receiver: ∑ i, par.μ i * incomeOf par s L C D i
EndogenousIncomeExpenditureSaving.lean	234	savings_nonneg_identity	D	full share, rent paid to a named receiver: expenditureOf par s L C D Rg + savingsAgg par s L C D Rg
EndogenousIncomeExpenditureSaving.lean	442	distribution_meets_spending	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C	full share
EndogenousIncomeExpenditureSaving.lean	540	income_clause_equality	s.budget.distributions t	full share, rent paid to a named receiver: ctx.expenditure + ctx.savings
EndogenousIncomeExpenditureSaving.lean	616	distribution_cannot_absorb	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C / par.θ	full share
EndogenousIncomeExpenditureSaving.lean	717	distribution_meets_spending_witness	DynamicComputeEquilibriumState.witnessParamsFin1.γ * ComputeAugmentedProduction.Y	full share
EndogenousInvestmentDemand.lean	79	endogenous_investment_demand_coordinates_supplied_bundle	ComputeCapitalTransition.resourceCost A α β K0 θ lam h t	running cost only
EndogenousLabourAndHours.lean	473	wage_rent_consistency	ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C * C	full share
EndogenousPriceClearingJoint.lean	94	endogenous_price_clearing_joint	(p - JointComputeFactorChoice.unitCost q a) * C	full share, rent paid to a named receiver: cons + invG
EndogenousPriceClearingJoint.lean	94	endogenous_price_clearing_joint	GoodsComputeResourceConstraint.resourceCostOf q a C	running cost only
EndogenousPriceClearingJoint.lean	94	endogenous_price_clearing_joint	p * C	full share
EndogenousPriceClearingJoint.lean	94	endogenous_price_clearing_joint	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
EndogenousReproducingEconomy.lean	167	endogenous_reproduction	(1 - γ) * Y A α γ econ.eq.K 1 econ.eq.C	full share
EndogenousReproducingEconomy.lean	240	acceptance_tests	(1 - γ) * Y A α γ econ.eq.K 1 econ.eq.C	full share
EndogenousReproducingEconomy.lean	552	welfare	uc * c'	running cost only
EnergyComputeOwnership.lean	90	funded_resource_identity	p.operatingCost	unsure
EscFinancedProject.lean	105	esc_budget_identity	lines.inputCost t	running cost only
EscFinancedProject.lean	115	esc_net	lines.inputCost t	running cost only
EscFinancedProject.lean	236	unrecognised_cannot_fund	lines.inputCost t	running cost only
EscReplacementAndDistribution.lean	151	esc_net_operating	lines.distributions t	unsure
EscReplacementAndDistribution.lean	162	cumulative_net	lines.distributions s	unsure
EscReplacementAndDistribution.lean	182	replacement_funded_from_receipts	lines.distributions s	unsure
EscReplacementAndDistribution.lean	266	payout_before_reserve_unfunds	lines.distributions t	unsure
EscReplacementAndDistribution.lean	346	esc_project_milestone	lines.distributions s	unsure
EulerGovernanceTVC1809.lean	234	ballot_weighted_income	dividend par t z	full share, rent paid to a named receiver: ∑ i, z.x i * income par t z i
EulerGovernanceTVC1809.lean	439	euler_governance_tvc_PARTIAL	dividend par t z	full share, rent paid to a named receiver: ∑ j, z.x j * income par t z j
EulerGovernanceTVC1809.lean	489	headline_witness	dividend CanonicalBridge1804.witnessPar2 0 witnessStateEqual	full share, rent paid to a named receiver: ∑ j, witnessStateEqual.x j * income CanonicalBridge1804.witnessPar2 0 witnessStateEqual j
EulerGovernanceTVC1809.lean	568	witness_concrete	dividend witnessPar 0 witnessState	unsure
FactorPricesDerived.lean	66	factor_prices_derived	p * C	full share
FinanceInstitutionConsistencyMap.lean	132	recognition_residual_nonzero_NEGATIVE	q.p * q.C	full share
FirmBestResponseCorrespondence.lean	89	firm_best_response_coordinates_supplied_bundle	e.capPrice * ch.replacement	unsure
FirmComputeInvestmentFunding.lean	248	derived_investment_terms	ComputeCapitalTransition.resourceCost A α β K0 θ lam h t	running cost only
FirmComputeInvestmentFunding.lean	290	unfunded_capex_insolvent	b.inputCost t	running cost only
FirmOperatorJointOptimality.lean	272	joint_pinned	e.capPrice * ch.replacement	unsure
FirmOperatorJointOptimality.lean	419	joint_exists_of_interval	e.capPrice * ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t	unsure
FundingPortfolioAndGoodsClosure.lean	187	goods_identity_iff_alloc_required	resource	full share
FundingPortfolioAndGoodsClosure.lean	223	theta_lt_gamma_no_closure	resource	full share
GeneralProductionTechnology.lean	894	compute_augmented_cited	ComputeAugmentedProduction.rC A α γ K L C * C	full share
GeneralReproductiveViabilityCapstone.lean	104	general_reproductive_viability_bridge_PARTIAL	(1 - γ) * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C	full share
GeneralReproductiveViabilityCapstone.lean	181	witness_concrete	1 * econ.eq.C	unsure
GeneralShocks.lean	67	general_shocks_clearing_PARTIAL	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
GeneralShocks.lean	172	headline_witness	ComputeAugmentedProduction.rC (headlineWitnessEconomy.tech.A (h t))	full share
GoodsComputeResourceConstraint.lean	128	resource_identity	netOutput A α γ K L C q a	running cost only
GoodsComputeResourceConstraint.lean	140	resource_cost_identity_of_supplied_prices	M	running cost only
GoodsComputeResourceConstraint.lean	157	net_le_gross	netOutput A α γ K L C q a	running cost only
GoodsComputeResourceConstraint.lean	170	gamma_zero_recovers	resourceCostOf q a C	running cost only
GoodsComputeResourceConstraint.lean	221	net_at_optimal_demand	(1 - γ) * Y A α γ K L	full share
GoodsComputeResourceConstraint.lean	243	compute_not_free	unitCost q a * C	running cost only
GoodsComputeResourceConstraint.lean	260	resource_cost_identity_of_supplied_prices_witness	inputDiversion (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1	running cost only
GoodsComputeResourceConstraint.lean	278	resource_cost_identity_of_supplied_prices_NEGATIVE_dropping_hp	inputDiversion (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1	running cost only
GoodsIssuanceAccounting1800.lean	38	sum_consumption	z.div	full share, rent paid to a named receiver: ∑ i, z.c i
GoodsIssuanceAccounting1800.lean	92	goods_issuance_accounting_PARTIAL	z.div	full share, rent paid to a named receiver: ∑ i, z.c i
HeterogeneousHouseholdWelfare.lean	558	cited_heterogeneity_bundle	p * CRRAComputeHouseholds.computeDemand σ θ p e	full share
HouseholdBestResponseCorrespondence.lean	214	householdDemandBR_singleton_continuous	p * HouseholdComputeDemand.computeDemand θ p e	full share
HouseholdBestResponseCorrespondence.lean	294	householdDemandBR_on_priceBox	p * HouseholdComputeDemand.computeDemand θ p e	full share
HouseholdBestResponseCorrespondence.lean	340	crraDemandBR_membership	p * CRRAComputeHouseholds.computeDemand σ θ p e	full share
HouseholdBestResponseCorrespondence.lean	662	householdDemandBR_singleton_witness	1 * HouseholdComputeDemand.computeDemand (1 / 2 : ℝ) 1 1	full share
HouseholdComputeDemand.lean	107	demand_derived	p * c'	full share
HouseholdComputeDemand.lean	174	aggregate_spending	p * computeDemand θ p (con A α β K0 h i t)	full share
HouseholdComputeDemand.lean	294	demand_derived_witness	2 * c'	full share
HouseholdComputeDemand.lean	311	demand_derived_NEGATIVE_dropping_theta_lt_one	2 * c'	full share
HouseholdDecisionCorrespondence.lean	33	headline	p * CRRAComputeHouseholds.computeDemand σ θ p e	full share
HouseholdDecisionCorrespondence.lean	56	witness_concrete	1 * CRRAComputeHouseholds.computeDemand 2 (1 / 2) 1 10	full share
IncompleteMarketsComputeGE.lean	141	equilibrium_exists_restricted	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
IntertemporalBudgetConsistency.lean	38	headline	(ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost	running cost only
JointConsumptionLabourPortfolio.lean	164	joint_argmax_of_compatibility	p * x.compute	full share
JointConsumptionLabourPortfolio.lean	500	joint_argmax_bundle_leg	p * c'	full share
JointConsumptionLabourPortfolio.lean	535	crra_bundle_at_expenditure	p * CRRAComputeHouseholds.computeDemand σ θ p e	full share
JointGoodsLabourComputeClearing.lean	147	joint_clearing_consistent	NetOutputAfterComputeCosts.inputDiversion q a C	running cost only
JointGoodsLabourComputeClearing.lean	147	joint_clearing_consistent	p * C	running cost only
JointGoodsLabourComputeClearing.lean	147	joint_clearing_consistent	γ * Y A α γ K L C	full share
JointGoodsLabourComputeClearing.lean	181	walras_redundancy	resourceCostOf q a C	running cost only
JointGoodsLabourComputeClearing.lean	197	price_regimes	p * C - resourceCostOf q a C	running cost only
JointGoodsLabourComputeClearing.lean	232	existence_conditional	(1 - γ) * Y A α γ K L C	full share
JointGoodsLabourComputeClearing.lean	316	joint_clearing_consistent_witness	netOutput 1 (1 / 4) (1 / 2) 1 1 1	running cost only
JointGoodsLabourComputeClearing.lean	345	joint_clearing_consistent_NEGATIVE_dropping_hp	netOutput 1 (1 / 4) (1 / 2) 1 1 1	running cost only
LifecycleHouseholdEconomy.lean	371	income_decomposition	dividend e	full share, rent paid to a named receiver: incomeAt e 0
LifecycleHouseholdEconomy.lean	512	retirement_adequacy	dividend e	full share, rent paid to a named receiver: retirementResources e c
MarketClearingResidualMap.lean	131	market_clearing_residual_map_bridge	JointComputeFactorChoice.unitCost par.q par.a * C	running cost only
MarketClearingResidualMap.lean	131	market_clearing_residual_map_bridge	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K sel.L C	full share
MarketClearingResidualMap.lean	217	claim_residual_not_discharged_at_tuple_NEGATIVE	JointComputeFactorChoice.unitCost par.q par.a * C	running cost only
MarketClearingResidualMap.lean	217	claim_residual_not_discharged_at_tuple_NEGATIVE	par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K sel.L C	full share
MultiSectorDerivedCoordinates.lean	81	multi_sector_derived_coordinates_PARTIAL	p * C	running cost only
MultiSectorDerivedCoordinates.lean	81	multi_sector_derived_coordinates_PARTIAL	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
MultiSectorDerivedCoordinates.lean	184	headline_witness	GoodsComputeResourceConstraint.netOutput 1 (1 / 2) (1 / 4) 1 1 1	running cost only
MultiSectorJointEquilibrium.lean	94	multi_sector_joint_equilibrium_bridge_supplied_bundle	p * C	running cost only
MultiSectorJointEquilibrium.lean	94	multi_sector_joint_equilibrium_bridge_supplied_bundle	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
MultiSectorMarketClearing.lean	33	headline	GoodsComputeResourceConstraint.netOutput A α γ K L C q a	running cost only
MultiSectorMarketClearing.lean	48	oversplit_NEGATIVE	GoodsComputeResourceConstraint.netOutput 1 (1 / 4) (1 / 4) 1 1 C	running cost only
MultiSectorMarketClearing.lean	84	witness_concrete	GoodsComputeResourceConstraint.netOutput 1 (1 / 4) (1 / 4) 1 1 C	running cost only
MultiSectorPostWageStability.lean	323	canonical_tuple_sector_income	(z t).div * (z t).x i	full share, rent paid to a named receiver: (z t).m i
NetOutputAfterComputeCosts.lean	122	net_eq_gross_sub_resource	rc	unsure
NetOutputAfterComputeCosts.lean	129	net_accounting_closes	ComputeCapitalTransition.resourceCost A α β K0 θ lam h t	unsure
NetOutputAfterComputeCosts.lean	147	diversion_eq_spending	∑ k, w k * (∑ j, a k * ComputeIndustryGE.out w a Mres σ j)	running cost only
NetOutputAfterComputeCosts.lean	173	no_double_deduction	inputDiversion w a C	running cost only
NetOutputAfterComputeCosts.lean	188	resource_share_iff	rc ≤ γ * Y A α γ K L C	unsure
NetOutputAfterComputeCosts.lean	213	net_at_euler	(rC A α γ K L C * C - rc)	unsure
NetworkClearingAndBottlenecks.lean	223	clearing_total_rent	∑ j : J, E.rent j * chain.capacity j	unsure
NetworkClearingAndBottlenecks.lean	416	rent_split_not_pinned_NEGATIVE	∑ j : J, E₁.rent j * chain.capacity j	unsure
NetworkClearingAndBottlenecks.lean	515	cited_propagation_and_local	CostBasedComputeDispatch.dispatchCost c x	running cost only
NetworkClearingAndBottlenecks.lean	515	cited_propagation_and_local	∑ j : J, TiedBottleneckRentAllocation.capacityRent c a μ lam j * cap j	unsure
NetworkClearingAndBottlenecks.lean	605	witness_two_node	∑ j : Fin 2, E₁.rent j * twoNodeChain.capacity j	unsure
NetworkClearingAndBottlenecks.lean	727	clearing_headline_witness	∑ j : Fin 2, E₁.rent j * twoNodeChain.capacity j	unsure
OperatorSupplyAttainability.lean	387	heterogeneous_interval_exact	∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j	unsure
PartialDepreciationStochasticJoint.lean	52	partial_depreciation_stochastic_PARTIAL	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
PartialDepreciationStochasticJoint.lean	134	headline_witness	ComputeAugmentedProduction.rC (witnessE.tech.A (h t)) witnessE.α witnessE.γ (witnessE.K h t) (witnessE.L h t) (witnessE.C h t) * witnessE.C h t	full share
PostShockComputeRecovery.lean	298	reserve_refill_tradeoff	b.inputCost t	running cost only
PostWageAggregateDemand.lean	121	demand_decomposition	s.rentPool	unsure
PostWageAggregateDemand.lean	170	post_wage_aggregate_demand	s.rentPool	unsure
PostWageDynamicEquilibriumCapstone.lean	459	supplied_infinite_economy_bridge_corollary	E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t)	full share
PostWageDynamicEquilibriumCapstone.lean	532	headline_bridge_witness	E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t)	full share
PostWageESCSettlementEquilibrium.lean	48	supplied_esc_bridge_corollary	pkg.quantities.inputBill	running cost only
PostWageESCSettlementEquilibrium.lean	67	single_leg_failures_NEGATIVE	({ ESCIntegratedSettlementEquilibrium.witnessPackage with quantities := { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities with distributions := 100 } }).quantities.inputBill	running cost only
PostWageESCSettlementEquilibrium.lean	149	headline_bridge_witness	ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.inputBill	running cost only
PriceGate.lean	71	m48_gate_PARTIAL	(p - JointComputeFactorChoice.unitCost q a) * C	unsure
PriceGate.lean	165	headline_witness	(p - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * C	unsure
ProductionSavingDecision1811.lean	79	headline_PARTIAL	ComputeAugmentedProduction.rC A alpha gamma K L Kc * Kc	full share
ProductionSavingDecision1811.lean	123	headline_witness	ComputeAugmentedProduction.rC 1 (1 / 2) (1 / 2) 1 16 1 * 1	full share
ProductiveComputeEquilibrium.lean	142	reproduction_identities	uc * eq.C	running cost only
ProductiveComputeEquilibrium.lean	142	reproduction_identities	lam * (γ * Y A α γ eq.K 1 eq.C) / ph	unsure
ProductiveComputeEquilibrium.lean	197	boundaries	savings + retained < invG + uc * eq.C	running cost only
ProductiveComputeEquilibrium.lean	197	boundaries	unitCost q a * eq.C	running cost only
ReturnsGeneratedNotSupplied.lean	68	returns_generated_not_supplied_PARTIAL	ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C * C	full share
Scarcity1320Compose.lean	67	scarcity_clearing_exists	p * C	full share
Scarcity1320Compose.lean	67	scarcity_clearing_exists	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
Scarcity1320Compose.lean	67	scarcity_clearing_exists	(p - JointComputeFactorChoice.unitCost q a) * C	unsure
Scarcity1320Compose.lean	138	headline_witness	p * C	full share
Scarcity1320Compose.lean	138	headline_witness	(1 / 2) * ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1 C	full share
Scarcity1320Compose.lean	138	headline_witness	(p - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * C	unsure
StateContingentContractFormation.lean	421	budget_from_recognised	pkg.lines.inputCost t	running cost only
StateContingentContractFormation.lean	552	formation_from_recognised_states	pkg.lines.inputCost t	running cost only
StationaryDistributionComputeGE.lean	171	stationary_aggregates_exist	StationaryAggregates μ bill	unsure
StationaryDistributionComputeGE.lean	537	stationary_aggregates_of_stochGE	StationaryAggregates μ (fun s => ComputeAugmentedProduction.rC (E.tech.A s) E.α E.γ (E.K (fun _ => s) 0) (E.L (fun _ => s) 0) (E.C (fun _ => s) 0) * E.C (fun _ => s) 0)	full share
StationaryIntegratedPath.lean	207	stationary_balances	par.γ * outputAt par st.sStar st.sel	full share
StationaryIntegratedPath.lean	257	stationary_identification	par.γ * outputAt par st.sStar st.sel	full share
StationaryPartialDepreciationComputeGE.lean	409	reproduction_exact_wave4	uc * eq.C	running cost only
StationaryPartialDepreciationComputeGE.lean	409	reproduction_exact_wave4	(1 - γ) * Y A α γ eq.K 1 eq.C	unsure
StationaryPartialDepreciationComputeGE.lean	461	parameter_region_boundary	γ * Y A α γ K 1 C	full share
StationaryProductiveComputePath.lean	231	stationary_clearing	(1 - γ) * Ys A α β γ uc	full share
StationaryProductiveComputePath.lean	311	compute_reproduction	lam * (γ * Ys A α β γ uc) / ph	unsure
StationaryProductiveComputePath.lean	337	reproduction_exact	ph * (lam * (γ * Ys A α β γ uc) / ph)	unsure
StationaryProductiveComputePath.lean	337	reproduction_exact	netOutput A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc) q a	running cost only
StochasticComputeDispatch.lean	377	price_state_contingent	∑ j, (lam s - c j s) * x j s	unsure
StochasticComputeSolvency.lean	367	distributions_state_contingent	(b s).inputCost t	running cost only
StochasticHouseholdFirmOptimality.lean	424	worker_owner_pathwise	ComputeAugmentedProduction.rC (E.tech.A (h' t')) E.α E.γ (E.K h' t') (E.L h' t') (E.C h' t') * E.C h' t'	full share
StochasticHouseholdFirmOptimality.lean	424	worker_owner_pathwise	p * ComputeDemandMarkovProcess.qty θ p E.demand s	unsure
StochasticJointGeneral.lean	211	stochastic_joint_general_PARTIAL	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
StochasticPartialDepreciationGeneral.lean	64	stochastic_partial_depreciation_general_PARTIAL	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
StochasticPartialDepreciationGeneral.lean	175	headline_witness	ComputeAugmentedProduction.rC (witnessStochGE.tech.A (h t)) witnessStochGE.α witnessStochGE.γ (witnessStochGE.K h t) (witnessStochGE.L h t) (witnessStochGE.C h t) * witnessStochGE.C h t	full share
StochasticProductiveComputeGE.lean	256	acceptance_tests_stochastic	ComputeAugmentedProduction.rC (econ.ge.tech.A (h t)) econ.ge.α econ.ge.γ (econ.ge.K h t) (econ.ge.L h t) (econ.ge.C h t) * econ.ge.C h t	full share
StochasticProductiveComputeGE.lean	256	acceptance_tests_stochastic	econ.p * ComputeDemandMarkovProcess.qty econ.θ econ.p econ.ge.demand s	unsure
StochasticProductiveComputeGE.lean	683	stationary_aggregates_of_assembled_economy	StationaryDistributionComputeGE.StationaryAggregates μ (fun s => ComputeAugmentedProduction.rC (econ.ge.tech.A s) econ.ge.α econ.ge.γ (econ.ge.K (fun _ => s) 0) (econ.ge.L (fun _ => s) 0) (econ.ge.C (fun _ => s) 0) * econ.ge.C (fun _ => s) 0)	full share
StochasticWorkerOwnerGEPartialDepreciation.lean	220	clearing_every_history	ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t) * E.C h t	full share
StochasticWorkerOwnerGEPartialDepreciation.lean	220	clearing_every_history	p * ComputeDemandMarkovProcess.qty θ p E.demand s	unsure
SuppliedConsistencyAudit.lean	271	boundary_signs_degenerate	tr.pmin * FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour tr.pmin	unsure
SuppliedConsistencyAudit.lean	727	crossing_price_supply_boundary	pstar * ∑ j, cap j	unsure
TiedBottleneckRentAllocation.lean	327	rent_accounting_identity	dispatchCost c x	running cost only
TiedBottleneckRentAllocation.lean	327	rent_accounting_identity	∑ j, capacityRent c a μ lam j * cap j	unsure
TransitionDividendLabour.lean	178	stationary_recovers_A1	(1 - γ₂) * ComputeAugmentedProduction.Y A₂ α₂ γ₂ K₂ L₂ C₂	unsure
ViabilityForever.lean	479	rent_covers_upkeep_dated	rent t - upkeep t	unsure
ViabilityForever.lean	553	constant_case_forever	b.inputCost t	running cost only
WalrasClearingDerivedIncomes.lean	64	walras_clearing_derived_incomes	(p - JointComputeFactorChoice.unitCost q a) * C	unsure
WalrasClearingDerivedIncomes.lean	64	walras_clearing_derived_incomes	γ * ComputeAugmentedProduction.Y A α γ K L C	full share
WalrasClearingDerivedIncomes.lean	64	walras_clearing_derived_incomes	p * C	full share
WalrasClearingDerivedIncomes.lean	107	headline_witness	(2 - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4)	unsure
WalrasClearingDerivedIncomes.lean	107	headline_witness	(1 / 2) * ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1 (1 / 4)	full share
WalrasClearingDerivedIncomes.lean	107	headline_witness	2 * (1 / 4)	full share
```

## Votes at 0caadce

Scope: `formal/CompleteLoop*.lean` only.
Files checked: 32.
Rows: 14.
Running cost only: 2.
Full share: 0.
Full share, rent paid to a named receiver: 2.
Unsure: 10.

Only two rows are goods balances with an explicit compute term.
Both charge running cost only.
The other rows are resource, investment, upkeep or household income constraints.
Full share goods balances occur inside definitions at this head.
They are not counted here because the theorem statement does not show the term.
Examples are `CompleteLoopOneChain.lean:1718`, `CompleteLoopRationed.lean:386`, `CompleteLoopSavingWorkers.lean:786` and `CompleteLoopSavingWorkers.lean:873`.

```tsv
file	line	theorem	exact compute term	label
CompleteLoopVoteCRRAChain.lean	178	CompleteLoopVoteCRRAChain.goods5	E.prod.uc * min (E.prod.D (x t 0)) (x t 1)	running cost only
CompleteLoopVoteEconomy.lean	505	CompleteLoopVoteEconomy.goods	uc E.P * min (computeAt E.P (KV E z t)) (CV E z t)	running cost only
CompleteLoopVoteCRRA.lean	239	CompleteLoopVoteCRRA.base_le_rent	baseC E x t ≤ rnC E x t	unsure
CompleteLoopVoteCRRA.lean	277	CompleteLoopVoteCRRA.I_bounds	IC E x t ≤ rnC E x t	unsure
CompleteLoopVoteCRRA.lean	299	CompleteLoopVoteCRRA.f_eq	(rnC E x t - IC E x t)	unsure
CompleteLoopVoteEconomy.lean	326	CompleteLoopVoteEconomy.inv_bounds	invAt E z t s ≤ rentC E.P s.2 s.1	unsure
CompleteLoopVoteEconomy.lean	375	CompleteLoopVoteEconomy.IV_bounds	IV E z t ≤ rnV E z t	unsure
CompleteLoopVoteExistence.lean	225	CompleteLoopVoteExistence.box_facts	IV E z t ≤ rnV E z t	unsure
CompleteLoopVoteWitness.lean	328	CompleteLoopVoteWitness.useful_zero	(wE r).bc * (computeAt (wE r).P (KV (wE r) z 1) - (1 - (wE r).dc) * CV (wE r) z 0) ≤ rnV (wE r) z 0	unsure
CompleteLoopVoteCRRAWitness.lean	439	CompleteLoopVoteCRRAWitness.useful_zero5	(cE r).bc * ((cE r).prod.D (x 1 0) - (1 - (cE r).dc) * x 0 1) ≤ rnC (cE r) x 0	unsure
CompleteLoopJoins.lean	625	CompleteLoopJoins.w4_rent_upkeep	q * δB ≤ rent P (compK P t)	unsure
CompleteLoopRationed.lean	220	CompleteLoopRationed.rationed_equilibrium	q * δB ≤ rent P (L t)	unsure
CompleteLoopVoteEffects.lean	90	CompleteLoopVoteEffects.incNext_eq	xV E z (t + 1) j * (E.P.α - z (t + 1) 1 * E.lam (t + 1) + E.P.γ) … - xV E z (t + 1) j * (uc E.P * capNext E z t θ + IV E z (t + 1))	full share, rent paid to a named receiver: household j
CompleteLoopVoteCRRAChain.lean	453	CompleteLoopVoteCRRAChain.incNextC_eq	xC E x (t + 1) j * (E.prod.α - x (t + 1) 2 * E.lam (t + 1) + E.prod.γ) … - xC E x (t + 1) j * (E.prod.uc * capNextC E x t θ + IC E x (t + 1))	full share, rent paid to a named receiver: household j
```

## Definitions and structure fields

Scope: a goods or resource balance written in a `def` or a structure field.
Main base: `054b102`.
CompleteLoop base: `56bbc4d0`.
Predicate-only references are excluded.
Component definitions with no balance equation are excluded.
One row is one distinct compute term in one balance.
Header column: yes means the file header already says the rent goes to nobody.
No means a full-share or unsure term and the header does not say that.
Not needed means running cost only or a named receiver.

### Main at 054b102

Rows: 11.
Running cost only: 6.
Full share: 0.
Full share, rent paid to a named receiver: 2.
Not a compute rent term: 3.
Unsure: 0.
Header yes: 0. Header no: 0. Header not needed: 11.

```tsv
source	file	line	definition or field	exact compute term	label	header says rent goes to nobody
main	CanonicalJointTuple.lean	319	DateEquilibrium.goods_clearing	z.invC	not a compute rent term	not needed
main	ComputeMarketClearingMap.lean	192	excessDemand	GoodsComputeResourceConstraint.resourceCostOf par.q par.a C	running cost only	not needed
main	EndogenousDateConsistency.lean	287	DerivedRegime.hspend	par.γ * outputAt par s sel / par.θ	full share, rent paid to a named receiver: expenditureAt par s sel	not needed
main	EndogenousDateConsistency.lean	291	DerivedRegime.hallocReq	GoodsComputeResourceConstraint.resourceCostOf par.q par.a (computeQty par s sel.L)	running cost only	not needed
main	EndogenousFactorAndGoodsPrices.lean	722	DerivedPricePackage.euler	p * C	running cost only	not needed
main	EndogenousFactorAndGoodsPrices.lean	725	DerivedPricePackage.spending_share	γ * ComputeAugmentedProduction.Y A α γ K L C	full share, rent paid to a named receiver: Mh	not needed
main	FiniteHorizonComputeEquilibriumExistence.lean	257	DateConsistency.attainable	GoodsComputeResourceConstraint.resourceCostOf par.q par.a (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p)	running cost only	not needed
main	FundingPortfolioAndGoodsClosure.lean	137	allocRequired	resource	not a compute rent term	not needed
main	GoodsComputeResourceConstraint.lean	117	ResourceFeasible.exhausts	resourceCostOf q a C	running cost only	not needed
main	HouseholdOptimalityBinding.lean	216	Binding.demand_bound	JointComputeFactorChoice.unitCost par.q par.a * HouseholdComputeDemand.computeDemand par.θ (JointComputeFactorChoice.unitCost par.q par.a) (expenditureAt par s sel)	running cost only	not needed
main	JointConsumptionLabourPortfolio.lean	141	Feasible	p * x.compute	not a compute rent term	not needed
```

Reasons for the three reclassified rows:
`CanonicalJointTuple.goods_clearing`: `invC` is investment in compute.
`FundingPortfolioAndGoodsClosure.allocRequired`: `resource` is an input, described in the file as the resource cost of compute.
`JointConsumptionLabourPortfolio.Feasible`: a household's own budget.

### CompleteLoop at 56bbc4d0

Files checked: 37.
Rows: 13.
Running cost only: 6.
Full share: 7.
Full share, rent paid to a named receiver: 0.
Unsure: 0.
Header yes: 0. Header no: 7. Header not needed: 6.

```tsv
source	file	line	definition or field	exact compute term	label	header says rent goes to nobody
complete-loop	CompleteLoopChainCRRA.lean	98	CRRAChainAt	uc P * computeAt P (L t)	running cost only	not needed
complete-loop	CompleteLoopHours.lean	930	HoursProps	E.P.γ * YH E (L t)	full share	no
complete-loop	CompleteLoopHours.lean	1093	HoursChainAt	(clearPC (atL E.P (LN E (L t))) (L t)).1 * (clearPC (atL E.P (LN E (L t))) (L t)).2	full share	no
complete-loop	CompleteLoopHoursMarket.lean	185	MarketProps	uc E.P * min (computeAt (atL E.P (NM E K C τ)) K) C	running cost only	not needed
complete-loop	CompleteLoopHoursMarket.lean	185	MarketProps	rentM E K C τ	full share	no
complete-loop	CompleteLoopOneChain.lean	1719	OneChainAt	(clearPC E.P (L t)).1 * (clearPC E.P (L t)).2	full share	no
complete-loop	CompleteLoopProduction.lean	419	ProdProperties	uc P * computeAt P (path t).econ.K	running cost only	not needed
complete-loop	CompleteLoopRationed.lean	388	RationedChainAt	(clearPC P (L t)).1 * (clearPC P (L t)).2	full share	no
complete-loop	CompleteLoopSavingWorkers.lean	787	SavingProps	(clearPC P (Kw P ℓ lam t)).1 * (clearPC P (Kw P ℓ lam t)).2	full share	no
complete-loop	CompleteLoopSavingWorkers.lean	875	SavingChain	(clearPC P (Kw P ℓ (lamI u x0 d) t)).1 * (clearPC P (Kw P ℓ (lamI u x0 d) t)).2	full share	no
complete-loop	CompleteLoopVoteChain.lean	97	VoteChain	uc E.P * min (computeAt E.P (KV E z t)) (CV E z t)	running cost only	not needed
complete-loop	CompleteLoopVoteCRRAChain.lean	336	VoteChain5	E.prod.uc * min (E.prod.D (x t 0)) (x t 1)	running cost only	not needed
complete-loop	CompleteLoopVoteHours.lean	490	HoursDate	E.prod.uc * min (E.prod.D (x t 0)) (x t 1)	running cost only	not needed
```

Note: `CompleteLoopHours` names the rent gap in its header from `9478565` on.

## CI

The authenticated GitHub helper was used for the run data.
No listed head failed.
No first failing module exists.
Cancelled and in progress are not failures.

```tsv
head	run	result
75742f2	51113829585	success
dec943d	51113996975	success
7c159c3	51169432380	success
0caadce	51169016050	success
96eec65	51167758580	success
b77bf3d	51165017198	success
c4cfb61	51223076973	cancelled
ae1878f	51222086873	success
9478565	51222527089	success
c6e9597	51223233115	success
56bbc4d	51223157370	success
e0c5bdb	51225074578	success
0ae0302	51225111434	success
b99f9ff	51224371433	success
4edd7aa	51268321561	in progress
9ba4b42	51268446435	in progress
3bbe1c3	51270745893	in progress
e1f6a8e	51270895582	in progress
20651d9	51272800106	in progress
```
