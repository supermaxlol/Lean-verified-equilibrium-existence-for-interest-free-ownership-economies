# Levy and capacity census

Scopes: main at `054b102` (all `formal/*.lean`), and `formal/CompleteLoop*.lean` at `20651d9`, `940b131` and `fe47042`.
Table A scope: declaration statements and fields, comments and proofs excluded, in a goods balance, settlement, budget, balance, clearing, chain or income declaration, with a levy, upkeep, funding, maintenance or administration-cost term. One row is one distinct exact term line in one declaration. The `FirmComputeInvestmentFunding.Funding` predicate is excluded because it is a funding condition, not a levy, upkeep, funding or maintenance amount.
Table A labels: `more than administration cost` includes the maintenance action funding term, which is four times administration cost, and explicit multiples of `adminCost`. `equals administration cost` is an `adminCost` term itself in a budget equation. `given number` is a supplied rate, rule, field or number. `unsure` means the statement does not state the relation to administration cost.
Table B scope: one row per economy, parameter or state declaration where compute capacity appears as `cap`, `capacity`, `computeCapacity` or `Kc`.
Header column: yes only when the file header states the labelled relation or regime, not when it merely mentions the word.

## Table A: levy, upkeep, funding and maintenance terms

Rows: 425.
- main 054b102: 260 rows; equals administration cost 12; given number 175; more than administration cost 7; unsure 66; header yes 127, header no 133.
- 20651d9: 64 rows; equals administration cost 5; given number 30; more than administration cost 29; header yes 36, header no 28.
- 940b131: 60 rows; equals administration cost 5; given number 29; more than administration cost 26; header yes 36, header no 24.
- fe47042: 41 rows; equals administration cost 2; given number 11; more than administration cost 28; header yes 16, header no 25.
- All scopes: equals administration cost 24; given number 245; more than administration cost 90; unsure 66; header yes 215, header no 210.

```tsv
scope	file	line	declaration	exact term	label	header says so
main 054b102	formal/CanonicalEconomicState.lean	365	coherent_register_book	s.budget.wages s.date - s.budget.maintenance s.date -	given number	no
main 054b102	formal/ComputeAuditBudgetEquilibrium.lean	330	audit_budget_financed	- (lines.maintenance t + auditSpend m (requiredAudit m))	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	217	BudgetConsistent	+ s.budget.maintenance t) + s.budget.capex t	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	262	walras_identity	+ s.budget.maintenance t) + s.budget.capex t	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	379	walras_inequality	+ s.budget.maintenance t) + s.budget.capex t ∧	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	459	budget_consistency_telescope	+ (σ 0).budget.maintenance t + (σ 0).budget.capex t	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	475	budget_consistency_telescope	- (σ 0).budget.maintenance t - (σ 0).budget.capex t	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	505	budget_consistency_telescope	+ X.budget.maintenance t + X.budget.capex t	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	747	par_accounting_breaks_walras	+ s.budget.maintenance t) + s.budget.capex t →	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	776	par_accounting_breaks_walras	+ s.budget.maintenance t) + s.budget.capex t + g →	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	828	par_accounting_breaks_walras	- budget.maintenance 0 - budget.capex 0 →	given number	no
main 054b102	formal/ComputeBudgetWalrasConsistency.lean	893	income_clause_dropped_walras_positive_NEGATIVE	+ s.budget.maintenance t) + s.budget.capex t)	given number	no
main 054b102	formal/ComputeClaimsFinanceabilityBridge.lean	541	audit_budget_in_frontier	< b.inputCost t + b.wages t + b.maintenance t + b.capex t	given number	no
main 054b102	formal/ComputeClaimsFinanceabilityBridge.lean	707	regressions	(∀ t, lines.inputCost t + lines.wages t + lines.maintenance t	given number	no
main 054b102	formal/ComputeClaimsFinanceabilityBridge.lean	799	recognised_not_financeable	(∀ t, s ≤ lines.inputCost t + lines.wages t + lines.maintenance t	given number	no
main 054b102	formal/ComputeCompetitionWelfare.lean	355	competition_not_viability	b.wages t = 0 ∧ b.maintenance t = 0 ∧ b.distributions t = 0)	given number	no
main 054b102	formal/ComputeConstitutionalAmendments.lean	497	amendment_cost_incidence	({ b with maintenance :=	given number	no
main 054b102	formal/ComputeControllerPrivateBenefits.lean	308	fee_incidence_dated	- (lines.maintenance t	given number	no
main 054b102	formal/ComputeEnterpriseResolution.lean	305	zombie_continuation_cost	(reservePath upkeep : ℕ → ℝ) {s : ℝ} (hs : 0 < s)	given number	no
main 054b102	formal/ComputeEnterpriseResolution.lean	306	zombie_continuation_cost	(hstep : ∀ t, reservePath (t + 1) = reservePath t - upkeep t)	given number	no
main 054b102	formal/ComputeEnterpriseResolution.lean	307	zombie_continuation_cost	(hup : ∀ t, s ≤ upkeep t)	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	462	governanceBudget	{ b with maintenance := fun t => b.maintenance t + c t }	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	505	governance_decision_preserves_viability	({ b with maintenance :=	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	745	recovery_reenters_kernel	- b.inputCost t - b.wages t - b.maintenance t	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	861	owrv_constant_regression	- b.wages t - b.maintenance t = g) →	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	872	owrv_constant_regression	(OWRVUpkeepBridge.projectSys q (δ * B) r X	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	889	owrv_constant_regression	- (ComputeSystemViability.sysBudget b R).maintenance t = g) →	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	913	owrv_constant_regression	(OWRVUpkeepBridge.projectSys q δB r X g)).Nonempty	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	918	owrv_constant_regression	(OWRVUpkeepBridge.projectSys q (δh * B) r X	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	1855	boundaries_wave10	+ s.budget.maintenance t) + s.budget.capex t →	given number	no
main 054b102	formal/ComputeEquilibriumViability.lean	1894	boundaries_wave10	(∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b	unsure	no
main 054b102	formal/ComputeEquityIssueClearing.lean	325	proceeds_identity	- bgt.inputCost t - bgt.wages t - bgt.maintenance t	given number	yes
main 054b102	formal/ComputeEscrowReserveWaterfall.lean	582	conservation_across_containers	(X.budget.inputCost t + X.budget.wages t + X.budget.maintenance t	given number	no
main 054b102	formal/ComputeEscrowReserveWaterfall.lean	635	escrow_not_reserve	- budget.inputCost 0 - budget.wages 0 - budget.maintenance 0	given number	no
main 054b102	formal/ComputeEventRevenueLedger.lean	261	ledger_budget_join	- lines.inputCost t - lines.wages t - lines.maintenance t	given number	no
main 054b102	formal/ComputeFeasibleStateInvariant.lean	499	feasible_not_viable	(∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep	unsure	no
main 054b102	formal/ComputeFirmBudgetPath.lean	109	Budget	maintenance    : ℕ → ℝ	given number	no
main 054b102	formal/ComputeFirmBudgetPath.lean	123	net	- b.inputCost t - b.wages t - b.maintenance t	given number	no
main 054b102	formal/ComputeFirmBudgetPath.lean	146	Valid	0 ≤ b.inputCost t ∧ 0 ≤ b.wages t ∧ 0 ≤ b.maintenance t ∧	given number	no
main 054b102	formal/ComputeFirmBudgetPath.lean	160	budget_identity	- b.inputCost t - b.wages t - b.maintenance t	given number	no
main 054b102	formal/ComputeGovernanceAppeals.lean	440	appeal_financing	- (lines.maintenance t	given number	no
main 054b102	formal/ComputeInvestmentFundingClearing.lean	292	distribution_margin	(hmaint : b'.maintenance t = b.maintenance t)	given number	yes
main 054b102	formal/ComputeInvestmentFundingClearing.lean	378	insolvency_boundary	< b.inputCost t + b.wages t + b.maintenance t + b.capex t	given number	yes
main 054b102	formal/ComputeLossIncidence.lean	401	reserve_incidence_intertemporal	(hupkeep : ∀ h t, s0 ≤ ComputeProjectViabilityPath.netUpkeep (b h)	unsure	no
main 054b102	formal/ComputeProjectViabilityPath.lean	127	netUpkeep	b.maintenance t + q * required Kc δw δr δo t	given number	no
main 054b102	formal/ComputeProjectViabilityPath.lean	240	zeroBudget	maintenance := fun _ => 0	given number	no
main 054b102	formal/ComputeProjectViabilityPath.lean	347	finite_reserve_negative_upkeep	(hupkeep : ∀ t, s ≤ netUpkeep b Kc δw δr δo q t) :	unsure	no
main 054b102	formal/ComputeProjectViabilityPath.lean	409	constant_case_1139	- b.wages t - b.maintenance t = g)	given number	no
main 054b102	formal/ComputeProjectViabilityPath.lean	419	constant_case_1139	(OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty ↔	given number	no
main 054b102	formal/ComputeSupplierOwnerLossPriority.lean	120	operatingDue	b.inputCost t + b.wages t + b.maintenance t	given number	no
main 054b102	formal/ComputeSystemViability.lean	166	sysBudget	maintenance := fun t => ∑ j, (b j).maintenance t	given number	yes
main 054b102	formal/ComputeSystemViability.lean	435	kernel_empty_persistent	(hupkeep : ∀ t, s	given number	yes
main 054b102	formal/ComputeSystemViability.lean	436	kernel_empty_persistent	≤ netUpkeep (sysBudget b R) Kc δw δr δo q t) :	unsure	yes
main 054b102	formal/ComputeSystemViability.lean	464	owrv_bridge_system	- (sysBudget b R).maintenance t = g)	given number	yes
main 054b102	formal/ComputeSystemViability.lean	475	owrv_bridge_system	(OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty	given number	yes
main 054b102	formal/ComputeSystemViability.lean	479	owrv_bridge_system	(OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty) ∧	given number	yes
main 054b102	formal/ComputeSystemViability.lean	481	owrv_bridge_system	(OWRVUpkeepBridge.projectSys q (δ * B) r X ((c' - u) * B))	given number	yes
main 054b102	formal/Connect1811_1812.lean	473	fiscal_balance_bridgeCD	EndogenousFiscalAndLevySystem.budgetBalance	given number	no
main 054b102	formal/Connect1811_1812.lean	475	fiscal_balance_bridgeCD	levyRate := g.taxRate	given number	no
main 054b102	formal/Connect1811_1812.lean	478	fiscal_balance_bridgeCD	publicUpkeep := 0	given number	no
main 054b102	formal/CountervailingCapacity1871.lean	146	witness_1871	canonicalInstitutionalState.costMaintenance ≤	given number	no
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	537	automatic_stabiliser	(∀ income : ℝ, disposableOf c.levyRate c.transferAmount income =	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	538	automatic_stabiliser	income - c.levyRate * income + c.transferAmount) ∧	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	540	automatic_stabiliser	disposableOf c.levyRate c.transferAmount income₁ -	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	541	automatic_stabiliser	disposableOf c.levyRate c.transferAmount income₂ =	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	542	automatic_stabiliser	(1 - c.levyRate) * (income₁ - income₂)) ∧	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	544	automatic_stabiliser	0 < c.levyRate → c.levyRate < 1 →	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	546	automatic_stabiliser	disposableOf c.levyRate c.transferAmount income₂ <	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	548	automatic_stabiliser	0 < disposableOf c.levyRate c.transferAmount income₁ -	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	549	automatic_stabiliser	disposableOf c.levyRate c.transferAmount income₂) ∧	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	770	debt_independent_macroeconomic_stabilisation	(∀ gap : ℝ, 0 < c.levyBase →	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	771	debt_independent_macroeconomic_stabilisation	(gap ≤ c.levyRate * c.levyBase ↔ gap / c.levyBase ≤ c.levyRate)) ∧	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	773	debt_independent_macroeconomic_stabilisation	0 < c.levyRate → c.levyRate < 1 →	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	774	debt_independent_macroeconomic_stabilisation	disposableOf c.levyRate c.transferAmount income₁ -	given number	yes
main 054b102	formal/DebtIndependentMacroeconomicStabilisation.lean	775	debt_independent_macroeconomic_stabilisation	disposableOf c.levyRate c.transferAmount income₂ <	given number	yes
main 054b102	formal/DefaultFragility.lean	369	no_default_not_no_failure	(OWRVUpkeepBridge.projectSys 1 ((1 / 2) * 4) 2 0	given number	no
main 054b102	formal/DeterministicEndogenousEquilibrium.lean	708	regression1256Boundaries	(∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc	unsure	no
main 054b102	formal/DistributionalIncidenceAndLossAllocation.lean	594	cited_reserve_incidence_intertemporal	(hupkeep : ∀ h t, s0 ≤ ComputeProjectViabilityPath.netUpkeep (b h)	unsure	no
main 054b102	formal/DynamicComputeEquilibriumState.lean	633	register_budget_book_coherence	s.budget.maintenance t - s.budget.capex t -	given number	no
main 054b102	formal/DynamicOperatorMarketClearing.lean	241	net_eq_rent	- (E.budget j).wages t - (E.budget j).maintenance t	given number	no
main 054b102	formal/DynamicOperatorMarketClearing.lean	305	clearing_not_reproduction	b.wages t = 0 ∧ b.maintenance t = 0 ∧ b.distributions t = 0) :	given number	no
main 054b102	formal/DynamicOperatorMarketClearing.lean	466	stationary_equilibrium_exists_NEGATIVE_dropping_hclear	maintenance := fun _ : ℕ => (0 : ℝ)	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	179	ClearingQuantities	maintenance : ℝ	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	204	BudgetLines	maintenance : ℝ	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	222	budgetLinesOf	maintenance := q.maintenance	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	234	netOf	- l.inputCost - l.wages - l.maintenance	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	244	retainedOfLines	- l.maintenance - l.distributions	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	314	budgetOf	maintenance := fun t => (budgetLinesOf (ψ t) (q t)).maintenance	given number	no
main 054b102	formal/ESCBookBudgetDynamics.lean	727	regressions	- lines.inputCost t - lines.wages t - lines.maintenance t	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	186	SettlementHypotheses	+ pkg.quantities.maintenance	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	402	package_funding_identity	+ pkg.quantities.maintenance)	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	425	package_distribution_residual	+ pkg.quantities.maintenance)	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	444	package_successor_cash	- pkg.quantities.maintenance - pkg.quantities.capex	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	664	esc_integrated_settlement_equilibrium	+ pkg.quantities.maintenance)	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	694	esc_integrated_settlement_equilibrium	- pkg.quantities.maintenance - pkg.quantities.capex	given number	no
main 054b102	formal/ESCIntegratedSettlementEquilibrium.lean	797	witnessPackage	maintenance := 0, capex := 2, financeIn := 4,	given number	no
main 054b102	formal/EconomicEventRecognition.lean	178	zeroBudget	maintenance := fun _t : ℕ => 0	given number	no
main 054b102	formal/EndogenousComputeEvidenceQuality.lean	513	ledger_evidence_cost_composition	- lines.maintenance t - lines.capex t	given number	no
main 054b102	formal/EndogenousFiniteHorizonExistence.lean	655	boundaries_wave11	(∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc	unsure	no
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	187	FiscalSystem	levyRate : ℝ	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	190	FiscalSystem	publicUpkeep : ℝ	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	250	postLevyOf	income - levyDueOf rate exemption income	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	305	witnessSystem	levyRate := 1 / 10	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	308	witnessSystem	publicUpkeep := 20	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	365	budget_balance_identity	c.infrastructureSpending - c.publicUpkeep) ∧	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	370	budget_balance_identity	c.publicUpkeep) := by	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	469	progressive_levy_incidence	levyDueOf c.levyRate c.exemption income = 0) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	471	progressive_levy_incidence	levyDueOf c.levyRate c.exemption income =	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	472	progressive_levy_incidence	c.levyRate * (income - c.exemption)) ∧	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	474	progressive_levy_incidence	0 ≤ c.levyRate →	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	475	progressive_levy_incidence	levyDueOf c.levyRate c.exemption income₁ ≤	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	476	progressive_levy_incidence	levyDueOf c.levyRate c.exemption income₂) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	478	progressive_levy_incidence	postLevyOf c.levyRate c.exemption c.income1 -	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	479	progressive_levy_incidence	postLevyOf c.levyRate c.exemption c.income2 =	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	480	progressive_levy_incidence	(1 - c.levyRate) * (c.income1 - c.income2)) ∧	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	482	progressive_levy_incidence	postLevyOf c.levyRate c.exemption income = income) := by	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	513	transfers_and_redistribution	(transfer₁ - levyDueOf c.levyRate c.exemption c.income1) +	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	514	transfers_and_redistribution	(transfer₂ - levyDueOf c.levyRate c.exemption c.income2) =	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	516	transfers_and_redistribution	(levyDueOf c.levyRate c.exemption c.income1 +	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	517	transfers_and_redistribution	levyDueOf c.levyRate c.exemption c.income2)) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	519	transfers_and_redistribution	levyDueOf c.levyRate c.exemption income < transfer →	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	520	transfers_and_redistribution	0 < transfer - levyDueOf c.levyRate c.exemption income) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	522	transfers_and_redistribution	transfer < levyDueOf c.levyRate c.exemption income →	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	523	transfers_and_redistribution	transfer - levyDueOf c.levyRate c.exemption income < 0) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	525	transfers_and_redistribution	(c.infrastructureSpending + c.publicUpkeep ≤	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	593	fiscal_stabilisation	netRevenueOf 1 0 (c.levyRate + extra) c.taxBase =	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	594	fiscal_stabilisation	levyRevenue c + extra * c.taxBase) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	599	fiscal_stabilisation	(totalGrossRevenue c = levyRevenue c + surchargeRevenue c) := by	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	689	fiscal_governance_cap	(∀ maximum : ℝ, c.levyRate ≤ maximum → 0 ≤ c.taxBase →	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	690	fiscal_governance_cap	levyRevenue c ≤ levyRevenueOf maximum c.taxBase) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	692	fiscal_governance_cap	(levyRevenueOf c.spendingCapRate c.taxBase)	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	695	fiscal_governance_cap	levyRevenueOf c.spendingCapRate c.taxBase) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	719	endogenous_fiscal_and_levy_system	levyRevenueOf (requiredRateOf (totalSpending c) c.taxBase)	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	724	endogenous_fiscal_and_levy_system	levyRevenueOf	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	725	endogenous_fiscal_and_levy_system	(c.levyRate +	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	726	endogenous_fiscal_and_levy_system	(totalSpending c - levyRevenue c) / c.taxBase) c.taxBase =	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	730	endogenous_fiscal_and_levy_system	levyDueOf c.levyRate c.exemption income = 0) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	894	witness_concrete	(levyRevenue witnessSystem = 200) ∧	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	895	witness_concrete	(collectedOf witnessSystem.complianceRate witnessSystem.levyRate	given number	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	902	witness_concrete	(levyDueOf witnessSystem.levyRate witnessSystem.exemption	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	906	witness_concrete	(postLevyOf witnessSystem.levyRate witnessSystem.exemption	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	912	witness_concrete	postLevyOf witnessSystem.levyRate witnessSystem.exemption	unsure	yes
main 054b102	formal/EndogenousFiscalAndLevySystem.lean	919	witness_concrete	(levyRevenueOf witnessSystem.levyRate	unsure	yes
main 054b102	formal/EndogenousLoopClosure.lean	390	RetainedSettlement	+ ((maintenanceAction (instPath x0 d t)).funding : ℝ)	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	520	LoopConclusion	(fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t) ∧	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	521	LoopConclusion	(∀ t, GoodsBalance P (path t).econ ((maintenanceAction (path t).inst).funding : ℝ)	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	523	LoopConclusion	(fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t)	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	525	LoopConclusion	(fun s => ((maintenanceAction (path s).inst).funding : ℝ)) (t + 1))) ∧	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	527	LoopConclusion	+ ((maintenanceAction (path t).inst).funding : ℝ))	more than administration cost	no
main 054b102	formal/EndogenousLoopClosure.lean	529	LoopConclusion	(fun s => (path s).econ) (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t)	more than administration cost	no
main 054b102	formal/EscFinancedProject.lean	109	esc_budget_identity	- lines.inputCost t - lines.wages t - lines.maintenance t	given number	no
main 054b102	formal/EscFinancedProject.lean	118	esc_net	- lines.inputCost t - lines.wages t - lines.maintenance t	given number	no
main 054b102	formal/EscFinancedProject.lean	241	unrecognised_cannot_fund	(hout : ∀ t, s ≤ lines.inputCost t + lines.wages t + lines.maintenance t	given number	no
main 054b102	formal/EscFinancedProject.lean	358	competitive_receipts	(hop : ∀ t, lines.inputCost t + lines.wages t + lines.maintenance t = c)	given number	no
main 054b102	formal/EscReplacementAndDistribution.lean	113	operatingSurplus	- lines.maintenance t	given number	no
main 054b102	formal/EscrowDispatcher.lean	36	Guard	s.now ≤ T.subscribeDeadline ∧ .funding ∉ s.paused	given number	no
main 054b102	formal/FiniteHorizonComputeEquilibriumExistence.lean	820	existence_not_viability	(∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc	unsure	no
main 054b102	formal/FirmComputeInvestmentFunding.lean	131	retainedOf	- b.maintenance t - b.distributions t	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	147	funding_identity	Funding savings (∑ j, retainedOf (b j) t) invGoods invComputeCash ∧	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	193	replacement_funded_iff	(Funding savings retained invGoods (q * I t) →	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	213	no_external_funds	(hfund : Funding savings retained invGoods invComputeCash)	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	232	distribution_crowds_out	(hmaint : b'.maintenance t = b.maintenance t)	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	234	distribution_crowds_out	(hfund : Funding savings (retainedOf b t) invGoods c)	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	235	distribution_crowds_out	(hfund' : Funding savings (retainedOf b' t) invGoods c') :	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	280	unfunded_investment_impossible	¬ Funding savings retained invGoods invComputeCash ∧	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	292	unfunded_capex_insolvent	< b.inputCost t + b.wages t + b.maintenance t + b.capex t	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	309	double_funded	¬ Funding savings retained invGoods invComputeCash :=	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	318	funding_identity_witness	Funding 5 (∑ j, retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) 2 6 ∧	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	319	funding_identity_witness	2 + 6 = 5 + ∑ j, retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0 := by	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	334	funding_identity_NEGATIVE_dropping_hcash	(∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).financeIn 0) = 5 - 2 ∧	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	335	funding_identity_NEGATIVE_dropping_hcash	(∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).capex 0) = 5 ∧	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	337	funding_identity_NEGATIVE_dropping_hcash	0 ≤ ∑ j, retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0 ∧	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	338	funding_identity_NEGATIVE_dropping_hcash	¬ ((∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).cash (0 + 1)) = ∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).cash 0) ∧	given number	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	339	funding_identity_NEGATIVE_dropping_hcash	¬ (Funding 5 (∑ j, retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) 2 5 ∧	unsure	yes
main 054b102	formal/FirmComputeInvestmentFunding.lean	340	funding_identity_NEGATIVE_dropping_hcash	2 + 5 = 5 + ∑ j, retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (5 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) := by	unsure	yes
main 054b102	formal/GovernmentPolicyConditioned1812.lean	187	fiscal_balance_bridge	EndogenousFiscalAndLevySystem.budgetBalance	given number	no
main 054b102	formal/GovernmentPolicyConditioned1812.lean	189	fiscal_balance_bridge	levyRate := g.taxRate	given number	no
main 054b102	formal/GovernmentPolicyConditioned1812.lean	192	fiscal_balance_bridge	publicUpkeep := 0	given number	no
main 054b102	formal/HeterogeneityEntryExitESC.lean	248	escQuantities	maintenance := 0	given number	no
main 054b102	formal/HouseholdPortfolioComputeEquilibrium.lean	287	payout_shrinks_compute_allocation	(hmaint : b'.maintenance t = b.maintenance t)	given number	no
main 054b102	formal/InstitutionalViabilityPreservation1862.lean	63	adminCost	x.costMaintenance	given number	yes
main 054b102	formal/InstitutionalViabilityPreservation1862.lean	93	disturbedState	costMaintenance := 2 * x.costMaintenance }	given number	yes
main 054b102	formal/InstitutionalViabilityPreservation1862.lean	131	applyGovernanceAction	budget := x.budget + a.funding - adminCost x,	given number	yes
main 054b102	formal/InstitutionalViabilitySet1861.lean	101	InstitutionalState	costMaintenance : Nat	given number	yes
main 054b102	formal/InstitutionalViabilitySet1861.lean	124	KAuthority	x.costMaintenance ≤ x.budget	given number	yes
main 054b102	formal/InstitutionalViabilitySet1861.lean	190	canonicalInstitutionalState	costMaintenance := 25	given number	yes
main 054b102	formal/InstitutionalViabilitySet1861.lean	256	witness_1861	canonicalInstitutionalState.costMaintenance ≤	given number	yes
main 054b102	formal/IntertemporalBudgetAndTVC.lean	322	intertemporal_budget	(L.ψ t) (L.q t)).maintenance	given number	no
main 054b102	formal/IntertemporalBudgetAndTVC.lean	488	intertemporal_budget_and_tvc	(L.ψ t) (L.q t)).maintenance	given number	no
main 054b102	formal/IntertemporalBudgetAndTVC.lean	687	intertemporal_witness	(L.ψ t) (L.q t)).maintenance	given number	no
main 054b102	formal/IntertemporalBudgetConsistency.lean	39	headline	(L.eq.state T).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).wages + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).capex + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).distributions) = (L.eq.state 0).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).receipts + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).resaleProceeds + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).financeIn) :=	given number	no
main 054b102	formal/IntertemporalBudgetConsistency.lean	52	perturbed_identity_NEGATIVE	+ (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance	given number	no
main 054b102	formal/IntertemporalBudgetConsistency.lean	80	witness_concrete	+ (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance	given number	no
main 054b102	formal/MacroeconomicViabilityAndResilience.lean	402	sustainable_reproduction_budget	(c.consumption + c.upkeep + replacementNeed c ≤ c.output ↔	given number	yes
main 054b102	formal/MacroeconomicViabilityAndResilience.lean	404	sustainable_reproduction_budget	(∀ investment : ℝ, c.consumption + c.upkeep + investment +	given number	yes
main 054b102	formal/MacroeconomicViabilityAndResilience.lean	408	sustainable_reproduction_budget	c.consumption + c.upkeep + replacementNeed c +	given number	yes
main 054b102	formal/MacroeconomicViabilityAndResilience.lean	411	sustainable_reproduction_budget	(surplus c = c.output - c.consumption - c.upkeep) := by	given number	yes
main 054b102	formal/OptimalComputeRetentionPayout.lean	323	payout_crowds_investment	(hmaint : b'.maintenance t = b.maintenance t)	given number	no
main 054b102	formal/PostShockComputeRecovery.lean	310	reserve_refill_tradeoff	- b.inputCost t - b.wages t - b.maintenance t	given number	no
main 054b102	formal/PostWageDistributionalViability.lean	86	headlineWitnessLines	maintenance := fun _t : ℕ => 0	given number	no
main 054b102	formal/PostWageESCSettlementEquilibrium.lean	53	supplied_esc_bridge_corollary	pkg.quantities.inputBill + pkg.quantities.wage * pkg.quantities.labour + pkg.quantities.maintenance +	given number	yes
main 054b102	formal/PostWageESCSettlementEquilibrium.lean	157	headline_bridge_witness	ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.maintenance +	given number	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	287	PilotDesign	adminCostPerParticipant : ℝ	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	346	budgetSurplus	(s.enrolledParticipants * s.adminCostPerParticipant)	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	371	witnessSystem	adminCostPerParticipant := 2	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	595	settlement_claims_and_budget	(s.settledClaims * s.adminCostPerParticipant =	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	596	settlement_claims_and_budget	s.adminCostPerParticipant * s.settledClaims) ∧	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	598	settlement_claims_and_budget	s.pilotBudget - s.enrolledParticipants * s.adminCostPerParticipant) ∧	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	600	settlement_claims_and_budget	s.enrolledParticipants * s.adminCostPerParticipant ≤ s.pilotBudget) ∧	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	755	pilot_criteria	s.enrolledParticipants * s.adminCostPerParticipant ≤	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	803	joint_pilot_design	s.enrolledParticipants * s.adminCostPerParticipant ≤ s.pilotBudget →	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	867	productive_finance_transition_pilots	(hbudget : s.enrolledParticipants * s.adminCostPerParticipant ≤	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	1051	witness_concrete	witnessSystem.adminCostPerParticipant = 160) ∧	equals administration cost	yes
main 054b102	formal/ProductiveFinanceTransitionPilots.lean	1088	headline_witness	(witnessSystem.enrolledParticipants * witnessSystem.adminCostPerParticipant ≤	equals administration cost	yes
main 054b102	formal/PublicGoodsAndCollectiveInvestment.lean	574	collective_budget	(c.collectiveInvestment + c.upkeep ≤ collectiveFunds c ↔	given number	yes
main 054b102	formal/PublicGoodsAndCollectiveInvestment.lean	576	collective_budget	(c.collectiveInvestment + c.upkeep + collectiveResidual c =	given number	yes
main 054b102	formal/PublicGoodsAndCollectiveInvestment.lean	579	collective_budget	c.collectiveInvestment + c.upkeep ≤ collectiveFunds c →	given number	yes
main 054b102	formal/PublicGoodsAndCollectiveInvestment.lean	814	public_goods_and_collective_investment	(c.collectiveInvestment + c.upkeep ≤ collectiveFunds c →	given number	yes
main 054b102	formal/PublicGovernanceCapacity1875.lean	126	publicGovernanceCapacity1875_PARTIAL	canonicalInstitutionalState.costMaintenance ≤	given number	no
main 054b102	formal/PublicProductiveCapitalRegime.lean	135	headline_bridge	(PublicGoodsAndCollectiveInvestment.replacementNeed c + c.upkeep ≤ c.collectiveInvestment →	given number	yes
main 054b102	formal/PublicProductiveCapitalRegime.lean	136	headline_bridge	(0 ≤ c.upkeep → c.publicStock ≤ PublicGoodsAndCollectiveInvestment.nextPublicStock c) ∧	given number	yes
main 054b102	formal/PublicProductiveCapitalRegime.lean	137	headline_bridge	0 ≤ c.collectiveInvestment - PublicGoodsAndCollectiveInvestment.replacementNeed c - c.upkeep) :=	given number	yes
main 054b102	formal/RegimeComparisonFrame.lean	398	equityReplacement	funding := fun t _ => ⟨by	given number	no
main 054b102	formal/ReproductiveFeasibilityGapTheorem.lean	42	reproductive_feasibility_gap_theorem	∀ {s : ℝ}, 0 < s → ∀ (t₀ : ℕ), (∀ t ≥ t₀, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc δw δr δo q t) → ∃ T, ¬ComputeProjectViabilityPath.Viable b Kc I δw δr δo Clearing B (t₀ + T) ∧ b.cash t₀ + q * (Kc t₀ - B) < ↑T * s :=	unsure	yes
main 054b102	formal/RetainedEarningsDistributionJoint.lean	103	retained_distribution_joint_supplied_bundle	(hmaint : b'.maintenance t = b.maintenance t)	given number	yes
main 054b102	formal/ScopeCapstone1759.lean	156	scope_capstone_PARTIAL	∧ (EndogenousFiscalAndLevySystem.levyDueOf EndogenousFiscalAndLevySystem.witnessSystem.levyRate EndogenousFiscalAndLevySystem.witnessSystem.exemption EndogenousFiscalAndLevySystem.witnessSystem.income1 = 40	unsure	yes
main 054b102	formal/ScopeCapstone1759.lean	157	scope_capstone_PARTIAL	∧ EndogenousFiscalAndLevySystem.postLevyOf EndogenousFiscalAndLevySystem.witnessSystem.levyRate EndogenousFiscalAndLevySystem.witnessSystem.exemption EndogenousFiscalAndLevySystem.witnessSystem.income1 = 460)	unsure	yes
main 054b102	formal/ScopeCapstone1759.lean	158	scope_capstone_PARTIAL	∧ (ExternalitiesAndCommonResources.levyDue ExternalitiesAndCommonResources.witnessSystem	unsure	yes
main 054b102	formal/ScopeCapstone1759.lean	187	headline_witness	∧ (EndogenousFiscalAndLevySystem.levyDueOf EndogenousFiscalAndLevySystem.witnessSystem.levyRate EndogenousFiscalAndLevySystem.witnessSystem.exemption EndogenousFiscalAndLevySystem.witnessSystem.income1 = 40	unsure	yes
main 054b102	formal/ScopeCapstone1759.lean	188	headline_witness	∧ EndogenousFiscalAndLevySystem.postLevyOf EndogenousFiscalAndLevySystem.witnessSystem.levyRate EndogenousFiscalAndLevySystem.witnessSystem.exemption EndogenousFiscalAndLevySystem.witnessSystem.income1 = 460)	unsure	yes
main 054b102	formal/ScopeCapstone1759.lean	189	headline_witness	∧ (ExternalitiesAndCommonResources.levyDue ExternalitiesAndCommonResources.witnessSystem	unsure	yes
main 054b102	formal/ScopeProcessReaudit.lean	238	stageNumber	\| .zakatLevyCoordinate => 1768	given number	no
main 054b102	formal/ScopeProcessReaudit.lean	287	disposition	\| .zakatLevyCoordinate => .exclusion	given number	no
main 054b102	formal/ScopeProcessReaudit.lean	335	allStages	.zakatLevyCoordinate,	given number	no
main 054b102	formal/StateContingentContractFormation.lean	219	zeroLines	maintenance := fun _t : ℕ => 0	given number	no
main 054b102	formal/StateContingentContractFormation.lean	425	budget_from_recognised	pkg.lines.wages t - pkg.lines.maintenance t - pkg.lines.capex t -	given number	no
main 054b102	formal/StateContingentContractFormation.lean	572	formation_from_recognised_states	pkg.lines.wages t - pkg.lines.maintenance t - pkg.lines.capex t -	given number	no
main 054b102	formal/StochasticComputeSolvency.lean	162	budgetOf	maintenance := fun _ => 0	given number	no
main 054b102	formal/StochasticComputeSolvency.lean	300	failure_date_stochastic	(hupkeep : ∀ h t, s ≤ ComputeProjectViabilityPath.netUpkeep (b h)	unsure	no
main 054b102	formal/StochasticComputeSolvency.lean	374	distributions_state_contingent	- (b s).inputCost t - (b s).wages t - (b s).maintenance t	given number	no
main 054b102	formal/UnifiedBoundaryAndFailureAtlas.lean	863	cited_recognition_shortfall	+ lines.maintenance t + lines.capex t	given number	yes
main 054b102	formal/ViabilityAndDomainBounds.lean	1112	finite_reserve_negative_bounds	(hupkeep : ∀ t : ℕ, s	given number	no
main 054b102	formal/ViabilityAndDomainBounds.lean	1113	finite_reserve_negative_bounds	≤ ComputeProjectViabilityPath.netUpkeep path.budget	unsure	no
main 054b102	formal/ViabilityAndDomainBounds.lean	1200	witnessBudget	maintenance := fun _ : ℕ => 1	given number	no
main 054b102	formal/ViabilityForever.lean	482	rent_covers_upkeep_dated	(hnet : ∀ t, b.net t = rent t - upkeep t)	given number	no
main 054b102	formal/ViabilityForever.lean	484	rent_covers_upkeep_dated	≤ ∑ s ∈ Finset.range t, (rent s - upkeep s))	given number	no
main 054b102	formal/ViabilityForever.lean	560	constant_case_forever	- b.wages t - b.maintenance t = g)	given number	no
main 054b102	formal/ViabilityForever.lean	570	constant_case_forever	(OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty ↔	given number	no
main 054b102	formal/ViabilityForever.lean	593	shiftBudget	maintenance := fun t => b.maintenance (t + t₀)	given number	no
main 054b102	formal/ViabilityForever.lean	679	shock_below_upkeep_kills_forever	≤ ComputeProjectViabilityPath.netUpkeep b Kc δw δr δo q t) :	unsure	no
main 054b102	formal/ViabilityForever.lean	906	witnessBudget	maintenance := fun _ => 1	given number	no
main 054b102	formal/ViabilityForever.lean	925	witnessBudgetShocked	maintenance := fun _ => 1	given number	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	351	saving_feedback_witness	2 + 6 = 3 + 2 + (∑ j, FirmComputeInvestmentFunding.retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) ∧	unsure	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	352	saving_feedback_witness	(fun _ : ℕ => (4 : ℝ)) (0 + 1) = (1 - 1 / 2) * (fun _ : ℕ => (4 : ℝ)) 0 + (3 + 2 + (∑ j, FirmComputeInvestmentFunding.retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) - 6) ∧	unsure	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	379	saving_feedback_NEGATIVE_dropping_hfin	(∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).cash (0 + 1)) = ∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).cash 0 ∧	given number	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	380	saving_feedback_NEGATIVE_dropping_hfin	(∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).capex 0) = 6 ∧	given number	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	382	saving_feedback_NEGATIVE_dropping_hfin	0 ≤ (∑ j, FirmComputeInvestmentFunding.retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) ∧	unsure	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	385	saving_feedback_NEGATIVE_dropping_hfin	¬ ((∑ j, ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j).financeIn 0) = (4 + 2) - 2) ∧	given number	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	387	saving_feedback_NEGATIVE_dropping_hfin	2 + 6 = 4 + 2 + (∑ j, FirmComputeInvestmentFunding.retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) ∧	unsure	no
main 054b102	formal/WorkerSavingPartialDepreciation.lean	388	saving_feedback_NEGATIVE_dropping_hfin	(fun _ : ℕ => (4 : ℝ)) (0 + 1) = (1 - 1 / 2) * (fun _ : ℕ => (4 : ℝ)) 0 + (4 + 2 + (∑ j, FirmComputeInvestmentFunding.retainedOf ((fun _ : Fin 1 => ({ receipts := fun _ : ℕ => (10 : ℝ), resaleProceeds := fun _ : ℕ => (0 : ℝ), financeIn := fun _ : ℕ => (3 : ℝ), inputCost := fun _ : ℕ => (2 : ℝ), wages := fun _ : ℕ => (3 : ℝ), maintenance := fun _ : ℕ => (1 : ℝ), capex := fun _ : ℕ => (6 : ℝ), distributions := fun _ : ℕ => (1 : ℝ), reserveIn := fun _ : ℕ => (0 : ℝ), reserveDraw := fun _ : ℕ => (0 : ℝ), cash0 := (0 : ℝ), reserve0 := (0 : ℝ) } : ComputeFirmBudgetPath.Budget)) j) 0) - 6) ∧	unsure	no
20651d9	formal/CompleteLoopCRRA.lean	224	crra_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
20651d9	formal/CompleteLoopChain.lean	90	chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	yes
20651d9	formal/CompleteLoopChain.lean	111	chain_closes	* ((4 * adminCost (prodPathE P u x0 d t).inst : ℕ) : ℝ))) ∧	more than administration cost	yes
20651d9	formal/CompleteLoopChain.lean	194	cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)) ∧	given number	yes
20651d9	formal/CompleteLoopChainCRRA.lean	70	CRRAChainAt	(∑ i, xL P σ L t i * levy P u L x0 d t = levy P u L x0 d t) ∧	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	72	CRRAChainAt	(levy P u L x0 d t	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	73	CRRAChainAt	= u * outY P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	80	CRRAChainAt	(0 ≤ (1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) ∧	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	97	CRRAChainAt	+ ((1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) + levy P u L x0 d t	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	104	crra_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
20651d9	formal/CompleteLoopChainCRRA.lean	157	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ) ∧	given number	no
20651d9	formal/CompleteLoopChainCRRA.lean	160	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)	given number	no
20651d9	formal/CompleteLoopCore.lean	207	CompleteLinks	levy : v.econ.retained = realFunding P u v.econ.K v.inst	more than administration cost	yes
20651d9	formal/CompleteLoopCore.lean	446	loop_closes_complete	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
20651d9	formal/CompleteLoopCore.lean	498	joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
20651d9	formal/CompleteLoopCore.lean	674	complete_fails_without_capacity	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - halfCapPar.α) ∧	given number	yes
20651d9	formal/CompleteLoopHours.lean	714	HRange	levy : lbar - E.τ < nu E / (1 + E.ψ)	given number	no
20651d9	formal/CompleteLoopHours.lean	1076	HoursChainAt	= u * YH E (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopHouseholds.lean	440	households_close	(∀ t, ((maintenanceAction (instPath s0 (fun _ => Disturbance.none) t)).funding : ℝ)	more than administration cost	yes
20651d9	formal/CompleteLoopJoins.lean	549	b1_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
20651d9	formal/CompleteLoopOneChain.lean	1713	OneChainAt	= u * outR E.P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopProduction.lean	404	ProdLinks	levy : v.econ.retained = u * outY P v.econ.K * ((maintenanceAction v.inst).funding : ℝ)	more than administration cost	no
20651d9	formal/CompleteLoopProduction.lean	462	loop_closes_production	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
20651d9	formal/CompleteLoopProduction.lean	607	prod_joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
20651d9	formal/CompleteLoopProduction.lean	796	production_fails_without_demand_bound	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - witY15.α - witY15.γ) ∧	given number	no
20651d9	formal/CompleteLoopRationed.lean	238	rationed_equilibrium	(OWRVUpkeepBridge.projectSys q δB r X (rent P (L t)))).Nonempty	given number	no
20651d9	formal/CompleteLoopRationed.lean	368	RationedChainAt	* (u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ))	more than administration cost	no
20651d9	formal/CompleteLoopRationed.lean	369	RationedChainAt	= u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopRationed.lean	375	RationedChainAt	- u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopRationed.lean	400	rationed_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
20651d9	formal/CompleteLoopRepairEquilibrium.lean	275	institution_goods	(f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]	given number	yes
20651d9	formal/CompleteLoopRepairEquilibrium.lean	279	institution_goods	(∀ n : RHist P T, nodeLevy e x0 f n.1 * c ≤ lbar * E.Y (m * (1 - E.P.δ) ^ k)) →	given number	yes
20651d9	formal/CompleteLoopRepairEquilibrium.lean	355	react_nodes	nodeLevy id canonicalInstitutionalState (raiseRule 150 200) o.1 = 150 ∧	given number	yes
20651d9	formal/CompleteLoopRepairEquilibrium.lean	357	react_nodes	nodeLevy id canonicalInstitutionalState (raiseRule 150 200) c.1 = 200 ∧	given number	yes
20651d9	formal/CompleteLoopRepairInfinite.lean	420	fixed_cost_infinite_NEGATIVE	{x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {E : Econ I κ J}	given number	yes
20651d9	formal/CompleteLoopRepairInfinite.lean	422	fixed_cost_infinite_NEGATIVE	(hlev : ∀ k, 1 ≤ levyAt e x0 f (List.replicate k s))	given number	yes
20651d9	formal/CompleteLoopRepairInfinite.lean	555	flat_goods_NEGATIVE	¬ Plans (instOn (itree Bool) ihl shock canonicalInstitutionalState flatLevy cutP yearE	given number	yes
20651d9	formal/CompleteLoopRepairRisk.lean	145	repairCost	2 * adminCost (disturbedState x d) - (disturbedState x d).budget	more than administration cost	yes
20651d9	formal/CompleteLoopRepairRisk.lean	173	SameCharter	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm }	given number	yes
20651d9	formal/CompleteLoopRepairRisk.lean	212	renewed_viable	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm } := by	given number	yes
20651d9	formal/CompleteLoopRepairRisk.lean	264	failed_budget	(failedStep x f d).budget < adminCost (failedStep x f d) := by	equals administration cost	yes
20651d9	formal/CompleteLoopRepairRisk.lean	711	budget_riskStep	= (disturbedState x d).budget + f - adminCost (disturbedState x d) := by	equals administration cost	yes
20651d9	formal/CompleteLoopRepairRisk.lean	1253	RiskChainAt	EconLinks E u (levyOn e x0 f ω t) L t ∧ InstLinks e x0 f ω t	given number	yes
20651d9	formal/CompleteLoopRepairRisk.lean	1363	recurring_cost_NEGATIVE	(f : LevyRule S) (hf : ∀ h, f h (stateAt e x0 f h) < 2 * adminCost x0) :	more than administration cost	yes
20651d9	formal/CompleteLoopRepairRisk.lean	1447	mild_disturbed	repairCost x (mild h) = 2 * adminCost x - x.budget := by	more than administration cost	yes
20651d9	formal/CompleteLoopRepairTree.lean	425	EconOn	dues : (∀ j, 0 ≤ due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j) ∧	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	426	EconOn	∑ j, due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	427	EconOn	= levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n) ∧	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	430	EconOn	- due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	432	EconOn	covers : Covers E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n)	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	455	EconOn	+ levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n)	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	530	chain_on	(hcov : Covers E w (levyAt e x0 f (hl n)) m) :	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	607	tree_chain	(hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) :	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	625	full_chain_iff	(hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) (n : RHist P T) :	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	737	tree_survives	(h : nodeLevy e x0 f n.1 * c < q ^ k * ((1 - E.P.α - E.P.γ)	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	739	tree_survives	Covers E (goodsCost c) (nodeLevy e x0 f n.1)	given number	yes
20651d9	formal/CompleteLoopRepairTree.lean	752	raiseRule	fun _ x => if x.budget < adminCost x then hi else lo	equals administration cost	yes
20651d9	formal/CompleteLoopRepairTree.lean	760	short_iff	(stateAt e x0 f h).budget < adminCost (stateAt e x0 f h) ↔	equals administration cost	yes
20651d9	formal/CompleteLoopSavingWorkers.lean	849	SavingChain	* ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopTreeProductionInfinite.lean	152	production_infinite	ILevy E lbar tx kap → 0 ≤ q → q ≤ 1 → ClosureRare E q →	given number	no
20651d9	formal/CompleteLoopTreeRangeInfiniteWitness.lean	61	stI_inv	rw [e, adminCost_riskStep, budget_riskStep, adminCost_disturbed]	equals administration cost	no
20651d9	formal/CompleteLoopVoteCRRAChain.lean	302	VoteChain5	= u * YC E x t * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopVoteChain.lean	66	VoteChain	= u * YV E z t * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
20651d9	formal/CompleteLoopWorkers.lean	196	workers_choose_no_claims	(hLevy : u * (4 * (adminCost x0 : ℝ)) < 1 - P.α) {βw : ℝ} (hβw : 0 < βw)	given number	no
940b131	formal/CompleteLoopCRRA.lean	224	crra_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
940b131	formal/CompleteLoopChain.lean	90	chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	yes
940b131	formal/CompleteLoopChain.lean	111	chain_closes	* ((4 * adminCost (prodPathE P u x0 d t).inst : ℕ) : ℝ))) ∧	more than administration cost	yes
940b131	formal/CompleteLoopChain.lean	194	cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)) ∧	given number	yes
940b131	formal/CompleteLoopChainCRRA.lean	70	CRRAChainAt	(∑ i, xL P σ L t i * levy P u L x0 d t = levy P u L x0 d t) ∧	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	72	CRRAChainAt	(levy P u L x0 d t	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	73	CRRAChainAt	= u * outY P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	80	CRRAChainAt	(0 ≤ (1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) ∧	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	97	CRRAChainAt	+ ((1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) + levy P u L x0 d t	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	104	crra_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
940b131	formal/CompleteLoopChainCRRA.lean	157	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ) ∧	given number	no
940b131	formal/CompleteLoopChainCRRA.lean	160	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)	given number	no
940b131	formal/CompleteLoopCore.lean	207	CompleteLinks	levy : v.econ.retained = realFunding P u v.econ.K v.inst	more than administration cost	yes
940b131	formal/CompleteLoopCore.lean	446	loop_closes_complete	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
940b131	formal/CompleteLoopCore.lean	498	joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
940b131	formal/CompleteLoopCore.lean	674	complete_fails_without_capacity	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - halfCapPar.α) ∧	given number	yes
940b131	formal/CompleteLoopHouseholds.lean	440	households_close	(∀ t, ((maintenanceAction (instPath s0 (fun _ => Disturbance.none) t)).funding : ℝ)	more than administration cost	yes
940b131	formal/CompleteLoopJoins.lean	549	b1_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
940b131	formal/CompleteLoopOneChain.lean	1713	OneChainAt	= u * outR E.P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
940b131	formal/CompleteLoopProduction.lean	404	ProdLinks	levy : v.econ.retained = u * outY P v.econ.K * ((maintenanceAction v.inst).funding : ℝ)	more than administration cost	no
940b131	formal/CompleteLoopProduction.lean	462	loop_closes_production	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
940b131	formal/CompleteLoopProduction.lean	607	prod_joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
940b131	formal/CompleteLoopProduction.lean	796	production_fails_without_demand_bound	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - witY15.α - witY15.γ) ∧	given number	no
940b131	formal/CompleteLoopRationed.lean	238	rationed_equilibrium	(OWRVUpkeepBridge.projectSys q δB r X (rent P (L t)))).Nonempty	given number	no
940b131	formal/CompleteLoopRationed.lean	368	RationedChainAt	* (u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ))	more than administration cost	no
940b131	formal/CompleteLoopRationed.lean	369	RationedChainAt	= u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
940b131	formal/CompleteLoopRationed.lean	375	RationedChainAt	- u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
940b131	formal/CompleteLoopRationed.lean	400	rationed_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
940b131	formal/CompleteLoopRepairEquilibrium.lean	275	institution_goods	(f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]	given number	yes
940b131	formal/CompleteLoopRepairEquilibrium.lean	279	institution_goods	(∀ n : RHist P T, nodeLevy e x0 f n.1 * c ≤ lbar * E.Y (m * (1 - E.P.δ) ^ k)) →	given number	yes
940b131	formal/CompleteLoopRepairEquilibrium.lean	355	react_nodes	nodeLevy id canonicalInstitutionalState (raiseRule 150 200) o.1 = 150 ∧	given number	yes
940b131	formal/CompleteLoopRepairEquilibrium.lean	357	react_nodes	nodeLevy id canonicalInstitutionalState (raiseRule 150 200) c.1 = 200 ∧	given number	yes
940b131	formal/CompleteLoopRepairInfinite.lean	420	fixed_cost_infinite_NEGATIVE	{x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {E : Econ I κ J}	given number	yes
940b131	formal/CompleteLoopRepairInfinite.lean	422	fixed_cost_infinite_NEGATIVE	(hlev : ∀ k, 1 ≤ levyAt e x0 f (List.replicate k s))	given number	yes
940b131	formal/CompleteLoopRepairInfinite.lean	555	flat_goods_NEGATIVE	¬ Plans (instOn (itree Bool) ihl shock canonicalInstitutionalState flatLevy cutP yearE	given number	yes
940b131	formal/CompleteLoopRepairRisk.lean	145	repairCost	2 * adminCost (disturbedState x d) - (disturbedState x d).budget	more than administration cost	yes
940b131	formal/CompleteLoopRepairRisk.lean	173	SameCharter	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm }	given number	yes
940b131	formal/CompleteLoopRepairRisk.lean	212	renewed_viable	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm } := by	given number	yes
940b131	formal/CompleteLoopRepairRisk.lean	264	failed_budget	(failedStep x f d).budget < adminCost (failedStep x f d) := by	equals administration cost	yes
940b131	formal/CompleteLoopRepairRisk.lean	711	budget_riskStep	= (disturbedState x d).budget + f - adminCost (disturbedState x d) := by	equals administration cost	yes
940b131	formal/CompleteLoopRepairRisk.lean	1253	RiskChainAt	EconLinks E u (levyOn e x0 f ω t) L t ∧ InstLinks e x0 f ω t	given number	yes
940b131	formal/CompleteLoopRepairRisk.lean	1363	recurring_cost_NEGATIVE	(f : LevyRule S) (hf : ∀ h, f h (stateAt e x0 f h) < 2 * adminCost x0) :	more than administration cost	yes
940b131	formal/CompleteLoopRepairRisk.lean	1447	mild_disturbed	repairCost x (mild h) = 2 * adminCost x - x.budget := by	more than administration cost	yes
940b131	formal/CompleteLoopRepairTree.lean	425	EconOn	dues : (∀ j, 0 ≤ due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j) ∧	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	426	EconOn	∑ j, due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	427	EconOn	= levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n) ∧	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	430	EconOn	- due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	432	EconOn	covers : Covers E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n)	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	455	EconOn	+ levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n)	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	530	chain_on	(hcov : Covers E w (levyAt e x0 f (hl n)) m) :	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	607	tree_chain	(hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) :	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	625	full_chain_iff	(hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) (n : RHist P T) :	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	737	tree_survives	(h : nodeLevy e x0 f n.1 * c < q ^ k * ((1 - E.P.α - E.P.γ)	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	739	tree_survives	Covers E (goodsCost c) (nodeLevy e x0 f n.1)	given number	yes
940b131	formal/CompleteLoopRepairTree.lean	752	raiseRule	fun _ x => if x.budget < adminCost x then hi else lo	equals administration cost	yes
940b131	formal/CompleteLoopRepairTree.lean	760	short_iff	(stateAt e x0 f h).budget < adminCost (stateAt e x0 f h) ↔	equals administration cost	yes
940b131	formal/CompleteLoopSavingWorkers.lean	849	SavingChain	* ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
940b131	formal/CompleteLoopTreeProductionInfinite.lean	152	production_infinite	ILevy E lbar tx kap → 0 ≤ q → q ≤ 1 → ClosureRare E q →	given number	no
940b131	formal/CompleteLoopTreeRangeInfiniteWitness.lean	61	stI_inv	rw [e, adminCost_riskStep, budget_riskStep, adminCost_disturbed]	equals administration cost	no
940b131	formal/CompleteLoopWorkers.lean	196	workers_choose_no_claims	(hLevy : u * (4 * (adminCost x0 : ℝ)) < 1 - P.α) {βw : ℝ} (hβw : 0 < βw)	given number	no
fe47042	formal/CompleteLoopCRRA.lean	224	crra_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
fe47042	formal/CompleteLoopChain.lean	90	chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	yes
fe47042	formal/CompleteLoopChain.lean	111	chain_closes	* ((4 * adminCost (prodPathE P u x0 d t).inst : ℕ) : ℝ))) ∧	more than administration cost	yes
fe47042	formal/CompleteLoopChain.lean	194	cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)) ∧	given number	yes
fe47042	formal/CompleteLoopChainCRRA.lean	70	CRRAChainAt	(∑ i, xL P σ L t i * levy P u L x0 d t = levy P u L x0 d t) ∧	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	72	CRRAChainAt	(levy P u L x0 d t	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	73	CRRAChainAt	= u * outY P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	80	CRRAChainAt	(0 ≤ (1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) ∧	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	97	CRRAChainAt	+ ((1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) + levy P u L x0 d t	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	104	crra_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
fe47042	formal/CompleteLoopChainCRRA.lean	157	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ) ∧	given number	no
fe47042	formal/CompleteLoopChainCRRA.lean	160	crra_chain_cost_surge_NEGATIVE	(instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)	given number	no
fe47042	formal/CompleteLoopCore.lean	207	CompleteLinks	levy : v.econ.retained = realFunding P u v.econ.K v.inst	more than administration cost	yes
fe47042	formal/CompleteLoopCore.lean	446	loop_closes_complete	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
fe47042	formal/CompleteLoopCore.lean	498	joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	yes
fe47042	formal/CompleteLoopCore.lean	674	complete_fails_without_capacity	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - halfCapPar.α) ∧	given number	yes
fe47042	formal/CompleteLoopHours.lean	718	HRange	levy : lbar - E.τ < nu E / (1 + E.ψ)	given number	no
fe47042	formal/CompleteLoopHours.lean	1080	HoursChainAt	= u * YH E (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopHouseholds.lean	440	households_close	(∀ t, ((maintenanceAction (instPath s0 (fun _ => Disturbance.none) t)).funding : ℝ)	more than administration cost	yes
fe47042	formal/CompleteLoopJoins.lean	549	b1_loop_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :	more than administration cost	no
fe47042	formal/CompleteLoopOneChain.lean	1707	OneChainAt	= u * outR E.P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopProduction.lean	404	ProdLinks	levy : v.econ.retained = u * outY P v.econ.K * ((maintenanceAction v.inst).funding : ℝ)	more than administration cost	no
fe47042	formal/CompleteLoopProduction.lean	462	loop_closes_production	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
fe47042	formal/CompleteLoopProduction.lean	607	prod_joint_fixed_point	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
fe47042	formal/CompleteLoopProduction.lean	796	production_fails_without_demand_bound	(fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - witY15.α - witY15.γ) ∧	given number	no
fe47042	formal/CompleteLoopRationed.lean	238	rationed_equilibrium	(OWRVUpkeepBridge.projectSys q δB r X (rent P (L t)))).Nonempty	given number	no
fe47042	formal/CompleteLoopRationed.lean	368	RationedChainAt	* (u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ))	more than administration cost	no
fe47042	formal/CompleteLoopRationed.lean	369	RationedChainAt	= u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopRationed.lean	375	RationedChainAt	- u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopRationed.lean	400	rationed_chain_closes	(hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :	more than administration cost	no
fe47042	formal/CompleteLoopRepairRisk.lean	146	repairCost	2 * adminCost (disturbedState x d) - (disturbedState x d).budget	more than administration cost	yes
fe47042	formal/CompleteLoopRepairRisk.lean	174	SameCharter	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm }	given number	yes
fe47042	formal/CompleteLoopRepairRisk.lean	213	renewed_viable	costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm } := by	given number	yes
fe47042	formal/CompleteLoopRepairRisk.lean	265	failed_budget	(failedStep x f d).budget < adminCost (failedStep x f d) := by	equals administration cost	yes
fe47042	formal/CompleteLoopRepairRisk.lean	712	budget_riskStep	= (disturbedState x d).budget + f - adminCost (disturbedState x d) := by	equals administration cost	yes
fe47042	formal/CompleteLoopRepairRisk.lean	1254	RiskChainAt	EconLinks E u (levyOn e x0 f ω t) L t ∧ InstLinks e x0 f ω t	given number	yes
fe47042	formal/CompleteLoopRepairRisk.lean	1364	recurring_cost_NEGATIVE	(f : LevyRule S) (hf : ∀ h, f h (stateAt e x0 f h) < 2 * adminCost x0) :	more than administration cost	yes
fe47042	formal/CompleteLoopRepairRisk.lean	1448	mild_disturbed	repairCost x (mild h) = 2 * adminCost x - x.budget := by	more than administration cost	yes
fe47042	formal/CompleteLoopSavingWorkers.lean	849	SavingChain	* ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopVoteChain.lean	66	VoteChain	= u * YV E z t * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧	more than administration cost	no
fe47042	formal/CompleteLoopWorkers.lean	196	workers_choose_no_claims	(hLevy : u * (4 * (adminCost x0 : ℝ)) < 1 - P.α) {βw : ℝ} (hβw : 0 < βw)	given number	no
```

## Table B: compute capacity in economies

Rows: 123.
- main 054b102: 102 rows; fixed at every date with no cost 78; given path 4; unsure 8; wears out and is paid for 12; header yes 23, header no 79.
- 20651d9: 9 rows; fixed at every date with no cost 7; unsure 1; wears out and is paid for 1; header yes 5, header no 4.
- 940b131: 4 rows; fixed at every date with no cost 3; wears out and is paid for 1; header yes 3, header no 1.
- fe47042: 8 rows; fixed at every date with no cost 7; wears out and is paid for 1; header yes 6, header no 2.
- All scopes: fixed at every date with no cost 95; given path 4; unsure 9; wears out and is paid for 15; header yes 37, header no 86.

```tsv
scope	file	line	declaration	exact term	label	header says so
main 054b102	formal/BindingPriceOwnershipPrice.lean	214	Primitives	cap : J → ℝ	fixed at every date with no cost	yes
main 054b102	formal/BindingPriceOwnershipPrice.lean	224	JointState	Kc : ℝ	fixed at every date with no cost	yes
main 054b102	formal/BindingPriceOwnershipPrice.lean	327	toCanonical	Kc := z.Kc	wears out and is paid for	yes
main 054b102	formal/BindingPriceOwnershipPrice.lean	356	ofCanonical	Kc := c.Kc	fixed at every date with no cost	yes
main 054b102	formal/BindingPriceOwnershipPrice.lean	791	sEqNegativePrimitives	cap := fun _ => 1 / 4	fixed at every date with no cost	yes
main 054b102	formal/BindingPriceOwnershipPrice.lean	803	sEqNegativeState	Kc := 1 / 4	fixed at every date with no cost	yes
main 054b102	formal/CanonicalBridge1804.lean	72	bridgeState	Kc := z.Kc	wears out and is paid for	no
main 054b102	formal/CanonicalBridge1804.lean	668	witnessState2	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/CanonicalEconomicState.lean	268	projectDynamic	Kc := s.Kc	fixed at every date with no cost	no
main 054b102	formal/CanonicalJointTuple.lean	237	JointState	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/CanonicalJointTuple.lean	693	witnessState	Kc := a	wears out and is paid for	no
main 054b102	formal/ClosedConditionalCapstone.lean	482	witnessPathPrimitives	cap := fun _ => 1 / 4	fixed at every date with no cost	no
main 054b102	formal/ClosureCapstone.lean	153	witnessStochGE	Kc := fun _ _ => 1	wears out and is paid for	no
main 054b102	formal/CollateralConstraint.lean	426	witnessTerms	cap := 1	fixed at every date with no cost	no
main 054b102	formal/ComputeFeasibleStateInvariant.lean	186	FeasibleStates	0 ≤ s.Kc ∧ s.Kc ≤ tr.Kcmax ∧	unsure	no
main 054b102	formal/ComputeMarketClearingMap.lean	155	ClearingContext	cap : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/ComputeSystemViability.lean	151	SystemState	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/Connect1811_1812.lean	252	successorCD	Kc := (1 - p.base.deltaC) * z.Kc + invCCD p g t z	wears out and is paid for	no
main 054b102	formal/Connect1811_1812.lean	830	witnessStateCD	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/ConstructiveDatedEconomy1803.lean	44	DatedPrimitives	capacity : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/ConstructiveDatedEconomy1803.lean	51	DatedState	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/ConstructiveDatedEconomy1803.lean	91	successor	Kc := (1 - par.deltaC) * z.Kc + invC par t z	wears out and is paid for	no
main 054b102	formal/ConstructiveDatedEconomy1803.lean	218	witnessPar	capacity := fun _ => 1	fixed at every date with no cost	no
main 054b102	formal/ConstructiveDatedEconomy1803.lean	224	witnessState	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/CycleHandoff.lean	117	witnessPlan	cap := 2	fixed at every date with no cost	no
main 054b102	formal/DatedJointExistence.lean	152	Primitives	cap : J → ℝ	fixed at every date with no cost	yes
main 054b102	formal/DatedJointExistence.lean	161	JointState	Kc : ℝ	fixed at every date with no cost	yes
main 054b102	formal/DatedJointExistence.lean	214	StateLegs	z.Kc = ∑ j, par.cap j ∧	unsure	yes
main 054b102	formal/DatedJointExistence.lean	251	stateOf	Kc := ∑ j, par.cap j	fixed at every date with no cost	yes
main 054b102	formal/DatedJointExistence.lean	556	toCanonical	Kc := z.Kc	wears out and is paid for	yes
main 054b102	formal/DatedJointExistence.lean	734	witnessPar	cap := fun _ => 1 / 4	fixed at every date with no cost	yes
main 054b102	formal/DebtRegimeEquilibrium.lean	110	DebtTerms	cap : ℝ	fixed at every date with no cost	no
main 054b102	formal/DebtRegimeEquilibrium.lean	493	witnessTerms	cap := 1	fixed at every date with no cost	no
main 054b102	formal/DeterministicTupleDegenerateStochastic.lean	127	witnessE	Kc := fun _ _ => 1	wears out and is paid for	no
main 054b102	formal/DynamicComputeEquilibriumState.lean	250	DynamicState	Kc : ℝ	fixed at every date with no cost	yes
main 054b102	formal/DynamicOperatorMarketClearing.lean	118	DynamicEq	cap : J → ℕ → ℝ	given path	no
main 054b102	formal/EndogenousDateConsistency.lean	243	ctxOf	cap := OperatorSupplyAttainability.capOf s.toDynamicState	fixed at every date with no cost	no
main 054b102	formal/EndogenousLoopClosure.lean	186	Regular	cap_nonneg : ∀ j, 0 ≤ P.cap j	unsure	no
main 054b102	formal/EndogenousLoopClosure.lean	881	famPar	noncomputable def famPar (A δ K0 q cap : ℝ) :	fixed at every date with no cost	no
main 054b102	formal/EndogenousLoopClosure.lean	1437	moveParR	cap := fun _ => 1	fixed at every date with no cost	no
main 054b102	formal/EndogenousLoopGaps.lean	1333	growParR	cap := fun _ => 1	fixed at every date with no cost	yes
main 054b102	formal/EnergyComputeOwnership.lean	71	Plan	capacity : Capacity	fixed at every date with no cost	no
main 054b102	formal/EulerGovernanceTVC1809.lean	480	witnessStateEqual	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/FinalCapstone.lean	1929	gov2ChallengerState	⟨⟨s.K, s.Kc, s.x, s.ℓ, s.budget, gov2C1, s.access, s.book⟩,	unsure	no
main 054b102	formal/FiniteToInfinite.lean	147	StateProjection	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/FiniteToInfinite.lean	162	projState	Kc := s.Kc	fixed at every date with no cost	no
main 054b102	formal/FirmEntryContestability1805.lean	553	witnessState1805	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/FirmEntryContestability1805.lean	642	tinyState1805	Kc := 0	fixed at every date with no cost	no
main 054b102	formal/FirmEntryExitAndCapacity.lean	191	FirmCapacityEq	cap : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/FirmEntryExitAndCapacity.lean	225	firm_capacity_eq_to_long_run	cap := E.cap	fixed at every date with no cost	no
main 054b102	formal/FirmOperatorJointOptimality.lean	179	Environment	Kc : ℕ → ℝ	given path	no
main 054b102	formal/FirmOperatorJointOptimality.lean	196	Choice	capacity : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/FirmOperatorJointOptimality.lean	500	witnessEnv	Kc := fun _ => 4	fixed at every date with no cost	no
main 054b102	formal/FirmOperatorJointOptimality.lean	645	tieEnv	Kc := fun _ => 4	fixed at every date with no cost	no
main 054b102	formal/FormationEscrowConnection.lean	60	escrowTerms	cap := P.cap	fixed at every date with no cost	no
main 054b102	formal/GeneralProductionEquilibrium.lean	221	EquilibriumEconomy	capacity : ℝ	fixed at every date with no cost	no
main 054b102	formal/GeneralProductionEquilibrium.lean	920	witnessEconomy	capacity := 4	fixed at every date with no cost	no
main 054b102	formal/GeneralShocks.lean	164	headlineWitnessEconomy	Kc := fun _ _ => 1	fixed at every date with no cost	no
main 054b102	formal/GovernmentPrivateInstitutionInteraction1876.lean	65	PoliticalEconomyState	capacity : GovernanceCapacity	fixed at every date with no cost	no
main 054b102	formal/GovernmentPrivateInstitutionInteraction1876.lean	74	canonicalPEState	capacity := canonicalCapacity	fixed at every date with no cost	no
main 054b102	formal/GovernmentPrivateInstitutionInteraction1876.lean	98	peStep	capacity := s.capacity	fixed at every date with no cost	no
main 054b102	formal/InfiniteViabilityStochastic.lean	143	witnessStochGE	Kc := fun _ _ => 1	wears out and is paid for	no
main 054b102	formal/IntegerEscrowCore.lean	40	Terms	cap : ℕ	fixed at every date with no cost	no
main 054b102	formal/IntegerEscrowCore.lean	74	decodeTerms	cap := T.cap	fixed at every date with no cost	no
main 054b102	formal/InvariantDomainAndTruncation.lean	174	InvariantStates	b.Kcmin ≤ s.Kc ∧ s.Kc ≤ b.Kcmax ∧	unsure	no
main 054b102	formal/Join1806To1810Path.lean	94	from1803Prim	capacity := par.capacity	fixed at every date with no cost	no
main 054b102	formal/Join1806To1810Path.lean	102	from1803State	Kc := z.Kc	fixed at every date with no cost	no
main 054b102	formal/Join1812PolicyOwnership.lean	123	policySuccessor	Kc := (1 - par.deltaC) * z.Kc	wears out and is paid for	no
main 054b102	formal/JointMarketOwnershipBalance1810.lean	255	witnessState1810	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/LongRunComputeIndustryEquilibrium.lean	142	LongRunEq	cap : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/NetworkClearingAndBottlenecks.lean	147	SupplyChain	capacity : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/NetworkClearingAndBottlenecks.lean	588	twoNodeChain	capacity := ![2, 4]	fixed at every date with no cost	no
main 054b102	formal/OperatorSupplyAttainability.lean	142	OperatorData	cap : J → ℝ	fixed at every date with no cost	no
main 054b102	formal/OperatorSupplyAttainability.lean	169	operatorDataOf	cap := capOf s	fixed at every date with no cost	no
main 054b102	formal/OwnershipDynamicsRegimes.lean	788	witnessTerms	cap := 1	fixed at every date with no cost	no
main 054b102	formal/PartialDepreciationStochasticJoint.lean	125	witnessE	Kc := fun _ _ => 1	wears out and is paid for	no
main 054b102	formal/PathIdentificationCanonical.lean	147	Primitives	cap : J → ℝ	fixed at every date with no cost	yes
main 054b102	formal/PathIdentificationCanonical.lean	156	JointState	Kc : ℝ	fixed at every date with no cost	yes
main 054b102	formal/PathIdentificationCanonical.lean	208	StateLegs	z.Kc = ∑ j, par.cap j ∧	unsure	yes
main 054b102	formal/PathIdentificationCanonical.lean	245	stateOf	Kc := ∑ j, par.cap j	fixed at every date with no cost	yes
main 054b102	formal/PathIdentificationCanonical.lean	459	toDatedPrimitives	cap := par.cap	fixed at every date with no cost	yes
main 054b102	formal/PathIdentificationCanonical.lean	470	toDatedState	Kc := z.Kc	fixed at every date with no cost	yes
main 054b102	formal/PathIdentificationCanonical.lean	518	ofDatedState	Kc := z.Kc	fixed at every date with no cost	yes
main 054b102	formal/PrimaryEscrow.lean	29	Terms	cap : ℕ	fixed at every date with no cost	no
main 054b102	formal/ProductiveComputeEquilibrium.lean	85	ProductiveComputeEq	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/RegimeComparisonFrame.lean	136	SameEconomy	cap_eq : terms0.cap = terms1.cap	unsure	no
main 054b102	formal/StationaryIntegratedPath.lean	122	projState	(s.K, s.Kc, s.x, s.ℓ, s.constitution, s.access,	unsure	no
main 054b102	formal/StationaryPartialDepreciationComputeGE.lean	153	Wave4Eq	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/StochasticEndogenousEquilibrium.lean	163	JoinedEconomy	cap : StochasticCapstone.Assumptions S I κ J P SG G	fixed at every date with no cost	no
main 054b102	formal/StochasticPartialDepreciationGeneral.lean	169	witnessStochGE	Kc := fun _ _ => 1	fixed at every date with no cost	no
main 054b102	formal/StochasticProductiveComputeGE.lean	180	StochasticComputeEconomy	cap : J → S → ℝ	fixed at every date with no cost	no
main 054b102	formal/StochasticWorkerOwnerGEPartialDepreciation.lean	206	StochGE	Kc : (ℕ → S) → ℕ → ℝ	given path	no
main 054b102	formal/StochasticWorkerOwnerGEPartialDepreciation.lean	642	witnessStochGE	Kc := fun _ _ => 1	fixed at every date with no cost	no
main 054b102	formal/StrongSavingImpossibility.lean	191	boundaryPar	cap := fun _ => 1 / 4	fixed at every date with no cost	no
main 054b102	formal/ViabilityAndDomainBounds.lean	199	CanonicalPath	capacity : ℕ → ℝ	given path	yes
main 054b102	formal/ViabilityAndDomainBounds.lean	1217	witnessPath	capacity := fun _ : ℕ => 4	fixed at every date with no cost	yes
main 054b102	formal/ViabilityTVCStrong1806.lean	67	State	Kc : ℝ	fixed at every date with no cost	no
main 054b102	formal/ViabilityTVCStrong1806.lean	85	to1803Prim	capacity := par.capacity	fixed at every date with no cost	no
main 054b102	formal/ViabilityTVCStrong1806.lean	93	to1803State	Kc := z.Kc	fixed at every date with no cost	no
main 054b102	formal/ViabilityTVCStrong1806.lean	161	successor	Kc := (1 - par.deltaC) * z.Kc + invC par t z	wears out and is paid for	no
main 054b102	formal/ViabilityTVCStrong1806.lean	668	witnessState	Kc := 1	fixed at every date with no cost	no
main 054b102	formal/VoluntaryPrimaryMarket.lean	16	Plan	cap : ℕ	fixed at every date with no cost	no
20651d9	formal/CompleteLoopCRRA.lean	337	edgePar	cap := fun _ => 1	fixed at every date with no cost	no
20651d9	formal/CompleteLoopCore.lean	648	halfCapPar	{ shrinkPar with cap := fun _ => 1 / 2 }	fixed at every date with no cost	yes
20651d9	formal/CompleteLoopHours.lean	1240	witP	cap := fun _ => 16	fixed at every date with no cost	yes
20651d9	formal/CompleteLoopProduction.lean	367	prodState	Kc := ∑ j, P.cap j	wears out and is paid for	yes
20651d9	formal/CompleteLoopProduction.lean	640	witY	cap := fun _ => 16	fixed at every date with no cost	yes
20651d9	formal/CompleteLoopVoteCRRAWitness.lean	58	vP	cap := fun _ => (15 / 16) ^ 4	fixed at every date with no cost	no
20651d9	formal/CompleteLoopVoteChain.lean	219	fP	cap := fun _ => (15 / 16) ^ 4	fixed at every date with no cost	yes
20651d9	formal/CompleteLoopVoteTreeChain.lean	216	VoteAt	(0 < rnN V plain z n ↔ cap V z n < V.prod.D (kN V plain z n))	unsure	no
20651d9	formal/CompleteLoopVoteWitness.lean	100	wP	cap := fun _ => (15 / 16) ^ 4	fixed at every date with no cost	no
940b131	formal/CompleteLoopCRRA.lean	337	edgePar	cap := fun _ => 1	fixed at every date with no cost	no
940b131	formal/CompleteLoopCore.lean	648	halfCapPar	{ shrinkPar with cap := fun _ => 1 / 2 }	fixed at every date with no cost	yes
940b131	formal/CompleteLoopProduction.lean	367	prodState	Kc := ∑ j, P.cap j	wears out and is paid for	yes
940b131	formal/CompleteLoopProduction.lean	640	witY	cap := fun _ => 16	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopCRRA.lean	337	edgePar	cap := fun _ => 1	fixed at every date with no cost	no
fe47042	formal/CompleteLoopCore.lean	648	halfCapPar	{ shrinkPar with cap := fun _ => 1 / 2 }	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopHours.lean	1244	witP	cap := fun _ => 16	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopHoursScarce.lean	177	Room	cap : lam < E.P.α + E.P.γ	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopProduction.lean	367	prodState	Kc := ∑ j, P.cap j	wears out and is paid for	yes
fe47042	formal/CompleteLoopProduction.lean	640	witY	cap := fun _ => 16	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopVoteChain.lean	219	fP	cap := fun _ => (15 / 16) ^ 4	fixed at every date with no cost	yes
fe47042	formal/CompleteLoopVoteWitness.lean	100	wP	cap := fun _ => (15 / 16) ^ 4	fixed at every date with no cost	no
```

