# Complete core precheck

Source head: `c71b13b` on `closure-complete-loop-core`. Base for the new branch: main `8065d37`. Read only. No Lean file edited. Nothing to main. Nothing published.

Headline means a main result named in the Lean header or the LOOP stage note. Witness, NEGATIVE and support theorems are not counted as headlines. `CompleteLoopWitnesses.lean` has no headline. It supplies witnesses and NEGATIVEs.

Headlines checked: 54. Files checked: 19.

## 1. Labels

Programme status gives no label for any complete core headline. It still says capstones remain PARTIAL at `docs/PROGRAMME_STATUS.md:5`. That is a mismatch by omission for all 54 rows. The flag column also marks header and note differences.

| File:line | Headline | Lean header | LOOP note | Programme status | Flag |
| --- | --- | --- | --- | --- | --- |
| formal/CompleteLoopCRRA.lean:91 | `crra_owner_choice` | PROVED in title only | PROVED | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopCRRA.lean:220 | `crra_loop_closes` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRADated.lean:177 | `dated_crra_bellman` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRADated.lean:210 | `step_bellman` | not stated | PROVED | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopCRRAGeneric.lean:292 | `crra_production_equilibrium` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRAGeneric.lean:564 | `crra_infinite_equilibrium` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRAInfinite.lean:280 | `crra_infinite_equilibrium` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRAInfinite.lean:436 | `crra_slack` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCRRAProduction.lean:328 | `crra_production_equilibrium` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopChain.lean:87 | `chain_closes` | PROVED | PROVED, slack capacity and levy bound | not stated | FLAG: Scope is in the note label. Programme status does not state it. |
| formal/CompleteLoopChainCRRA.lean:101 | `crra_chain_closes` | PROVED | PROVED, slack capacity and levy bound | not stated | FLAG: Scope is in the note label. Programme status does not state it. |
| formal/CompleteLoopClaims.lean:72 | `date_market_exists` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopClaims.lean:114 | `price_tendsto_book_value` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopClaims.lean:199 | `book_value_exact` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCore.lean:337 | `loop_closes_quantities` | not stated in own header | PROVED | not stated | FLAG: Joins header labels it PROVED. Programme status does not state it. |
| formal/CompleteLoopCore.lean:443 | `loop_closes_complete` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopCore.lean:495 | `joint_fixed_point` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopDisturbanceLaw.lean:60 | `institution_survives_forever` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopDisturbanceLaw.lean:108 | `chain_survives_forever` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopHouseholds.lean:183 | `humanWealth_fixed_point` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopHouseholds.lean:308 | `household_optimal` | not stated | PROVED, patient labour scope in file label | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopHouseholds.lean:425 | `households_close` | PROVED | PROVED, patient labour scope | not stated | FLAG: Mixed case is not built. Programme status does not state it. |
| formal/CompleteLoopJoins.lean:133 | `kern_eq_successorKernel` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:178 | `kernel_recursive` | not stated | PROVED | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopJoins.lean:245 | `complete_start_in_kernel` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:499 | `clearing_at` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:546 | `b1_loop_closes` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:625 | `w4_rent_upkeep` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:357 | `b5_same_path` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopJoins.lean:378 | `b5_converges` | not stated | PROVED | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopJoins.lean:441 | `b2_claim_price` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopProduction.lean:459 | `loop_closes_production` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopProduction.lean:604 | `prod_joint_fixed_point` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopRationed.lean:175 | `clearQ` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopRationed.lean:187 | `outR_market` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopRationed.lean:204 | `compute_share` | not stated | PROVED | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopRationed.lean:157 | `resR_props` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopRationed.lean:220 | `rationed_equilibrium` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopRationed.lean:397 | `rationed_chain_closes` | not stated | PROVED | not stated | FLAG: Header has no result line for it. Programme status does not state it. |
| formal/CompleteLoopSavingWorkers.lean:88 | `log_plan_optimal` | not stated | PROVED, full depreciation file label | not stated | FLAG: Header result line has no label. Programme status does not state it. |
| formal/CompleteLoopSavingWorkers.lean:658 | `humanWealth_fixed_point` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopSavingWorkers.lean:792 | `saving_workers_close` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopSavingWorkers.lean:879 | `saving_chain_closes` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopTrajLaw.lean:127 | `trajLaw_const_eq_infinitePi` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopTrajLaw.lean:182 | `infinitePi_eq_trajLaw` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopWorkers.lean:73 | `hand_to_mouth_optimal` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopWorkers.lean:194 | `workers_choose_no_claims` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/CompleteLoopWorkers.lean:242 | `workers_choose_no_claims_production` | PROVED | PROVED under income growth | not stated | FLAG: Scope differs in wording only. Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:215 | `settlement_exact_iff_pinned` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:306 | `capital_law_sums_optimal_saving` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:317 | `owner_bellman` | PROVED | PROVED | not stated | FLAG: Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:373 | `successor_optimal_iff_equal_patience` | NEGATIVE as an iff | NEGATIVE under unequal patience | not stated | FLAG: Labels agree in substance. Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:518 | `knife_edge_forced_any_policy` | NEGATIVE | NEGATIVE | not stated | FLAG: Programme status does not state it. |
| formal/EndogenousLoopKappa.lean:573 | `loop_closes_fixed_capacity_indexed` | PROVED under event condition | PROVED under event condition | not stated | FLAG: Programme status does not state it. |

Other label flags: `docs/stages/LOOP_CompleteLoopJoins.md:3` still says the claim market reading is OPEN. `CompleteLoopClaims.date_market_exists` closes that step. `docs/stages/LOOP_CompleteLoopWitnesses.md:3` has no file label. `docs/stages/LOOP_CompleteLoopWorkers.md:3` has no file label, only per result labels.

## 2. Hypotheses

Bundled conditions are expanded in the key after the table. The flag lists hypotheses the stage note does not mention in name or plain words. Data binders are listed with the hypotheses. They are not counted as missing conditions.

| File:line | Headline | Every binder in the Lean statement | Note flag |
| --- | --- | --- | --- |
| formal/CompleteLoopCRRA.lean:91 | `crra_owner_choice` | `{σ β R W : ℝ}; (hσ : 0 < σ); (hσ1 : σ ≠ 1); (hβ : 0 < β); (hR : 0 < R); (hk : β * R ^ (1 - σ) < 1); (hW : 0 < W)` | FLAG: note does not mention hσ1, hβ, hR, hk, hW. |
| formal/CompleteLoopCRRA.lean:220 | `crra_loop_closes` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (σ : I → ℝ); (hσ : ∀ i, 0 < σ i); (hk : ∀ i, P.β i * growth P ^ (1 - σ i) < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hCap : PriceCapacity (crraPar P σ)); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α)` | FLAG: note does not mention hP, hσ, hk, hx0, hCap, hLevy. |
| formal/CompleteLoopCRRADated.lean:177 | `dated_crra_bellman` | `(H : PathHyp σ β R k); (t : ℕ); {W : ℝ}; (hW : 0 < W)` | FLAG: note does not mention PathHyp fields σ≠1, β>0, R>0, k<1; hW. |
| formal/CompleteLoopCRRADated.lean:210 | `step_bellman` | `{σ β R z1 : ℝ}; (hσ : 0 < σ); (hσ1 : σ ≠ 1); (hβ : 0 < β); (hR : 0 < R); (hk : β * R ^ (1 - σ) < 1); (hz1 : 0 < z1); {W : ℝ}; (hW : 0 < W)` | FLAG: note does not mention hσ, hσ1, hβ, hR, hk, hz1, hW. |
| formal/CompleteLoopCRRAGeneric.lean:292 | `crra_production_equilibrium` | `{P : CanonicalPrimitives I κ J}; {F : ℝ → ℝ}; {σ : I → ℝ}; {m M ρlo : ℝ}; (H : CBase P F σ m M ρlo); (hbot : Bot F m ρlo); (T : ℕ)` | FLAG: note does not mention CBase fields other than F properties; Bot. |
| formal/CompleteLoopCRRAGeneric.lean:564 | `crra_infinite_equilibrium` | `{P : CanonicalPrimitives I κ J}; {F : ℝ → ℝ}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : IHyp P F σ m M ρlo k)` | FLAG: note does not mention IHyp fields other than F properties. |
| formal/CompleteLoopCRRAInfinite.lean:280 | `crra_infinite_equilibrium` | `[DecidableEq J]; {P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : IHyp P σ m M ρlo k)` | FLAG: note does not mention IHyp fields other than F properties. |
| formal/CompleteLoopCRRAInfinite.lean:436 | `crra_slack` | `[DecidableEq J]; {P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : IHyp P σ m M ρlo k); (hD : DemandAtBand P M); {L : ℕ → ℝ}; (hL : IsInfEq P σ m M L); (t : ℕ)` | FLAG: note does not mention hL IsInfEq. |
| formal/CompleteLoopCRRAProduction.lean:328 | `crra_production_equilibrium` | `[DecidableEq J]; {P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo : ℝ}; (H : CBase P σ m M ρlo); (hbot : Bot P m ρlo); (T : ℕ)` | FLAG: note does not mention CBase fields other than F properties; Bot. |
| formal/CompleteLoopChain.lean:87 | `chain_closes` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); {m M : ℝ}; (hB : Band P m M); (hD : DemandAtBand P M); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ)` | FLAG: note does not mention hP, hβ1, hB, hD, hx0. |
| formal/CompleteLoopChainCRRA.lean:101 | `crra_chain_closes` | `{P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : IHyp P σ m M ρlo k); (hD : DemandAtBand P M); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ)` | FLAG: note does not mention H IHyp, hD, hx0. |
| formal/CompleteLoopClaims.lean:72 | `date_market_exists` | `{H : Type*}; [Fintype H]; [Nonempty H]; (β W : H → ℝ); (g ι : ℝ); (hβ : ∀ i, 0 < β i); (hβ1 : ∀ i, β i < 1); (hW : ∀ i, 0 < W i); (hg : 0 < g); (hι : 0 < ι)` | FLAG: note does not mention hβ, hβ1, hW, hg. |
| formal/CompleteLoopClaims.lean:114 | `price_tendsto_book_value` | `{β g W : ℝ}; (hβ : 0 < β); (hg : 0 < g); (hW : 0 < W)` | FLAG: note does not mention hβ, hg, hW. |
| formal/CompleteLoopClaims.lean:199 | `book_value_exact` | `{H : Type*}; [Fintype H]; [Nonempty H]; (β W : H → ℝ); (g : ℝ); (hβ : ∀ i, 0 < β i); (hβ1 : ∀ i, β i < 1); (hW : ∀ i, 0 < W i); (hg : 0 < g)` | FLAG: note does not mention hβ, hβ1, hW, hg. |
| formal/CompleteLoopCore.lean:337 | `loop_closes_quantities` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α)` |  |
| formal/CompleteLoopCore.lean:443 | `loop_closes_complete` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hCap : PriceCapacity P); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α)` |  |
| formal/CompleteLoopCore.lean:495 | `joint_fixed_point` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hCap : PriceCapacity P); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α)` |  |
| formal/CompleteLoopDisturbanceLaw.lean:60 | `institution_survives_forever` | `(P : List Disturbance → Disturbance → ℝ); (hP0 : ∀ h ω, 0 ≤ P h ω); (hP1 : ∀ h, ∑ ω, P h ω = 1); {x0 : InstitutionalState}; (hx0 : InstitutionalViability x0)` | FLAG: note does not mention hP0, hP1, hx0. |
| formal/CompleteLoopDisturbanceLaw.lean:108 | `chain_survives_forever` | `(P : List Disturbance → Disturbance → ℝ); (hP0 : ∀ h ω, 0 ≤ P h ω); (hP1 : ∀ h, ∑ ω, P h ω = 1); (hc : ∀ h, P h Disturbance.costSurge = 0)` | FLAG: note does not mention hP0, hP1. |
| formal/CompleteLoopHouseholds.lean:183 | `humanWealth_fixed_point` | `[Nonempty H]; (h : HReg P ℓ u s0)` | FLAG: note does not mention HReg fields. |
| formal/CompleteLoopHouseholds.lean:308 | `household_optimal` | `[Nonempty H]; (h : HReg P ℓ u s0); (j : H); (T : ℕ); {c F : ℕ → ℝ}; (hF0 : F 0 = Fh P ℓ u s0 j 0); (hFn : ∀ t, 0 ≤ F t); (hc : ∀ t, t < T → 0 < c t); (hb : ∀ t, t < T → c t + F (t + 1) = growth P * F t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t))` | FLAG: note does not mention HReg fields, hF0, hFn, hc, hb. |
| formal/CompleteLoopHouseholds.lean:425 | `households_close` | `[Nonempty H]; (h : HReg P ℓ u s0); (hgb : ∀ j, growth P * P.β j ≤ 1); (hCap : FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j); (hs0 : InstitutionalViability s0)` | FLAG: note does not mention HReg fields, hgb, hCap, hs0. |
| formal/CompleteLoopJoins.lean:133 | `kern_eq_successorKernel` | `(par : ComputeEquilibriumParams I κ J); (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I); (b : InvariantDomainAndTruncation.DomainBounds)` | FLAG: note does not mention par, menu, b are supplied objects. |
| formal/CompleteLoopJoins.lean:178 | `kernel_recursive` | `(par : ComputeEquilibriumParams I κ J); (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I); (b : InvariantDomainAndTruncation.DomainBounds); {s : ESCBookBudgetDynamics.EndogenousState I P J}; (hs : s ∈ SuccessorViabilityKernel (P := P) par menu b)` | FLAG: note does not mention hs. |
| formal/CompleteLoopJoins.lean:245 | `complete_start_in_kernel` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hCap : PriceCapacity P); {x0 : InstitutionalState}; (hx0 : InstitutionalViability x0)` | FLAG: note does not mention hP, hCap, hx0. |
| formal/CompleteLoopJoins.lean:499 | `clearing_at` | `{P : CanonicalPrimitives I κ J}; (hP : Regular P); {K : ℝ}; (hK : 0 < K)` | FLAG: note does not mention hP. |
| formal/CompleteLoopJoins.lean:546 | `b1_loop_closes` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α)` | FLAG: note does not mention hP, hβ1, hx0, hLevy. |
| formal/CompleteLoopJoins.lean:625 | `w4_rent_upkeep` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (t : ℕ); {q δB r X : ℝ}; (hq : 0 < q); (hd : 0 ≤ δB); (hX : 0 ≤ X); (hr : 0 ≤ r)` | FLAG: note does not mention hP, hq, hd, hX, hr. |
| formal/CompleteLoopJoins.lean:357 | `b5_same_path` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hδ : P.δ = 1); {b : ℝ}; (hβ : ∀ i, P.β i = b); (t : ℕ)` | FLAG: note does not mention hP. |
| formal/CompleteLoopJoins.lean:378 | `b5_converges` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hδ : P.δ = 1); {b : ℝ}; (hβ : ∀ i, P.β i = b); (hαγ : P.α + P.γ < 1)` | FLAG: note does not mention hP. |
| formal/CompleteLoopJoins.lean:441 | `b2_claim_price` | `{I κ J : Type*}; (P : CanonicalPrimitives I κ J); (q : ℝ)` |  |
| formal/CompleteLoopProduction.lean:459 | `loop_closes_production` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); {m M : ℝ}; (hB : Band P m M); (hD : DemandAtBand P M); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ)` | FLAG: note does not mention hP, hβ1, hD, hx0, hLevy. |
| formal/CompleteLoopProduction.lean:604 | `prod_joint_fixed_point` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); {m M : ℝ}; (hB : Band P m M); (hD : DemandAtBand P M); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ)` | FLAG: note does not mention hP, hβ1, hB, hD, hx0, hLevy. |
| formal/CompleteLoopRationed.lean:175 | `clearQ` | `{K : ℝ}; (hK : 0 < K)` | FLAG: note does not mention section hP Regular, hK. |
| formal/CompleteLoopRationed.lean:187 | `outR_market` | `{K : ℝ}; (hK : 0 < K)` | FLAG: note does not mention section hP Regular, hK. |
| formal/CompleteLoopRationed.lean:204 | `compute_share` | `(hαγ : P.α + P.γ < 1); {K : ℝ}; (hK : 0 < K)` | FLAG: note does not mention section hP Regular, hαγ, hK. |
| formal/CompleteLoopRationed.lean:157 | `resR_props` | `(hαγ : P.α + P.γ < 1)` | FLAG: note does not mention section hP Regular, hαγ. |
| formal/CompleteLoopRationed.lean:220 | `rationed_equilibrium` | `{P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : CompleteLoopCRRAGeneric.IHyp P (resR P) σ m M ρlo k); (hαγ : P.α + P.γ < 1)` | FLAG: note does not mention H IHyp, hαγ. |
| formal/CompleteLoopRationed.lean:397 | `rationed_chain_closes` | `{P : CanonicalPrimitives I κ J}; {σ : I → ℝ}; {m M ρlo k : ℝ}; (H : CompleteLoopCRRAGeneric.IHyp P (resR P) σ m M ρlo k); (hαγ : P.α + P.γ < 1); (u : ℝ); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ)` | FLAG: note does not mention H IHyp, hαγ, hx0, hLevy. |
| formal/CompleteLoopSavingWorkers.lean:88 | `log_plan_optimal` | `{β : ℝ}; {R Om y Fs c F : ℕ → ℝ}; (hβ : 0 < β); (hβ1 : β < 1); (hR : ∀ t, 0 < R t); (hOm : ∀ t, 0 < Om t); (hgrow : ∀ t, Om (t + 1) = β * R (t + 1) * Om t); (hbs : ∀ t, (1 - β) * Om t + Fs (t + 1) = R t * Fs t + y t); (hcap : ∀ t, R t * Fs t ≤ Om t); (T : ℕ); (hF0 : F 0 = Fs 0); (hFn : ∀ t, 0 ≤ F t); (hc : ∀ t, t < T → 0 < c t); (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t)` | FLAG: note does not mention hβ, hβ1, hR, hOm, hgrow, hbs, hcap, hF0, hFn, hc, hb. |
| formal/CompleteLoopSavingWorkers.lean:658 | `humanWealth_fixed_point` | `(v : ℝ)` | FLAG: note does not mention section P, ℓ, lam and SHyp fields. |
| formal/CompleteLoopSavingWorkers.lean:792 | `saving_workers_close` | `{P : CanonicalPrimitives I κ J}; {ℓ : I → ℝ}; {lam : ℕ → ℝ}; (h : SHyp P ℓ lam)` | FLAG: note does not mention SHyp fields. |
| formal/CompleteLoopSavingWorkers.lean:879 | `saving_chain_closes` | `{P : CanonicalPrimitives I κ J}; {ℓ : I → ℝ}; {u : ℝ}; {x0 : InstitutionalState}; {d : ℕ → Disturbance}; (h : SHyp P ℓ (lamI u x0 d)); (hu : 0 ≤ u); (hx0 : InstitutionalViability x0); (hPL : CompleteLoopHouseholds.PatientLabour P ℓ)` | FLAG: note does not mention SHyp fields, hu, hx0. |
| formal/CompleteLoopTrajLaw.lean:127 | `trajLaw_const_eq_infinitePi` | `{p : Ω → ℝ}; (hp0 : ∀ ω, 0 ≤ p ω); (hp1 : ∑ ω, p ω = 1)` | FLAG: note does not mention hp0, hp1. |
| formal/CompleteLoopTrajLaw.lean:182 | `infinitePi_eq_trajLaw` | `(ν : Measure Ω); [IsProbabilityMeasure ν]` | FLAG: note does not mention IsProbabilityMeasure ν. |
| formal/CompleteLoopWorkers.lean:73 | `hand_to_mouth_optimal` | `{β : ℝ}; {y R c F : ℕ → ℝ}; (hβ : 0 < β); (hy : ∀ t, 0 < y t); (hR : ∀ t, 0 < R t); (hgrow : ∀ t, β * R (t + 1) * y t ≤ y (t + 1)); (T : ℕ); (hF : Feasible y R c F T)` | FLAG: note does not mention hβ, hy, hR, hF Feasible. |
| formal/CompleteLoopWorkers.lean:194 | `workers_choose_no_claims` | `(P : CanonicalPrimitives I κ J); (hP : Regular P); (u : ℝ); (x0 : InstitutionalState); (hLevy : u * (4 * (adminCost x0 : ℝ)) < 1 - P.α); {βw : ℝ}; (hβw : 0 < βw); (hle : ∀ i, βw ≤ P.β i); (T : ℕ); {c F : ℕ → ℝ}; (hF : Feasible (coreIncome P u x0 (fun _ => Disturbance.none)) (fun _ => growth P) c F T)` | FLAG: note does not mention hP, hβw, hF Feasible. |
| formal/CompleteLoopWorkers.lean:242 | `workers_choose_no_claims_production` | `(P : CanonicalPrimitives I κ J); (u : ℝ); (x0 : InstitutionalState); (d : ℕ → Disturbance); {βw : ℝ}; (hβw : 0 < βw); (hpos : ∀ t, 0 < prodIncome P u x0 d t); (hR : ∀ t, 0 < Rt P t); (hgrow : ∀ t, βw * Rt P (t + 1) * prodIncome P u x0 d t ≤ prodIncome P u x0 d (t + 1)); (T : ℕ); {c F : ℕ → ℝ}; (hF : Feasible (prodIncome P u x0 d) (Rt P) c F T)` | FLAG: note does not mention hβw, hpos, hR, hF Feasible. |
| formal/EndogenousLoopKappa.lean:215 | `settlement_exact_iff_pinned` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); (k : I → ℝ)` | FLAG: note does not mention hP. |
| formal/EndogenousLoopKappa.lean:306 | `capital_law_sums_optimal_saving` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); (t : ℕ)` | FLAG: note does not mention hP. |
| formal/EndogenousLoopKappa.lean:317 | `owner_bellman` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); (hβ1 : ∀ i, P.β i < 1); (t : ℕ); (i : I)` | FLAG: note does not mention hP, hβ1. |
| formal/EndogenousLoopKappa.lean:373 | `successor_optimal_iff_equal_patience` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); {K : ℝ}; (hK : 0 < K); {x : I → ℝ}; (hx : ∀ i, 0 < x i); (hxsum : (∑ i, x i) = 1)` | FLAG: note does not mention hP, hK, hx, hxsum. |
| formal/EndogenousLoopKappa.lean:518 | `knife_edge_forced_any_policy` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); {i : I}; (hmax : ∀ j, j ≠ i → P.β j < P.β i); (r : ℕ → ℝ); (hr : ∀ t, r t ≤ 1); (f : ℕ → ℝ); (hfloor : ∀ t, 1 ≤ f t); {R0 : ℝ}; (hPrice : DatedPriceSlack P); (hstock : ∀ t, 0 ≤ policyStock P R0 r f t)` | FLAG: note does not mention hP, hmax, hr, hfloor, hPrice, hstock. |
| formal/EndogenousLoopKappa.lean:573 | `loop_closes_fixed_capacity_indexed` | `[Nonempty I]; (P : CanonicalPrimitives I κ J); (hP : Regular P); {R0 B : ℝ}; (hR0 : 0 ≤ R0); (hR0B : R0 ≤ B); (x0 : InstitutionalState); (hx0 : InstitutionalViability x0); (d : ℕ → Disturbance); {φ : ℝ}; (hCap : PriceCapacity P); (hD : SavingWithinInvestment P); (hcov : RetentionCovers P φ); (hidx : IndexedFunding P x0 d φ)` | FLAG: note does not mention hP, hR0, hR0B, hx0, hCap, hD. |

Headlines with a note omission flag: 50.

Key. `PathHyp` fields: `0 < σ`, `σ ≠ 1`, `0 < β`, positive returns, `k < 1`, discounted factor at most `k` (`formal/CompleteLoopCRRADated.lean:76`).
Generic `CBase` fields: Regular, F positive, F increasing, F continuous, return falling, curvature positive and not one, band contains K0, `F M ≤ M`, `ρlo > 0`, discounted factor below one, saving factor at least `ρlo` (`formal/CompleteLoopCRRAGeneric.lean:81`). `Bot` is the lower band (`formal/CompleteLoopCRRAGeneric.lean:98`). Generic `IHyp` adds Bot and a uniform discounted factor bound (`formal/CompleteLoopCRRAGeneric.lean:358`).
Production `CBase` fields: Regular, `α + γ < 1`, curvature positive and not one, band contains K0, `res M ≤ M`, `ρlo > 0`, discounted factor below one, saving factor at least `ρlo` (`formal/CompleteLoopCRRAProduction.lean:97`). Production `IHyp` adds Bot and the uniform bound (`formal/CompleteLoopCRRAInfinite.lean:74`).
`Band` fields: positive lower edge, band contains K0, top and bottom capital bounds (`formal/CompleteLoopProduction.lean:191`). `DemandAtBand` is demand at unit cost fitting capacity at M (`formal/CompleteLoopProduction.lean:199`).
`HReg` fields: Regular, patience below one, labour shares nonnegative and summing to one, levy below the wage share (`formal/CompleteLoopHouseholds.lean:82`). `PatientLabour` says labour sits only with most patient households (`formal/CompleteLoopHouseholds.lean:388`).
`SHyp` fields: Regular, full depreciation, patience below one, labour shares nonnegative and summing to one, levy share nonnegative and below the remaining share (`formal/CompleteLoopSavingWorkers.lean:228`).
`RetentionCovers` and `IndexedFunding` are defined at `formal/EndogenousLoopKappa.lean:536` and `formal/EndogenousLoopKappa.lean:542`.

## 3. Witness and NEGATIVE census

| File:line | Headline | Witness | Applies by name | Whole conclusion | NEGATIVE | Flag |
| --- | --- | --- | --- | --- | --- | --- |
| formal/CompleteLoopCRRA.lean:91 | `crra_owner_choice` | crra_owner_choice_instance:323 | yes | yes | log_rule_breaks_crra_euler_NEGATIVE:262 | FLAG: NEGATIVE tests log rule, not one dropped hypothesis. |
| formal/CompleteLoopCRRA.lean:220 | `crra_loop_closes` | crra_witness:288 | yes | no, CompleteProperties and owner 0 optimality only | crra_fails_without_kappa_bound:369 | FLAG: Witness is not the whole conclusion. |
| formal/CompleteLoopCRRADated.lean:177 | `dated_crra_bellman` | dated_crra_bellman_instance:296 | yes | yes, type_of | constant_rule_fails_NEGATIVE:314 | FLAG: NEGATIVE does not drop PathHyp. |
| formal/CompleteLoopCRRADated.lean:210 | `step_bellman` | step_bellman_instance:302 | yes | yes, type_of | none | FLAG: No NEGATIVE. |
| formal/CompleteLoopCRRAGeneric.lean:292 | `crra_production_equilibrium` | none for Generic; production and rationed instances only | no | no | none for Generic | FLAG: No Generic witness or NEGATIVE. |
| formal/CompleteLoopCRRAGeneric.lean:564 | `crra_infinite_equilibrium` | rationed_witness:338, indirect | no | no | none for Generic | FLAG: No Generic witness or NEGATIVE. |
| formal/CompleteLoopCRRAInfinite.lean:280 | `crra_infinite_equilibrium` | crra_infinite_witness:312 or rationed_witness:338 | yes | no, IsInfEq only | crra_infinite_fails_without_bot_NEGATIVE:379 | FLAG: Witness omits shares, optimality and clearing legs. |
| formal/CompleteLoopCRRAInfinite.lean:436 | `crra_slack` | crra_slack_witness:464 | yes | yes | none | FLAG: No NEGATIVE without DemandAtBand. |
| formal/CompleteLoopCRRAProduction.lean:328 | `crra_production_equilibrium` | crra_production_witness:438 | no, fixed point only | no | crra_production_fails_without_bot_NEGATIVE:451 | FLAG: Witness does not apply the equilibrium theorem. |
| formal/CompleteLoopChain.lean:87 | `chain_closes` | chain_witness:150 plus production_worker_witness:105 | yes | no, ProdProperties and worker clause only | cost_surge_NEGATIVE:192 | FLAG: Witness omits events, evidence, recognition, contracts and financing legs. |
| formal/CompleteLoopChainCRRA.lean:101 | `crra_chain_closes` | crra_chain_witness:137 | yes | yes | crra_chain_cost_surge_NEGATIVE:155 | FLAG: NEGATIVE states levy failure, not full chain failure. |
| formal/CompleteLoopClaims.lean:72 | `date_market_exists` | claims_witness:138 | yes | yes | exchange_not_book_value_NEGATIVE:125 | FLAG: NEGATIVE is not one dropped hypothesis. |
| formal/CompleteLoopClaims.lean:114 | `price_tendsto_book_value` | price_tendsto_book_value_instance:318 | yes | yes | exchange_not_book_value_NEGATIVE:125 | FLAG: NEGATIVE is the positive floor boundary. |
| formal/CompleteLoopClaims.lean:199 | `book_value_exact` | book_value_exact_instance:310 | yes | yes, type_of | exchange_not_book_value_NEGATIVE:125 | FLAG: NEGATIVE is not one dropped hypothesis. |
| formal/CompleteLoopCore.lean:337 | `loop_closes_quantities` | complete_witness:609 through loop_closes_complete | no | yes, stronger CompleteProperties | complete_fails_without_levy_bound:631 | FLAG: Witness and NEGATIVE use CompleteProperties, not quantities alone. |
| formal/CompleteLoopCore.lean:443 | `loop_closes_complete` | complete_witness:609 | yes | yes | complete_fails_without_levy_bound:631; complete_fails_without_capacity:670 |  |
| formal/CompleteLoopCore.lean:495 | `joint_fixed_point` | complete_witness:609 | yes | yes | free_map_not_unique_NEGATIVE:537 | FLAG: NEGATIVE changes the map. |
| formal/CompleteLoopDisturbanceLaw.lean:60 | `institution_survives_forever` | survival_witness:261 | yes | yes | nonviable_start_NEGATIVE:274 |  |
| formal/CompleteLoopDisturbanceLaw.lean:108 | `chain_survives_forever` | survival_witness:261 | yes | yes | always_surge_NEGATIVE:132 |  |
| formal/CompleteLoopHouseholds.lean:183 | `humanWealth_fixed_point` | humanWealth_witness:198 | yes | yes, type_of | fails_without_patient_labour:572 | FLAG: NEGATIVE tests no borrowing, not the fixed point. |
| formal/CompleteLoopHouseholds.lean:308 | `household_optimal` | household_optimal_witness:194 | yes | yes, type_of | fails_without_patient_labour:572 | FLAG: NEGATIVE does not test optimality. |
| formal/CompleteLoopHouseholds.lean:425 | `households_close` | households_witness:189 | yes | yes, type_of | fails_without_patient_labour:572 | FLAG: PatientLabour is a conclusion condition, not a headline hypothesis. |
| formal/CompleteLoopJoins.lean:133 | `kern_eq_successorKernel` | w3_witness:196, recursive leg only | no | no | w3_NEGATIVE:209 | FLAG: No equality witness. NEGATIVE is not one dropped hypothesis. |
| formal/CompleteLoopJoins.lean:178 | `kernel_recursive` | w3_witness:196 | yes | yes | w3_NEGATIVE:209 |  |
| formal/CompleteLoopJoins.lean:245 | `complete_start_in_kernel` | complete_start_witness:204 | yes | yes, type_of | start_outside_kernel_NEGATIVE:216 |  |
| formal/CompleteLoopJoins.lean:499 | `clearing_at` | b1_witness:581, date zero only | yes | no | b1_pinned_price_NEGATIVE:607 | FLAG: Witness does not state every capital or uniqueness. |
| formal/CompleteLoopJoins.lean:546 | `b1_loop_closes` | b1_witness:581 | yes | no, quantities and date zero clearing only | b1_pinned_price_NEGATIVE:607 | FLAG: Witness and NEGATIVE are partial. |
| formal/CompleteLoopJoins.lean:625 | `w4_rent_upkeep` | w4_witness:638 | yes | no, one project only | w4_slack_NEGATIVE:651 | FLAG: Witness is not the whole iff. |
| formal/CompleteLoopJoins.lean:357 | `b5_same_path` | b5_witness:172 | yes | yes | b5_unequal_patience_NEGATIVE:394 |  |
| formal/CompleteLoopJoins.lean:378 | `b5_converges` | b5_witness:172 | yes | yes | b5_unequal_patience_NEGATIVE:394 | FLAG: NEGATIVE tests same path, not convergence failure. |
| formal/CompleteLoopJoins.lean:441 | `b2_claim_price` | none | no | no | b2_NEGATIVE:452 | FLAG: No witness. |
| formal/CompleteLoopProduction.lean:459 | `loop_closes_production` | production_witness:736 | yes | yes | production_fails_without_demand_bound:792; production_fails_without_levy_bound:827 |  |
| formal/CompleteLoopProduction.lean:604 | `prod_joint_fixed_point` | production_witness:736 | yes | yes | production_fails_without_demand_bound:792 | FLAG: NEGATIVE states ProdProperties failure. |
| formal/CompleteLoopRationed.lean:175 | `clearQ` | rationed_witness:338, indirect | no | no | pinned_price_fails_in_band_NEGATIVE:348 | FLAG: No direct witness or NEGATIVE. |
| formal/CompleteLoopRationed.lean:187 | `outR_market` | rationed_witness:338, indirect | no | no | pinned_price_fails_in_band_NEGATIVE:348 | FLAG: No direct witness or NEGATIVE. |
| formal/CompleteLoopRationed.lean:204 | `compute_share` | rationed_witness:338, indirect | no | no | none | FLAG: No direct witness or NEGATIVE. |
| formal/CompleteLoopRationed.lean:157 | `resR_props` | rationed_witness:338, indirect | no | no | none | FLAG: No direct witness or NEGATIVE. |
| formal/CompleteLoopRationed.lean:220 | `rationed_equilibrium` | rationed_witness:338 | yes | no, IsInfEq and rent only | pinned_price_fails_in_band_NEGATIVE:348 | FLAG: Witness omits optimality, share, clearing and upkeep legs. |
| formal/CompleteLoopRationed.lean:397 | `rationed_chain_closes` | rationed_chain_witness:434 | yes | yes | pinned_price_fails_in_band_NEGATIVE:348 | FLAG: NEGATIVE does not drop one chain hypothesis. |
| formal/CompleteLoopSavingWorkers.lean:88 | `log_plan_optimal` | saving_witness:995, indirect | no | no | impatient_worker_borrows_NEGATIVE:1045 | FLAG: No direct witness or NEGATIVE. |
| formal/CompleteLoopSavingWorkers.lean:658 | `humanWealth_fixed_point` | saving_witness:995 | yes | yes, v0 equals 15/17 | impatient_worker_borrows_NEGATIVE:1045 | FLAG: NEGATIVE tests PatientLabour, not the fixed point. |
| formal/CompleteLoopSavingWorkers.lean:792 | `saving_workers_close` | saving_witness:995 | yes | yes | impatient_worker_borrows_NEGATIVE:1045 | FLAG: PatientLabour is not an SHyp field. |
| formal/CompleteLoopSavingWorkers.lean:879 | `saving_chain_closes` | saving_witness:995 | yes | yes | impatient_worker_borrows_NEGATIVE:1045 |  |
| formal/CompleteLoopTrajLaw.lean:127 | `trajLaw_const_eq_infinitePi` | b4_witness:204 | yes | yes | persistent_shocks_NEGATIVE:227 |  |
| formal/CompleteLoopTrajLaw.lean:182 | `infinitePi_eq_trajLaw` | infinitePi_instance:336 | yes | yes, type_of | persistent_shocks_NEGATIVE:227 |  |
| formal/CompleteLoopWorkers.lean:73 | `hand_to_mouth_optimal` | worker_witness:270 through workers_choose_no_claims | no | yes, concrete income and return | saving_strictly_better_NEGATIVE:131 | FLAG: Witness does not apply it by name. |
| formal/CompleteLoopWorkers.lean:194 | `workers_choose_no_claims` | worker_witness:270 | yes | yes | patient_worker_saves_NEGATIVE:285 | FLAG: NEGATIVE does not restate other hypotheses. |
| formal/CompleteLoopWorkers.lean:242 | `workers_choose_no_claims_production` | production_worker_witness:105 | yes | yes | production_worker_saves_NEGATIVE:136 |  |
| formal/EndogenousLoopKappa.lean:215 | `settlement_exact_iff_pinned` | kappa_household_witness:711, one direction | yes | no | adopted_kappa_not_pinned_NEGATIVE:262 | FLAG: Witness is not the whole iff. |
| formal/EndogenousLoopKappa.lean:306 | `capital_law_sums_optimal_saving` | kappa_household_witness:711 | yes | yes | adopted_kappa_underfunds:274 | FLAG: NEGATIVE tests settlement, not this identity. |
| formal/EndogenousLoopKappa.lean:317 | `owner_bellman` | owner_bellman_instance:330 | yes | yes, type_of | none | FLAG: No NEGATIVE. |
| formal/EndogenousLoopKappa.lean:373 | `successor_optimal_iff_equal_patience` | kappa_household_witness:711, unequal leg | yes | no | kappa_household_witness:711 | FLAG: No separate NEGATIVE theorem. |
| formal/EndogenousLoopKappa.lean:518 | `knife_edge_forced_any_policy` | none | no | no | policy_stock_fails_when_shrinking:444 | FLAG: No witness. NEGATIVE is a supporting result. |
| formal/EndogenousLoopKappa.lean:573 | `loop_closes_fixed_capacity_indexed` | indexed_witness:672 | yes | yes | loop_fails_without_indexed_funding:690 |  |

Headlines listed: 54. Flagged headlines: 42. Unflagged headlines: 12.

Fixed since `complete_core_census.md` at 27a09cd: dated and step Bellman instances, book value and price limit instances, CRRA owner choice instance, owner Bellman instance, infinite product instance, household witnesses, complete start witness and NEGATIVE, survival witness, B5 witness, production worker witness and NEGATIVE, whole CRRA chain witness, rationed chain witness, saving witness. The old census had 42 headlines and 34 flags. This head has 54 headlines. Twelve headlines are new. The flag count is not directly comparable.
Still open: Generic equilibrium witnesses and NEGATIVEs, direct rationed quantity and share witnesses, direct log plan witness, step Bellman NEGATIVE, CRRA slack NEGATIVE, owner Bellman NEGATIVE, B2 witness, knife edge witness, and the partial witnesses and NEGATIVEs flagged in the table.

## 4. Counts

| Source | Modules | Audited declarations | Flag |
| --- | ---: | ---: | --- |
| evidence/verification-manifest.json | 1,909 | 19,031 |  |
| README.md:9 | 1,909 | 19,031 |  |
| docs/PROGRAMME_STATUS.md:3 | 1,909 | 19,031 |  |

Counts agree. Latest stage in the manifest is 2040. README and programme status also say stages up to 2040.

## 5. Limit lines closed by a later file

| File:line | Limit line | Closed by |
| --- | --- | --- |
| docs/stages/LOOP_CompleteLoopCRRA.md:17 | CRRA with a changing return | `CompleteLoopCRRAProduction.crra_production_equilibrium; CompleteLoopCRRAInfinite.crra_infinite_equilibrium; CompleteLoopChainCRRA.crra_chain_closes` |
| formal/CompleteLoopCRRADated.lean:38 | general equilibrium on the production core not built here | `CompleteLoopCRRAProduction.crra_production_equilibrium` |
| docs/stages/LOOP_CompleteLoopCRRAInfinite.md:18 | output at rationed compute not built | `CompleteLoopRationed.rationed_equilibrium` |
| formal/CompleteLoopChain.lean:47 | CRRA owners not joined to the chain | `CompleteLoopChainCRRA.crra_chain_closes` |
| formal/CompleteLoopChain.lean:50 | saving workers with varying funding and production not built | `CompleteLoopSavingWorkers.saving_chain_closes` |
| formal/CompleteLoopChain.lean:52 | rationed compute output and rent not built | `CompleteLoopRationed.rationed_chain_closes` |
| docs/stages/LOOP_CompleteLoopJoins.md:3 | claim market reading OPEN | `CompleteLoopClaims.date_market_exists` |
| formal/CompleteLoopJoins.lean:59 | claim market E1 and E3 reading not built here | `CompleteLoopClaims.date_market_exists` |
| formal/CompleteLoopProduction.lean:71 | CRRA on the production core not built here | `CompleteLoopCRRAProduction.crra_production_equilibrium` |
| docs/stages/LOOP_CompleteLoopWorkers.md:17 | joint fixed point with patient saving workers not built | `CompleteLoopHouseholds.households_close; CompleteLoopSavingWorkers.saving_workers_close` |
| formal/CompleteLoopWorkers.lean:46 | joint fixed point with patient saving workers not built | `CompleteLoopHouseholds.households_close; CompleteLoopSavingWorkers.saving_workers_close` |
| formal/EndogenousLoopKappa.lean:67 | workers not claimed | `CompleteLoopWorkers.workers_choose_no_claims; CompleteLoopSavingWorkers.saving_workers_close` |
| formal/CompleteLoopCore.lean:57 | workers saving is a separate stage | `CompleteLoopHouseholds.households_close; CompleteLoopSavingWorkers.saving_workers_close` |

Closed limit lines listed: 13. Still open limit lines include the mixed constrained household case, depreciation below one for saving workers, one path with CRRA owners and saving workers together, the knife edge witness, and the CRRA slack NEGATIVE.

## 6. Changed file search

Changed files against main `8065d37`: 61. Added lines were searched.
Hits for sorry: 0. Hits for axiom as a word: 0. Hits for native_decide: 0. Hits for em dash: 0. Hits for Claude: 0. Hits for AI as a word: 0. Hits for generated: 0. Hits for co-author: 0.
Author lines: 38. Every one says Shehzad Ahmed. Lean author lines are at line 4 in each of the 19 Lean files. Note author lines are in the 19 LOOP notes. No other author, co-author or tool name was found in added lines.
Axiom logs list only propext, Classical.choice and Quot.sound, or a subset. No sorryAx appears in the new axiom logs.

## 7. CI watch

| Head | Branch | Run | Result |
| --- | --- | ---: | --- |
| 1b72424 | closure-docs-partial-seven-8065d37 | 51034792808 | in progress at last check |
| c71b13b | closure-complete-loop-core | 51036447828 | in progress at last check |
| none | closure-core-votes | none | branch does not exist at last check |

Watch remains open. Recheck every 30 minutes. Report each change.
