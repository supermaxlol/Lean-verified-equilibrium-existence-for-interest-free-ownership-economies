# Weak-piece ledger — archive scan, 2026-12-21 (triaged)

Source: read-only scan of `closure-backfill-archive-019abda`, reported 12:54 Dhaka.
Scope: 808 changed formal files, 1,712 added theorems (791 NEGATIVE-type, 806 witness-named).
Method: syntactic/conservative — counts below are a floor, not a semantic census.
Witness application-by-name is otherwise strong: 755/806 claim a theorem and apply at least one claimed name.

Triage added 2026-12-21: every entry below carries a one-line honest fix — for a
NEGATIVE, the named headline hypothesis it should drop (all other headline hypotheses
retained, conclusion stated as the headline's, i.e. `¬ ∀ params, retained → conclusion`
at a concrete counterexample); for a witness, the headline it should apply by name at
concrete values. Tag **SMALL** = rewrite a few lines: counterexample/witness values
already exist in the file and retained hypotheses discharge by `norm_num`/`decide`.
Tag **PROOF** = needs a new argument: retained hypotheses are structural (optimality,
existence, continuity, integrals, many-field models), a general headline must first be
stated, or a counterexample/model must be constructed and verified.

Status updates since the scan:
- Stages 1050/1052 received composition NEGATIVEs in re-add `8505856`
  (`EvidenceEconomy.lean:86-96` dropping `hp`; `TruthfulReporting.lean:88-102`
  dropping `hk2`); CI `50746128612` SUCCESS and head `4b1623c` CI `50753844923`
  SUCCESS, so both are **FIXED**, not pending.
- Twelve class-1 NEGATIVEs were restated theorem-shaped in `4b1623c`
  ("State twelve backfill NEGATIVEs as the theorem with a hypothesis dropped"),
  CI `50753844923` SUCCESS: stages 800, 817, 938, 1027, 1051, 1054, 1056, 1059,
  1099, 1117, 1143, 1210 are **FIXED** as NEGATIVEs. Their class-6 arithmetic
  witnesses (938, 1027, 1099, 1117, 1143, 1210) remain OPEN below.
- Everything else is OPEN. Suggested order: SMALL entries first (class 1, then 4/5
  headline mismatch, then 2/3/6 in stage order), batched ≤25 stages per CI cycle;
  PROOF entries after, each with its model/headline work named.

## 1. Pure-arithmetic NEGATIVEs (18) — drop no named hypothesis

| File (formal/) | Line | Stage | Status | Tag | Honest fix (one line) |
|---|---|---|---|---|---|
| AdversarialComputeEvidence | 125 | 1143 | FIXED (4b1623c) | SMALL | Done: `¬ ∀ price a F, price - a * F ≤ 0`, dropping `h` of `false_job_unprofitable`. |
| AppealsCorrection | 87 | 1056 | FIXED (4b1623c) | SMALL | Done: `rounds_conservation_composition` conclusion with `h1` (`e₂ < 1`) dropped, `hr`/`h0` retained. |
| CollusionWithholding | 91 | 1054 | FIXED (4b1623c) | SMALL | Done: `withholds_pivotal_composition` conclusion with `h` dropped, `hg` retained. |
| DividendFloor | 239 | 792 | OPEN | PROOF | Restate against `primitive_floor` dropping the yield-positivity hypothesis, retaining its other 16 hypotheses on the `witness_792` model with yield set to 0. |
| DomainAtlas | 415 | 1027 | FIXED (4b1623c) | SMALL | Done: `¬ ∀ δ₁ δ₂, δ₁ < δ₂ → δ₁/(1-δ₁) < δ₂/(1-δ₂)`, dropping `h2` of `gamma_star_strictMono`, `h12` retained. |
| EndogenousEntryScale | 864 | 854 | OPEN | PROOF | Restate against `scaleTech_entry_exit_opt` dropping `hT`, retaining `hq ha hb hp hC` (compactness/convexity of the technology set must be discharged on a concrete model). |
| EnergyFundEquilibrium | 96 | 817 | FIXED (4b1623c) | SMALL | Done: fund-equilibrium conclusion `¬ ∀ Q M, 0 < M → …`, dropping the feasible-share hypothesis of `fund_equilibrium`. |
| EvidenceCost | 78 | 1051 | FIXED (4b1623c) | SMALL | Done: `least_audit_cost_composition` conclusion with `h` dropped, `hG hc hF hD` retained as numeric bounds. |
| EvidenceFinancing | 73 | 1059 | FIXED (4b1623c) | SMALL | Done: `financed_evidence_composition` conclusion with `h` dropped, `ha hB hk` retained. |
| IntervalParameters | 71 | 1092 | OPEN | SMALL | Restate `¬ ∀ I δ Il Ih δl δh, 0 ≤ Il → 0 < δl → I ∈ Icc Il Ih → I/δ ∈ Icc (Il/δh) (Ih/δl)`, dropping `hδ` of `steady_capacity_mem` (counterexample already in file: `4/8 ∉ Icc 1 6`). |
| OwnerSavingPath | 231 | 1117 | FIXED (4b1623c) | SMALL | Done: `rule_iff` conclusion with `hrK` dropped, `hY` retained. |
| RecurrentFloor | 289 | 796 | OPEN | PROOF | Restate against `recurrent_floor` dropping `hrec`, retaining its other 20 hypotheses on the `witness_796` model with recurrence broken at one date. |
| ReducedContinuity | 199 | 800 | FIXED (4b1623c) | SMALL | Done: `slack_iff` conclusion with `hu` dropped, `hr` retained. |
| RiskAdjustedComputeEquityValuation | 585 | 1210 | FIXED (4b1623c) | SMALL | Done: `issue_price_anchor` sign conclusion with `hn` dropped, `hN` retained. |
| RiskTransfer | 80 | 808 | OPEN | SMALL | Restate `¬ ∀ α D r, 0 < α → 0 ≤ r → r ≤ D/α → α * r ≤ min D r`, dropping `hα1` (`α ≤ 1`) of `low_states` (counterexample `α=2, D=4, r=4` already in file). |
| SavingRate | 56 | 938 | FIXED (4b1623c) | SMALL | Done: `saving_rate_below_alpha` conclusion with `hα1` dropped, `hα hβ hδ0` retained. |
| TruthfulReporting | 79 | 1052 | FIXED (8505856) | SMALL | Done: composition NEGATIVE `TruthfulReporting.lean:88-102` dropping `hk2` of `quadratic_truthful_composition`, `hRS hkn` retained; arithmetic `slash_truthful_NEGATIVE` superseded. |
| VerificationAtlas | 115 | 1099 | FIXED (4b1623c) | SMALL | Done: `¬ ∀ μ1 μ2 T N, 0 < T → 0 < N → μ1*T/N < μ2*T/N ∧ …`, dropping the `μ1 < μ2` ordering hypothesis. |

## 2. Concrete single-conclusion NEGATIVEs, no retained hypotheses, tactic-only (38)

All OPEN. Fix form unless stated: restate as `¬ ∀ params, retained headline
hypotheses → headline conclusion`, dropping the named hypothesis, at the
counterexample values already in the flagged statement.

| File (formal/) | Line | Stage | Tag | Honest fix (one line) |
|---|---|---|---|---|
| BeliefPrices | 111 | 1043 | SMALL | Drop `hθsum` of `pibar_clears_composition`, retain `hθ hπ hY` (weights summing to 2, not 1). |
| CapacityReplacement | 119 | 1073 | SMALL | Drop `hβ1` of `replacement_no_gap_composition`, retain `hV0 hδ`. |
| CaptureConcentration | 116 | 1083 | SMALL | Drop `hg` of `herfindahl_persists_composition`, retain `hs` (negative inheritance rate already in file). |
| ChosenContributions | 169 | 819 | SMALL | Drop `hw` (positive weights) of `chosen_equilibrium`/`S_pos`, retain `hδ hD hκ0 hκ1 hρ` at zero weights. |
| ComputeControllerPrivateBenefits | 726 | 1232 | SMALL | Drop `hs1` of `alignment_threshold`, retain `hs0 hb` on the record counterexample already in file. |
| ComputeEquityIssueClearing | 421 | 1208 | SMALL | Drop `hcash` of `issue_clears_at_pstar`, retain `hgi hlam hlam1`. |
| ConstitutionEquilibrium | 150 | 806 | PROOF | Drop `hE` of `constitution_exists`, retain `hS hD hT hEI` — retained hypotheses are structural and need a concrete constitution model. |
| ConstraintLowersShares | 91 | 918 | SMALL | Drop `hγ` (`0 < γ`) of `constraint_lowers_shares`, retain `hl0 hl1 hβ hs hfix hi` at `γ = -1`. |
| ContingentOwnership | 120 | 1045 | SMALL | Replace with the already-present `shares_contingent_composition_NEGATIVE_dropping_hyT` (line 131): drop `hyT`, retain `hL hπ0 hπ hx hq hT hy`; delete the arithmetic duplicate. |
| ControlRights | 91 | 1080 | SMALL | Drop `hs` of `aligned_no_stake_composition` (its only hypothesis), conclusion stated for all stake/gain values. |
| DisputedFund | 321 | 790 | SMALL | Drop `hp` (payment ≤ admitted) of `paid_due_process`, retain `hq`, on the claim record already in file. |
| DynamicOwnershipVoteCaps | 992 | 1231 | PROOF | Drop `hx` of `splitting_evades_cap`, retain `hκ hn` — `cappedWeights` on `Fin 3` must be computed/verified, not just `norm_num`. |
| EscPrimitives | 190 | 1060 | SMALL | Drop `hrep` of `triggered_reads_composition`, retain `h`. |
| EventHistory | 118 | 1061 | PROOF | `wf_stored_composition` carries no named hypothesis to drop: state the general form (distinct ids / time-monotonicity → `WF`) and drop the distinct-id hypothesis on the duplicate-id list already in file. |
| EvidenceAdmission | 153 | 1062 | SMALL | Drop `h` (quorum) of `admits_certified_composition`, conclusion for all authorised sets/reports. |
| FactorShares | 102 | 928 | SMALL | Drop `hb1` of `other_share`, retain `hα hA hb hn` at the values already in file. |
| FinancingClaims | 218 | 1067 | SMALL | Drop `hpool` of `claims_pool_composition` (its only hypothesis), conclusion for all pool values. |
| GovernanceComparison | 104 | 1088 | SMALL | Drop `hx` of `mix_pro_rata_composition` (its only hypothesis), conclusion for all mixes. |
| HolderFixedPoint | 108 | 965 | SMALL | Drop `hρ` of `interior_iff`, retain `hw hφ` at `ρ = -3`. |
| HolderHoursResponse | 76 | 974 | SMALL | Drop `h` (return rises) of `hours_fall`, retain `hw hρ hφ` at equal returns. |
| HolderLabour | 70 | 958 | SMALL | Drop `hφ` of `holder_works_less`, retain `hα hα1 hA hβ hβ1 hδ0 hw` at the values already in file. |
| HorizonGap | 131 | 889 | SMALL | Drop `hR1` of `holding_gap`, retain `hβ0 hβR` at the values already in file. |
| JointResources | 61 | 975 | SMALL | Drop `hh` (hours ≤ 1) of `holder_cons_pos`, retain `hα1 hA hk hL hρ` at hours `= 3`. |
| LabourIncomeEffect | 77 | 954 | SMALL | Drop `hm` (positive non-labour income) of `holder_works_less`, retain `hw hφ` at `m = 0`. |
| ManySaverExist | 136 | 968 | SMALL | Drop `hκ` of `den_mono`, retain `hγ hl0 hM hMM` at the values already in file. |
| ManySaverMap | 128 | 984 | SMALL | Drop `hκ` of `mat_pos`, retain `hγ hl0 hl1` at the share vector already in file. |
| MarkovShocks | 159 | 1041 | SMALL | Drop `h` (`0 < p + q`) of `stationary_mean_persistence_composition`, conclusion for all `p q` (counterexample `p = q = 0` already in file). |
| PatienceSpillover | 80 | 932 | SMALL | Drop `h12` (patience ordering) of `spillover`, retain `hα hα1 hA h1 h2 hn` at equal patience. |
| ProductiveConstitution | 280 | 823 | PROOF | Drop `hg` of `constitution_from_primitives`, retain its other 17 hypotheses — a full primitive model must be exhibited and checked. |
| SeededClaim | 145 | 797 | SMALL | Drop `hL` (loss bound) of `claim_nonneg`/`seeded_forward`, retain `hρ hτ` on `witnessPlan797`/`witnessEconomy797`. |
| ShockIncidence | 133 | 807 | SMALL | Drop `hr` of `own_shortfall_zero`, retain `hα1` at the values already in file. |
| StochasticExistence | 144 | 1046 | PROOF | Drop `hY` of `efficient_a3_composition`, retain its other 13 hypotheses — retained set includes optimality/clearing structure needing a concrete economy. |
| SystemicCrisisAndContagion | 992 | 1394 | SMALL | Drop `hb1` (non-negative buffer) of `systemic_crisis_and_contagion`, retain `hb2 hb3 he12 he23` on `witnessSystem` with `buffer1 = -10`. |
| TaxRedistribution | 103 | 1087 | SMALL | Drop `hT` (non-negative total) of `post_pro_rata_composition`, retain `h` at `T = -10`. |
| TrancheContract | 108 | 803 | SMALL | Drop `hP` of `reserve_safe`, retain `hκ0 hκ1 hρ0 hρ1 hF` at the values already in file. |
| TrancheFromProduction | 127 | 820 | SMALL | Drop `hcap` of `tranche_from_production`, retain `hg hAc hs0 hsf hf1` at the values already in file. |
| TwoSaverMonotone | 128 | 963 | SMALL | Drop `hl0` of `g_mono`, retain `h1 h2 hγ hx hy hxy` at `γ = -3` values already in file. |
| UnequalSaveClosed | 89 | 955 | SMALL | Drop `hs0` (non-negative shares) of `pos_mass`, retain `hκ hi0` at share `-1/2`. |

## 3. Numeric-retained NEGATIVEs (13)

All OPEN except 1050. Same fix form as class 2: the retained numeric facts are
already present; restate them as the retained headline hypotheses and drop the
named one.

| File (formal/) | Line | Stage | Status | Tag | Honest fix (one line) |
|---|---|---|---|---|---|
| AccessFinance | 78 | 1085 | OPEN | SMALL | Drop `h` (floor-rate ordering) of `fractional_floor_composition`, retain `hP hm hn hl h0` as the numeric facts already stated. |
| CRRAOverlapSaving | 315 | 1034 | OPEN | SMALL | Drop `hρ0` of `srate_strictMono`, retain `hρ1 hβ hm1 h12` at `ρ = 0` (equal saving rates already in file). |
| ComputeBudgetWalrasConsistency | 995 | 1243 | OPEN | SMALL | Drop `hsav` (non-negative saving) of `funding_walras_leg`, retain `hret` at saving `-1`. |
| EvidenceEconomy | 81 | 1050 | FIXED (8505856) | SMALL | Done: composition NEGATIVE `EvidenceEconomy.lean:86-96` dropping `hp` of `accuracy_equilibrium_composition`, `hα ha hB hk` retained; arithmetic `accuracy_mono_alpha_NEGATIVE` superseded. |
| ForeseenPool | 354 | 503 | OPEN | SMALL | Drop `hτ1` of `crowding_out`, retain `hγ hτ hN hY` at `τ = 1` values already in file. |
| HonestPool | 179 | 500 | OPEN | SMALL | Drop `hN` of `cap`, conclusion for all pool sizes (division-by-zero artefact at `N = 1` already in file). |
| Inheritance | 120 | 1086 | OPEN | SMALL | Drop `hN` of `levy_estate_composition`, retain `hx hw` at the share/estate values already in file. |
| IntermediateBottlenecks | 121 | 1072 | OPEN | SMALL | Drop `hslack` of `slack_bottleneck_composition`, retain `ha hv hb hH` at the `Q` values already in file. |
| OperatorCapacityInvestment | 569 | 1161 | OPEN | PROOF | Drop `hn` (`2 ≤ card`) of `nash_markup_and_underinvestment`, retain `hM hw` — refuting `InvestNash` on `Fin 1` needs the best-response argument, not arithmetic. |
| RecognitionTransitions | 133 | 1063 | OPEN | SMALL | Drop `hreach` of `admitted_gated_composition`, retain `hN` on the duplicate list `[0, 0]` already in file. |
| ReputationAttestation | 87 | 1058 | OPEN | SMALL | Drop `hk2` of `reputation_one_shot_composition`, retain `hb hRS hkn` as the numeric facts already stated. |
| ReserveExit | 226 | 1033 | OPEN | SMALL | Drop `hρ` of `guarantee`/`sharp`, retain `heb1 hℓb1` at the reserve values already in file. |
| SoftwareRefinement | 84 | 1097 | OPEN | SMALL | Drop `h` (seniority) of `wfImpl_senior`, conclusion for all senior tranches/lists. |

## 4. Component-target NEGATIVEs (4) — test a component, not the composition headline

| File (formal/) | Line | Stage | Status | Tag | Honest fix (one line) |
|---|---|---|---|---|---|
| EvidenceEconomy | 81 | 1050 | FIXED (8505856) | SMALL | Done: NEGATIVE now targets `accuracy_equilibrium_composition` dropping `hp`, not the `accuracy_mono_alpha` component. |
| TruthfulReporting | 79 | 1052 | FIXED (8505856) | SMALL | Done: NEGATIVE now targets `quadratic_truthful_composition` dropping `hk2`, not the `slash_truthful` component. |
| RiskWelfare | 101 | 1048 | OPEN | SMALL | Retarget from `pooling_gain` to `pooling_expected_composition`, dropping `hu` (concavity — counterexample utility `x^2` already in file), retain `hπ h1 hd`. |
| MarkovShocks | 175 | 1041 | OPEN | SMALL | Already theorem-shaped (`¬ ∃ L, Tendsto …` at `p = q = 1`): restate retaining `h0` of `converges` explicitly and dropping only `h2`, so the retained hypothesis is visible in the statement. |

## 5. Component-only witnesses (3)

All OPEN. Fix form: witness applies the stage headline by name at the concrete
model already in the file.

| File (formal/) | Line | Stage | Tag | Honest fix (one line) |
|---|---|---|---|---|
| AnticipatedCycle | 201 | 794 | PROOF | Apply `joint_exists` (or `joint_iff`) at `witnessPlan794`/`witnessEconomy794`, discharging `hAv hr hg hτ0 hX hm hc` on that model instead of proving `FOk`/`future` components directly. |
| ExpectedFloor | 148 | 798 | PROOF | Apply `expected_floor` at the Dirac/unit model, discharging its 21 hypotheses including `hint hG hp` (integrability), instead of the raw integral inequality. |
| LaterClaims | 210 | 799 | PROOF | Apply `later_forward` at the concrete gated path, discharging its 17 hypotheses including `hT hφ hφok hφB hA`, instead of `gpath_cont` continuity alone. |

## 6. Pure-arithmetic witness statements (17)

All OPEN (including stages whose NEGATIVE was fixed in `4b1623c`). Fix form:
restate the witness as the headline conclusion at concrete values and prove it
by applying the headline by name, discharging its hypotheses numerically.

| File (formal/) | Line | Stage | Tag | Honest fix (one line) |
|---|---|---|---|---|
| OnlyTopHolds | 80 | 924 | PROOF | Apply `holders_are_top` at a concrete saver population, discharging the ∀-hypotheses `hle hb hc hflat hslack hpos`. |
| LemonsLoop | 67 | 760 | PROOF | Apply `lemons_loop` (or `no_trade`) at a concrete market model, discharging `hd1 hinj hp0 hg0 hgf` instead of `∅ = ∅`. |
| RamseySufficient | 130 | 980 | PROOF | Apply `optimal` at concrete parameters, discharging its 13 hypotheses including `htvc hU` (transversality/utility structure). |
| CostFloor | 158 | 709 | SMALL | Apply `qX_le` at the values already in file, discharging `hθ hX hXK` by `norm_num`. |
| IncomeFloor | 307 | 688 | SMALL | Apply `grow_rec` at the values already in file, discharging `ha hμ hb hK0 hx0 hab hx` by `norm_num`. |
| SelfSustaining | 172 | 687 | SMALL | Apply `floor_rec` at the values already in file, discharging `hρ0 hρ1 hx` by `norm_num`. |
| DomainAtlas | 407 | 1027 | SMALL | Apply `gamma_star_strictMono` at `δ₁ = 1/4, δ₂ = 1/2`, discharging `h12 h2` by `norm_num`. |
| SavingRate | 46 | 938 | SMALL | Apply `saving_rate_below_alpha` at `α = β = δ = 1/2`-values already in file, discharging `hα hβ hβ1 hδ0` by `norm_num`. |
| PriceMonotone | 74 | 558 | SMALL | Apply `price_rises` at the sqrt values already in file, discharging `hW hX hππ hq hqπ h` with the existing `sqrt5_bounds`/`sqrt3_bounds`. |
| ManySaverOrder | 122 | 970 | SMALL | Apply `order` at the share vector already in file, discharging `hγ hl0 hl1 hκ hs hfix hij` by `norm_num`/`decide`. |
| AdversarialComputeEvidence | 114 | 1143 | SMALL | Apply `false_job_unprofitable` at `price = 6, a = 1/2, F = 20`, discharging `h` by `norm_num`. |
| IntervalParameters | 58 | 1092 | SMALL | Apply `steady_capacity_mem` at `I = 4 ∈ [2,6], δ = 2 ∈ [1,2]`, discharging `hIl hδl hI hδ` by `norm_num`. |
| RiskTransfer | 66 | 808 | SMALL | Apply `low_states`, `high_states` and `owner_floor` at `α = 1/2` values already in file, discharging their hypotheses by `norm_num`. |
| VerificationAtlas | 102 | 1099 | PROOF | No general headline theorem exists in the file: state the no-dominance headline (`μ1 < μ2 → 0 < T → 0 < N → μ1*T/N < μ2*T/N ∧ (1-μ2)*T < (1-μ1)*T`), prove it, then witness applies it at `μ1 = 1/4, μ2 = 1/2, T = 10, N = 2`. |
| OwnerSavingPath | 217 | 1117 | SMALL | Apply `rule_iff` at the values already in file, discharging `hY hrK` by `norm_num`. |
| RiskAdjustedComputeEquityValuation | 567 | 1210 | SMALL | Apply `issue_price_anchor` at `V = 10, N = 2, n = 2, π = 6`, discharging `hN hn` by `norm_num`. |
| LogCapFloor | 123 | 571 | PROOF | Apply `floor_log` at the vector values already in file, discharging `hpr hE hc hU` — `hc`/`hU` are function-level hypotheses needing verification on the concrete utility. |

## Totals

- Flagged entries: 93 (18 + 38 + 13 + 4 + 3 + 17); some stages appear in two classes
  (e.g. 1050, 1052, 1027, 938, 1117, 1143, 1092, 808, 1099, 1210), so unique stages < 93.
- FIXED since the scan: 16 entries — class 1 stages 800, 817, 938, 1027, 1051,
  1054, 1056, 1059, 1099, 1117, 1143, 1210 (`4b1623c`, CI `50753844923` SUCCESS)
  plus 1050 and 1052 in both class 3/4 and class 1/4 listings (`8505856`,
  CI `50746128612` SUCCESS). Counted per entry: 13 class-1 + 1 class-3 + 2 class-4.
- OPEN: 77 entries = 60 SMALL + 17 PROOF. Over all 93 entries: 76 SMALL
  (16 already fixed) + 17 PROOF. SMALL entries are the worker's first queue.
- Fix standard per stage: NEGATIVE retains every other headline hypothesis and drops
  exactly one named hypothesis; witness applies the stage's own headline by name.
  A rename or weaker lemma does not count as fixed.
