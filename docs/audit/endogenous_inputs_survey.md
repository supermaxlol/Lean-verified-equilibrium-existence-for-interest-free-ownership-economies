# Endogenous inputs survey

Base main is 8065d37. Read only survey. No Lean file was edited.
Exact statements are copied from Lean. Section variables are listed under hypotheses where used.
A flag means check before replacing a fixed core input.

## 1. Compute capacity chosen or funded by rent

### Stage 1161: symmetric_nash_exists
- File: formal/OperatorCapacityInvestment.lean:330
- Label: PARTIAL
- Hypotheses given: M c u; hM; hw; hn; section J Fintype
- Witness: witness1161_symmetric_nash applies it.
- NEGATIVE: negative1161_dropping_hn.
- Type or model: Finite operators choose real capacity. Rent pool M is fixed.
- Flag: Price is derived from M and total capacity. M itself is supplied.

```lean
theorem symmetric_nash_exists {M c u : ℝ} (hM : 0 < M) (hw : 0 < c + u)
    (hn : 2 ≤ Fintype.card J) :
    InvestNash M c u (fun _ : J => M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))) ∧
    ∑ _i : J, M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))
      = M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u)) ∧
    M / (M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u)))
      = (Fintype.card J : ℝ) * (c + u) / ((Fintype.card J : ℝ) - 1) ∧
    ∀ j : J, investPayoff M c u (fun _ : J => M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))) j
      = M / (Fintype.card J : ℝ) ^ 2
```

### Stage 1125: hardware_optimal
- File: formal/ComputeInvestment.lean:67
- Label: PARTIAL
- Hypotheses given: p u B; hu; hup; section value data
- Witness: hardware_optimal_witness applies it.
- NEGATIVE: no_investment is a boundary result, not a dropped hypothesis NEGATIVE.
- Type or model: One enterprise chooses hardware h. Price and demand cap B are given.
- Flag: FLAG supplied price and cap.

```lean
theorem hardware_optimal {p u B : ℝ} (hu : 0 ≤ u) (hup : u < p) :
    (∀ h, 0 ≤ h → value p u B h ≤ value p u B B) ∧
      (0 < u → ∀ h, 0 ≤ h → value p u B h = value p u B B → h = B)
```

### Stage 1209: funding_split_of_supplied_funds
- File: formal/ComputeInvestmentFundingClearing.lean:152
- Label: PARTIAL
- Hypotheses given: market m; hclear; issue e; hgi; hlam; savings retained g0 c0; bounds; total; return parameters; heq
- Witness: funding_split_of_supplied_funds_witness applies it.
- NEGATIVE: funding_split_of_supplied_funds_NEGATIVE present.
- Type or model: One date funding split over finite subscribers.
- Flag: FLAG supplied clearing, savings, retained cash and issue terms. Residual leg is defined.

```lean
theorem funding_split_of_supplied_funds {ι : Type*} [Fintype ι]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hclear : EndogenousComputeSubscriptions.Clears m)
    (e : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (savings retained g0 c0 : ℝ)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (_hg0 : 0 ≤ g0) (_hc0 : 0 ≤ c0)
    (hg0le : g0 ≤ savings + retained)
    (hc0le : c0 ≤ savings + retained)
    (htotal : 0 < savings + retained)
    (A α γ δ K L C δc p q : ℝ)
    (heq : PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) :
    ∃ f f' : FundingClearing,
      f.invGoods = g0 ∧ f.invComputeCash = savings + retained - g0 ∧
      f'.invComputeCash = c0 ∧ f'.invGoods = savings + retained - c0 ∧
      f.savings = savings ∧ f.retained = retained ∧
      f'.savings = savings ∧ f'.retained = retained ∧
      f.invGoods + f.invComputeCash = savings + retained ∧
      f'.invGoods + f'.invComputeCash = savings + retained ∧
      0 ≤ f.invComputeCash ∧ 0 ≤ f'.invGoods ∧
      EndogenousComputeSubscriptions.subscribed m = m.sought ∧
      ComputeEquityIssueClearing.proceeds e ≤ e.cash ∧
      ∃ x, 0 < x ∧ x < savings + retained ∧
        ∀ y, 0 ≤ y → y ≤ savings + retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn
                A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              (savings + retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn
                A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              (savings + retained) x
```

### Stage 1173: funding_identity
- File: formal/FirmComputeInvestmentFunding.lean:139
- Label: PARTIAL
- Hypotheses given: budgets b; t; savings invGoods invComputeCash; hfin; hcash; hcapex; hsav; hret
- Witness: funding_identity_witness applies it.
- NEGATIVE: funding_identity_NEGATIVE_dropping_hcash.
- Type or model: Finite firms with dated budget records.
- Flag: FLAG supplied allocation and reserve. Subscriptions are defined from them.

```lean
theorem funding_identity {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget) (t : ℕ)
    {savings invGoods invComputeCash : ℝ}
    (hfin : (∑ j, (b j).financeIn t) = savings - invGoods)
    (hcash : (∑ j, (b j).cash (t + 1)) = ∑ j, (b j).cash t)
    (hcapex : (∑ j, (b j).capex t) = invComputeCash)
    (hsav : 0 ≤ savings)
    (hret : 0 ≤ ∑ j, retainedOf (b j) t) :
    Funding savings (∑ j, retainedOf (b j) t) invGoods invComputeCash ∧
      invGoods + invComputeCash
        = savings + ∑ j, retainedOf (b j) t
```

### Stage 1135: exists_equilibrium
- File: formal/GridCapacityInvestment.lean:128
- Label: PARTIAL
- Hypotheses given: capacities X; spend M; hM; hX; unique minimum hk0; section index types
- Witness: unique_bottleneck_witness applies unique_bottleneck, not this theorem directly.
- NEGATIVE: unique_bottleneck_NEGATIVE_dropping_hk0.
- Type or model: Finite complementary inputs with fixed capacities and spend.
- Flag: FLAG capacities and spend supplied. It prices rent, not capacity choice.

```lean
theorem exists_equilibrium [DecidableEq ι] (hM : 0 < M) {k0 : ι} (hX : ∀ k, 0 < X k)
    (hk0 : ∀ j, j ≠ k0 → X k0 < X j) :
    ShortRun X M (M / X k0) (X k0) (fun k => if k = k0 then M / X k0 else 0)
```

## 2. Levy rate chosen by vote or upkeep cost

### Stage 1398: endogenous_rate_adjustment
- File: formal/EndogenousFiscalAndLevySystem.lean:387
- Label: PARTIAL
- Hypotheses given: FiscalSystem c; nonzero tax base inside conclusions
- Witness: headline_witness applies headline, not this lemma directly.
- NEGATIVE: zero_base_NEGATIVE and other boundary NEGATIVEs present.
- Type or model: One fiscal record with levy rate, base, spending and reserve fields.
- Flag: FLAG rate adjustment is arithmetic inside supplied FiscalSystem. Spending is supplied.

```lean
theorem endogenous_rate_adjustment (c : FiscalSystem) :
    (∀ deficit : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (c.levyRate + deficit / c.taxBase) c.taxBase =
        levyRevenue c + deficit) ∧
    (c.taxBase ≠ 0 →
      levyRevenueOf
          (c.levyRate +
            (totalSpending c - levyRevenue c) / c.taxBase) c.taxBase =
        totalSpending c) ∧
    (∀ surplus : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (c.levyRate - surplus / c.taxBase) c.taxBase =
        levyRevenue c - surplus) ∧
    (c.taxBase ≠ 0 →
      ((totalSpending c - levyRevenue c) / c.taxBase = 0 ↔
        levyRevenue c = totalSpending c))
```

### Stage 548: payout_vote
- File: formal/PayoutVote.lean:26
- Label: PROVED
- Hypotheses given: weights w; hw; payout and growth functions p g; concavity and continuity for each owner
- Witness: payout_vote_witness applies it.
- NEGATIVE: payout_vote_NEGATIVE present.
- Type or model: Finite owners vote over one rate in [0,1].
- Flag: Ideal functions and concavity are supplied.

```lean
theorem payout_vote (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) {p g : ι → ℝ → ℝ}
    (hp : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (p k)) (hg : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (g k))
    (hpc : ∀ k, ContinuousOn (p k) (Icc 0 1)) (hgc : ∀ k, ContinuousOn (g k) (Icc 0 1)) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => p k σ + g k σ ≤ p k m + g k m), w k
```

### Stage 494: pool_vote
- File: formal/PoolVote.lean:302
- Label: not stated in Lean header
- Hypotheses given: Nonempty households; probabilities p; hp; incomes y; hy; weights w; hw; section states
- Witness: pool_vote_witness applies it.
- NEGATIVE: pool_vote_NEGATIVE present.
- Type or model: Finite households and states. Pool rate in [0,1].
- Flag: Probabilities, incomes and weights supplied.

```lean
theorem pool_vote [Nonempty Hh] {p : Hh → Sx → ℝ} (hp : ∀ h s, 0 ≤ p h s) {y : Hh → Sx → ℝ}
    (hy : ∀ h s, 0 < y h s) {w : Hh → ℝ} (hw : ∀ h, 0 ≤ w h) :
    ∃ m ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => V (p k) (y k) (mean y) x ≤ V (p k) (y k) (mean y) m), w k) ∧
      ((∀ h, ∑ s, p h s = 1) → ∑ k, w k < 2 * ∑ k ∈ Finset.univ.filter
        (fun k => 1 < ∑ s, p k s * (mean y s / y k s)), w k → 0 < m)
```

### Stage 712: voted_path
- File: formal/RetentionVote.lean:92
- Label: PARTIAL
- Hypotheses given: setup maps Av P oc; omega F dS lr; hd1 hr0 hr1; weights and ideal rates; hw ht; initial state hp0; shock paths
- Witness: voted_path_witness applies it.
- NEGATIVE: voted_path_hd1_drop_NEGATIVE.
- Type or model: Dated state path with voted retention rate each date.
- Flag: FLAG ideal rates, weights and single peaked preferences supplied.

```lean
theorem voted_path {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty Hh]
    {Av : (J → ℝ) → Finset J} {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1)
    {wv tv : MSt Hh J → Ξ → Sx → ι → ℝ} (hw : ∀ p ξ s k, 0 ≤ wv p ξ s k)
    (ht : ∀ p ξ s k, tv p ξ s k ∈ Icc (0 : ℝ) 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J,
      (Pa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
        (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
          (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa :=
```

### Stage 1087: infrastructure_budget
- File: formal/TaxRedistribution.lean:55
- Label: not stated in Lean header
- Hypotheses given: sigma tau Y only
- Witness: witness_post_total does not apply this theorem.
- NEGATIVE: post_rank_NEGATIVE does not test this theorem.
- Type or model: Three real scalars.
- Flag: FLAG conclusion is an algebraic identity. Rate tau is supplied, not chosen.

```lean
theorem infrastructure_budget (σ τ Y : ℝ) : (1 - σ) * τ * Y + σ * τ * Y = τ * Y
```

## 3. Votes that change production or investment

### Stage 497: vpath_exists_unique
- File: formal/VotedCycle.lean:154
- Label: not stated in Lean header
- Hypotheses given: Economy E; incomes z; hz; patience gamma; hγ; initial S0; hS0; shock path omega
- Witness: vpath_exists_unique_witness applies it.
- NEGATIVE: vpath_exists_unique_NEGATIVE present.
- Type or model: Dated finite household economy with voted pool step.
- Flag: Economy record and shock path supplied.

```lean
theorem vpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, VStep E z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, VStep E z γ (T t) (ω t) (T (t + 1))) → T = S
```

### Stage 882: vote_constant_fixed_weights
- File: formal/VotedOwnership.lean:326
- Label: not stated in Lean header
- Hypotheses given: gamma lo; weights w; initial shares s0; hγ; hlo0; t
- Witness: witness_issue_simplex does not apply this theorem.
- NEGATIVE: issue_simplex_NEGATIVE does not test this theorem.
- Type or model: Finite households, fixed vote weights, dated share path.
- Flag: FLAG negative result. Vote does not change rule under fixed weights.

```lean
theorem vote_constant_fixed_weights [Nonempty I] (γ lo : ℝ) (w s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hlo0 : 0 ≤ lo) (t : ℕ) :
    votedRule lo w (votedPath γ lo (fun _ => w) s0 t) = votedRule lo w s0
```

### Stage 540: scale_vote
- File: formal/ScaleVote.lean:81
- Label: not stated in Lean header
- Hypotheses given: c dep kappa; hc hkappa; sigma cap; hσm bounds; preference maps h monotone; weights hw
- Witness: scale_vote_witness applies it.
- NEGATIVE: scale_vote_hσm0_drop_NEGATIVE.
- Type or model: Finite owners vote on scale share.
- Flag: Preference maps and weights supplied.

```lean
theorem scale_vote {c dep κ : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (hκ : ∀ k, 0 ≤ κ k) {σm : ℝ}
    (hσm0 : 0 ≤ σm) (hσm : σm < 1) {h : ι → ℝ → ℝ} (hh : ∀ k, Monotone (h k)) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) :
    ∃ m ∈ Icc 0 σm, ∀ σ ∈ Icc 0 σm, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
      (fun k => h k (min (A (c k) σ) (B (dep k) (κ k) σ))
        ≤ h k (min (A (c k) m) (B (dep k) (κ k) m))), w k
```

### Stage 816: unanimous_witness_composition
- File: formal/AllocationVote.lean:51
- Label: not stated in Lean header
- Hypotheses given: none
- Witness: It is itself a concrete composition.
- NEGATIVE: zero_weight_ranking_NEGATIVE present.
- Type or model: One unit household and fixed allocation values.
- Flag: FLAG witness only. No general voted allocation theorem in this entry.

```lean
theorem unanimous_witness_composition :
    (∀ y : Unit → ℝ, feasible (fun _ : Unit => 1) 1 y →
      (1 : ℝ) * (1 / 2) * value (fun _ : Unit => 2) y ≤
        1 * (1 / 2) * value (fun _ : Unit => 2) (fun _ : Unit => 1)) ∧
    ((1 : ℝ) * (1 / 2) * 3 ≤ 1 * (1 / 2) * 4 ↔ (3 : ℝ) ≤ 4)
```

### Stage 1721: governance_ballot_equilibrium_PARTIAL
- File: formal/GovernanceBallotEquilibrium.lean:67
- Label: PARTIAL
- Hypotheses given: parameters par; validity V; constitution con; bounds; gamma; shares x simplex; quotas proposal payoff; discount and bound hypotheses
- Witness: headline_witness applies it.
- NEGATIVE: ballot_equilibrium_not_unique_NEGATIVE and discount_drop_NEGATIVE present.
- Type or model: Finite governance states and households. Mixed stationary ballot equilibrium.
- Flag: FLAG proposal, quotas and payoff supplied. Not joined to production tuple.

```lean
theorem governance_ballot_equilibrium_PARTIAL
    {G I κ J : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ con.lo) (hlo1 : con.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (quotas : G → ℝ) (proposal : G → G) (payoff : G → I → ℝ)
    (discount payoffBound : ℝ)
    (hquotas : ∀ c, 1 / 2 ≤ quotas c)
    (hdisc0 : 0 ≤ discount) (hdisc1 : discount < 1)
    (hbound0 : 0 ≤ payoffBound)
    (hbound : ∀ c i, |payoff c i| ≤ payoffBound) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ : G =>
          OwnershipShareMap.shareSuccessor par con γi x)
        quotas proposal payoff discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf proposal eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤ payoffBound / (1 - discount)) ∧
        ∀ c, (MarkovGovernance.BeatsG
            (fun _ : G =>
              OwnershipShareMap.shareSuccessor par con γi x)
            quotas eq.V (proposal c) c → eq.p c = 1) ∧
          (MarkovGovernance.StatusQuoBeats
            (fun _ : G =>
              OwnershipShareMap.shareSuccessor par con γi x)
            quotas proposal eq.V c → eq.p c = 0) ∧
          (0 < eq.p c → eq.p c < 1 →
            ¬ MarkovGovernance.BeatsG
                (fun _ : G =>
                  OwnershipShareMap.shareSuccessor par con γi x)
                quotas eq.V (proposal c) c ∧
            ¬ MarkovGovernance.StatusQuoBeats
                (fun _ : G =>
                  OwnershipShareMap.shareSuccessor par con γi x)
                quotas proposal eq.V c)
```

### Stage 891: share_rule_frozen
- File: formal/ShareWeightedVoting.lean:83
- Label: not stated in Lean header
- Hypotheses given: gamma lo; initial shares s0; bounds; t; Nonempty households
- Witness: share_rule_frozen_witness applies it.
- NEGATIVE: share_rule_frozen_NEGATIVE present.
- Type or model: Finite households with share weights moving over time.
- Flag: FLAG negative result. Share weighted vote still freezes rule.

```lean
theorem share_rule_frozen [Nonempty I] (γ lo : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) (t : ℕ) :
    votedRule lo (votedPath γ lo (fun s => s) s0 t) (votedPath γ lo (fun s => s) s0 t)
      = votedRule lo s0 s0
```

## 4. Hours worked chosen by households

### Stage 953: optimal
- File: formal/LabourChoice.lean:68
- Label: not stated in Lean header
- Hypotheses given: wage w; income m; leisure weight phi; hw hm hphi hint; labour ell bounds and consumption positivity; section variables
- Witness: labour_choice_witness applies it.
- NEGATIVE: lstar_mem_NEGATIVE tests membership, not optimality directly.
- Type or model: One household chooses labour share with log utility.
- Flag: Wage and income supplied.

```lean
theorem optimal (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (hint : φ * m ≤ w) (ℓ : ℝ)
    (hℓ1 : ℓ < 1) (hpos : 0 < m + w * ℓ) : util w m φ ℓ ≤ util w m φ (lstar w m φ)
```

### Stage 1006: exists_unique_equilibrium
- File: formal/LabourEquilibrium.lean:112
- Label: not stated in Lean header
- Hypotheses given: population mu; income m; leisure phi; A alpha K; sign bounds; one zero income positive mass household
- Witness: exists_unique_equilibrium_witness applies it.
- NEGATIVE: exists_unique_equilibrium_NEGATIVE present.
- Type or model: Finite households, Cobb Douglas wage, one period labour clearing.
- Flag: Capital, technology and incomes supplied.

```lean
theorem exists_unique_equilibrium (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (i0 : I) (hm0 : m i0 = 0) (hμ0 : 0 < μ i0) :
    ∃! L, 0 < L ∧ L = Lsup μ m φ (wage A α K L)
```

### Stage 1248: labour_fixed_point_exists_unique
- File: formal/EndogenousLabourAndHours.lean:313
- Label: PARTIAL
- Hypotheses given: parameters par; state s; compute C; validity V; population positive and sums one; shares simplex; hK; hC
- Witness: labour_fixed_point_exists_unique_witness applies it.
- NEGATIVE: mass_sum_necessary_NEGATIVE present.
- Type or model: Dated compute economy state with aggregate labour fixed point.
- Flag: Compute stock C and state supplied.

```lean
theorem labour_fixed_point_exists_unique
    (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
    (C : ℝ) (V : ParamsValid par) (hμ : ∀ i, 0 < par.μ i)
    (hμsum : ∑ i, par.μ i = 1) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) :
    ∃! L : ℝ, 0 < L ∧ L < 1 ∧ L = labourMap par s C L ∧
      ∃ i, 0 < hoursOf par s L C i
```

### Stage 1632: joint_argmax_of_compatibility
- File: formal/JointConsumptionLabourPortfolio.lean:164
- Label: PARTIAL
- Hypotheses given: prices and returns; sign bounds; choice x; expenditure e definition; feasibility; bundle best response; hours intra; portfolio best response; Euler case
- Witness: witness_concrete applies the joint result at concrete values.
- NEGATIVE: supplied_split_not_joint_argmax_NEGATIVE present.
- Type or model: One household joint goods, compute, hours, saving and portfolio choice.
- Flag: FLAG compatibility and best response legs supplied. Prices and returns supplied.

```lean
theorem joint_argmax_of_compatibility {θ p w m φ β Rg Rc retained
    mNext : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hφ : 0 < φ) (hβ : 0 < β) (hRg : 0 ≤ Rg) (hRc : 0 ≤ Rc)
    (hretained : 0 ≤ retained) (hmNext : 0 < mNext)
    (x : JointChoice) (e : ℝ) (he_def : e = x.goods + p * x.compute)
    (hx : Feasible p w m retained x)
    (hbundle : (x.goods, x.compute) ∈
      HouseholdBestResponseCorrespondence.householdDemandBR θ p e)
    (hhours : HouseholdPlan.Intra w φ e x.hours)
    (halloc : x.alloc ∈
      HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
        (x.saving + retained))
    (heuler : (x.saving = 0 ∧ β * max Rg Rc * e
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              Rg Rc (x.saving + retained) x.alloc + mNext) ∨
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc + mNext
          = β * max Rg Rc * e) :
    x.goods = (1 - θ) * e ∧ p * x.compute = θ * e ∧
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc
        = max Rg Rc * (x.saving + retained) ∧
      ∀ y : JointChoice, Feasible p w m retained y →
        payoff θ φ β Rg Rc retained mNext y
          ≤ payoff θ φ β Rg Rc retained mNext x
```

## 5. Production or saving under real uncertainty

### Stage 443: stoch_equilibrium
- File: formal/StochasticGrowth.lean:57
- Label: not stated in Lean header
- Hypotheses given: rate; hg0; hr; shock inputs X; initial state; lam bounds; shock path omega; t; section finite types
- Witness: stage443_witness_stoch_invariants_units does not apply this theorem directly.
- NEGATIVE: stage443_negative_drop_rate_bound present.
- Type or model: Pathwise finite household enterprise run under any shock path.
- Flag: FLAG no probability law. Shock inputs and rate supplied pathwise.

```lean
theorem stoch_equilibrium (t : ℕ) :
    let g := run rate hg0 hr X init lam hl0 hl1 ω t
    OwnershipPositive.IsEquilibrium (X (ω t)).data g.s.resources g.s.ownership g.N
      (market g.hN (X (ω t)) g.s).1 (market g.hN (X (ω t)) g.s).2.1
      (market g.hN (X (ω t)) g.s).2.2 :=
```

### Stage 449: markov_expected_units
- File: formal/MarkovGrowth.lean:74
- Label: not stated in Lean header
- Hypotheses given: rate; hg0; hr; inputs X; initial; lam bounds; kernel P; horizon T; state s; enterprise j
- Witness: stage449_witness_markov_expected_units applies it.
- NEGATIVE: stage449_negative_drop_row_sum present.
- Type or model: Finite Markov shock states and finite path expectation.
- Flag: Kernel row sums are used through mprob. Inputs supplied.

```lean
theorem markov_expected_units {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
    [Inhabited Sh] (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
    (X : Sh → Inputs H J S) (init : GState H J) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (P : Sh → Sh → ℝ) (T : ℕ) (s : Sh) (j : J) :
    ∑ p : Fin T → Sh, mprob P T s p *
        (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T).N j
      = V P (fun s => 1 + rate s) T s * init.N j
```

### Stage 1108: euler_iff
- File: formal/StochasticProduction.lean:88
- Label: PARTIAL
- Hypotheses given: kernel P stochastic; productivity Z positive; alpha beta k s bounds; state st
- Witness: witness_euler_iff applies it.
- NEGATIVE: euler_without_kernel_NEGATIVE present.
- Type or model: Finite shock states, log utility, full depreciation, Cobb Douglas production.
- Flag: Saving share is pinned only in log full depreciation case.

```lean
theorem euler_iff [Fintype S] {P : S → S → ℝ} (hP : StochasticEconomy.Stochastic P) {Z : S → ℝ}
    (hZ : ∀ s, 0 < Z s) {α β s k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs0 : 0 < s)
    (hs1 : s < 1) (st : S) :
    1 / ((1 - s) * output (Z st) α k 1) =
        β * StochasticEconomy.expect P (fun s' => rent (Z s') α (next (Z st) α s k) 1 /
          ((1 - s) * output (Z s') α (next (Z st) α s k) 1)) st ↔ s = α * β
```

### Stage 1336: stochastic_endogenous_equilibrium
- File: formal/StochasticEndogenousEquilibrium.lean:445
- Label: PARTIAL
- Hypotheses given: JoinedEconomy E only
- Witness: joined_witness gives nonvacuity for the package.
- NEGATIVE: negative_zeros_not_equilibria and other NEGATIVEs present.
- Type or model: Joined stochastic package over households, compute and governance types.
- Flag: FLAG conclusion JoinedConclusion E is a package predicate. E is supplied. Check its fields before use.

```lean
theorem stochastic_endogenous_equilibrium
    (E : JoinedEconomy S I κ J P SG G) : JoinedConclusion E
```

### Stage 1335: joint_stochastic_optimality
- File: formal/StochasticHouseholdFirmOptimality.lean:606
- Label: PARTIAL
- Hypotheses given: JointPackage G only
- Witness: joint_witness gives nonvacuity for the package.
- NEGATIVE: negative_no_literal_unit_cost_identification and other NEGATIVEs present.
- Type or model: Supplied joint stochastic package with state prices and firm policy.
- Flag: FLAG package G supplied. Price identification limits remain.

```lean
theorem joint_stochastic_optimality (G : JointPackage S I κ J P) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ c : I → S → ℝ,
      JointHouseholdClearing G.E q c
      ∧ ((∀ s : S, G.E.qmin < q.1 s)
        ∨ (∃ s : S, q.1 s ≤ G.E.qmin))
      ∧ StochasticContextFromChoices.PathwiseConsistent
          G.par G.b G.sd
      ∧ (∀ s : S,
          ComputeMarketClearingMap.ClearingSelection G.par
            (InvariantDomainAndTruncation.truncationOf G.par G.b)
            (StochasticContextFromChoices.ctxOfStochastic
              G.par G.sd s)
            (G.sd.state s).toDynamicState
            (JointComputeFactorChoice.unitCost G.par.q G.par.a))
      ∧ (∀ (h : ℕ → S) (Kc0 : ℝ),
          G.bounds.Ilo / G.bounds.δhi ≤ Kc0
            ∧ Kc0 ≤ G.bounds.Ihi / G.bounds.δlo →
          ∀ t : ℕ, G.bounds.Ilo / G.bounds.δhi
              ≤ StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 t
            ∧ StochasticComputeCapitalPolicy.pathKc
                G.tech G.π h Kc0 t
              ≤ G.bounds.Ihi / G.bounds.δlo
            ∧ (0 < G.bounds.Ilo
              → 0 < StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 t))
      ∧ (∀ (h : ℕ → S) (Kc0 : ℝ) (n : ℕ),
          (StochasticComputeCapitalPolicy.pathKc G.tech G.π h Kc0
              (n + 1)
            = StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                Kc0 n ↔
            G.π (h n)
                (StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 n)
              = ComputeTechnologyMarkovShocks.requiredS G.tech
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n) (h n))
          ∧ (StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                Kc0 (n + 1)
              < StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                  Kc0 n ↔
            0 < ComputeTechnologyMarkovShocks.requiredS G.tech
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n) (h n)
              - G.π (h n)
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n)))
      ∧ (∑ s, q.1 s * excessOf G.E c s) ≤ 0
      ∧ (IdentifiedUpToScale q.1
            (JointComputeFactorChoice.unitCost G.par.q G.par.a) →
          ∀ s : S, q.1 s = 1 / (Fintype.card S : ℝ))
```

## CI watch
- 299555c: run 51034552669, success.
- 1b72424: run 51034792808, in progress at survey time.
- closure-complete-loop-core df57e87: run 51028202052, cancelled.
- Newer loop head c71b13b: run 51036447828, in progress at survey time.
- Recheck every half hour and report each change.
