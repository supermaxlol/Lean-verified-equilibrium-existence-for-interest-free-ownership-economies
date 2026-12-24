# Uniqueness and ownership-share census

Base: `95a7015e5bab70e333b8fca0c70597f0ecf6e36d` (`closure-complete-loop-core`).
Scope: every declaration in `formal/` (1,983 Lean files; 24,186 theorem, lemma
and alias declarations parsed) whose name or quoted statement is about an
equilibrium, equilibrium price, equilibrium path or stationary equilibrium
being unique or several (Table A), and every declaration whose name or quoted
statement is about ownership shares, holdings or concentration in the long
run, at a limit, stationarily, ergodically, frozen, persisting or vanishing
(Table B). Statements are quoted from the Lean, not summarised from headers.
Witnesses, NEGATIVEs, aliases and bundle theorems are listed and marked;
they are not counted as direct headline results. Rows marked unsure need a
human read of the quoted statement before they are used.

Counts: Table A 405 rows (several / not unique 35; several or mixed 26; unique 344).
Table B 310 rows (concentration / vanishing share 45; ergodic / almost-sure share 10; long-run share (unsure) 61; secondary / bundle (unsure direct) 112; share limit / convergence 68; shares frozen / persist 8; stationary shares 6).

## What this means for the complete core

- No theorem in Table A states that the complete vote-tree economy
  (`Complete`, `complete_no_last_date`) has a unique equilibrium, and none
  states that it has several. Uniqueness in the CompleteLoop files is only
  for the joint-map fixed point: `CompleteLoopCore.joint_fixed_point`
  (`formal/CompleteLoopCore.lean:495`), `CompleteLoopProduction.prod_joint_fixed_point`
  (`formal/CompleteLoopProduction.lean:609`) and
  `CompleteLoopCRRA.crra_loop_closes` (`formal/CompleteLoopCRRA.lean:225`)
  each contain an `∃! path` clause for their map, and
  `CompleteLoopCore.free_map_not_unique_NEGATIVE`
  (`formal/CompleteLoopCore.lean:537`) shows the unanchored map is not unique.
- No theorem in Table B states how ownership shares move in the long run in
  the complete vote-tree economy. The only CompleteLoop row is
  `CompleteLoopRepairInfinite.infinite_of`
  (`formal/CompleteLoopRepairInfinite.lean:292`), marked unsure; it is not a
  share-limit theorem. Long-run share results in the programme are in the
  saver, issuance, grant and concentration economies listed in Table B:
  unequal patience concentrates shares, equal patience freezes them, grants
  and equal issuance keep a floor or equalise, and several of those results
  are almost-sure or stationary rather than pathwise.
- So both questions are open for the core economy itself: uniqueness or
  multiplicity of its equilibrium, and the long-run movement of its
  ownership shares. The tables below are the evidence base for those gaps.

## Table A. Equilibrium unique, or several


### 1. `formal/AlphaFairOwnershipDistribution.lean:2371` — `equal_ownership_unique_alpha_fair_opt`

- Verdict: unique
- Economy: AlphaFairOwnershipDistribution [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_ownership_unique_alpha_fair_opt :
    (∀ α : ℝ, 0 < α →
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj α z ≤
          AlphaFairCore.alphaFairnessObj α ![(1 : ℝ), 1]) ∧
      ∀ x ∈ AlphaFairCore.budgetSimplexTwo,
        (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
          AlphaFairCore.alphaFairnessObj α z ≤ AlphaFairCore.alphaFairnessObj α x) →
        x = ![(1 : ℝ), 1]) ∧
    (∃ x y : Fin 2 → ℝ,
      x ∈ AlphaFairCore.budgetSimplexTwo ∧ y ∈ AlphaFairCore.budgetSimplexTwo ∧ x ≠ y ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 x) ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 y))
```

### 2. `formal/AlphaFairOwnershipDistribution.lean:2417` — `equal_ownership_unique_alpha_fair_opt_witness`

- Verdict: unique (witness)
- Economy: AlphaFairOwnershipDistribution [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_ownership_unique_alpha_fair_opt_witness :
    (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 1 z ≤
          AlphaFairCore.alphaFairnessObj 1 ![(1 : ℝ), 1]) ∧
      ∀ x ∈ AlphaFairCore.budgetSimplexTwo,
        (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
          AlphaFairCore.alphaFairnessObj 1 z ≤ AlphaFairCore.alphaFairnessObj 1 x) →
        x = ![(1 : ℝ), 1]
```

### 3. `formal/AlphaFairOwnershipDistribution.lean:2431` — `equal_ownership_unique_alpha_fair_opt_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: AlphaFairOwnershipDistribution [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_ownership_unique_alpha_fair_opt_NEGATIVE :
    ∃ x y : Fin 2 → ℝ,
      x ∈ AlphaFairCore.budgetSimplexTwo ∧ y ∈ AlphaFairCore.budgetSimplexTwo ∧ x ≠ y ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 x) ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 y)
```

### 4. `formal/AmendmentBackwardInduction.lean:1398` — `spe_not_unique_off_path`

- Verdict: several / not unique
- Economy: AmendmentBackwardInduction
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem spe_not_unique_off_path :
    (govPath witnessGameAId witnessC0 witnessR 1).1 =
      witnessC0 ∧
    (govPath witnessGameAId' witnessC0 witnessR 1).1 =
      witnessC0 ∧
    (∀ i, govValue witnessGameAId 2 0 witnessC0 witnessR i =
      0) ∧
    (∀ i, govValue witnessGameAId' 2 0 witnessC0 witnessR i =
      0) ∧
    (∀ i, govValue witnessGameAId 2 0 witnessC1 witnessR i =
      2) ∧
    (∀ i, govValue witnessGameAId' 2 0 witnessC1 witnessR i =
      4) ∧
    SubgamePerfect witnessGameAId
      (govPath witnessGameAId witnessC0 witnessR) ∧
    SubgamePerfect witnessGameAId'
      (govPath witnessGameAId' witnessC0 witnessR) ∧
    SubgamePerfect witnessGameAId
      (govPath witnessGameAId witnessC1 witnessR) ∧
    SubgamePerfect witnessGameAId'
      (govPath witnessGameAId' witnessC1 witnessR)
```

### 5. `formal/AnticipatedCycle.lean:145` — `joint_unique`

- Verdict: unique
- Economy: AnticipatedCycle
- Assumptions: named hypotheses: hAv, hr, hg, hX, hm, hj, hj'

```lean
theorem joint_unique [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) {q q' : ℝ} {a a' : I → ℝ}
    {path path' : S → ℕ → FSt I J} (hj : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path)
    (hj' : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q' a' path') :
    q = q' ∧ a = a' ∧ path = path'
```

### 6. `formal/AutomationTransitionPath.lean:45` — `headline_bridge`

- Verdict: unique (bundle/unsure)
- Economy: AutomationTransitionPath
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge :
    ∀ {I : Type*} [Fintype I] [Nonempty I] {μ φ : I → ℝ}
  {w : ℕ → ℝ} {θ : ℕ → I → ℝ},
  (∀ (t : ℕ), 0 < w t) →
    (∀ (i : I), 0 < μ i) →
      (∀ (i : I), 0 < φ i) →
        (∀ (t : ℕ) (i : I), 0 ≤ θ t i) → ∀ (t : ℕ), ∃! L, 0 < L ∧ DividendHours.supply (w t) μ φ (θ t) L = L
```

### 7. `formal/AutomationTransitionPath.lean:61` — `zero_wage_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: AutomationTransitionPath
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem zero_wage_NEGATIVE :
    (¬ ∀ t : ℕ, (0 : ℝ) < (fun _ : ℕ => (0 : ℝ)) t) ∧
      (∀ _i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) _i) ∧
      (∀ _i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) _i) ∧
      (∀ (t : ℕ) (_i : Fin 1),
        (0 : ℝ) ≤ (fun _ : ℕ => fun _ : Fin 1 => (0 : ℝ)) t _i) ∧
      ¬ ∃! L : ℝ, 0 < L ∧ DividendHours.supply 0
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) L = L
```

### 8. `formal/AutomationTransitionPath.lean:84` — `headline_bridge_witness`

- Verdict: unique (witness, bundle/unsure)
- Economy: AutomationTransitionPath
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge_witness :
    (∀ t : ℕ, (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) t) ∧
      (∀ _i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) _i) ∧
      (∀ _i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) _i) ∧
      (∀ (t : ℕ) (_i : Fin 1),
        (0 : ℝ) ≤ (fun _ : ℕ => fun _ : Fin 1 => (0 : ℝ)) t _i) ∧
      (∀ t : ℕ, ∃! L : ℝ, 0 < L ∧ DividendHours.supply
          ((fun _ : ℕ => (1 : ℝ)) t) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))
          ((fun _ : ℕ => fun _ : Fin 1 => (0 : ℝ)) t) L = L)
```

### 9. `formal/BeyondLogUniqueness.lean:46` — `separable_unique_strict`

- Verdict: unique
- Economy: BeyondLogUniqueness [MultiJoint]
- Assumptions: named hypotheses: hf, h, h'

```lean
theorem separable_unique_strict {J : Type*} [Fintype J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (f : J → ℝ → ℝ) (hf : ∀ j, StrictAntiOn (f j) (Ioi 0)) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand f) q) (h' : MultiJoint θ K (sepDemand f) q') : q = q'
```

### 10. `formal/BeyondLogUniqueness.lean:64` — `separable_unique_spending`

- Verdict: unique
- Economy: BeyondLogUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hf, h, h'

```lean
theorem separable_unique_spending {J : Type*} [Fintype J] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (f : J → ℝ → ℝ)
    (hf : ∀ j, AntitoneOn (fun x => x * f j x) (Ioi 0)) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand f) q) (h' : MultiJoint θ K (sepDemand f) q') : q = q'
```

### 11. `formal/BeyondLogUniqueness.lean:136` — `crra_unique`

- Verdict: unique
- Economy: BeyondLogUniqueness [MultiJoint]
- Assumptions: named hypotheses: hw, h, h'

```lean
theorem crra_unique {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (w β γ : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (hβ : ∀ i j, 0 < β i j)
    (hγ : ∀ i j, 0 < γ i j) {q q' : J → ℝ}
    (h : MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q)
    (h' : MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q') :
    q = q'
```

### 12. `formal/BeyondLogUniqueness.lean:148` — `flat_demand_two_equilibria`

- Verdict: several / not unique
- Economy: BeyondLogUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem flat_demand_two_equilibria :
    MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ _ => 1) (fun _ => 1) ∧
      MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
```

### 13. `formal/BeyondLogUniqueness.lean:160` — `stage425_witness_separable_unique`

- Verdict: unique (witness)
- Economy: BeyondLogUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage425_witness_separable_unique :
    ∀ q' : Unit → ℝ,
      MultiJoint (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (sepDemand (fun (_ : Unit) (x : ℝ) => (1 : ℝ) / x)) q' →
      q' = fun _ : Unit => (1 : ℝ)
```

### 14. `formal/BindingPriceOwnershipPrice.lean:598` — `price_unique_in_tuple`

- Verdict: unique
- Economy: BindingPriceOwnershipPrice
- Assumptions: named hypotheses: hA, hLbar, huc, hK, hKeq, hz, hz'

```lean
theorem price_unique_in_tuple (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hLbar : 0 < par.Lbar)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    {z z' : JointState I κ J} (hK : 0 < z.K) (hKeq : z'.K = z.K)
    (hz : PriceLeg par z) (hz' : PriceLeg par z') :
    z.p = z'.p ∧ z.Kc = z'.Kc
```

### 15. `formal/BoundaryAtlas.lean:212` — `b44_beta_ge_one_not_unique`

- Verdict: several / not unique (alias)
- Economy: BoundaryAtlas
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
alias b44_beta_ge_one_not_unique := ForwardValuation.beta_ge_one_not_unique

/-- B45 (1036). Dividends `(1/β)^t`: no bounded forward value. -/
alias b45_unbounded_no_bounded := ForwardValuation.unbounded_no_bounded

/-- B46 (1036). Dividends `(1/β)^t`: the discounted sum diverges. -/
alias b46_unbounded_not_summable := ForwardValuation.unbounded_not_summable

/-- B47 (1036). A bubble term `c (1/β)^t`, `c ≠ 0`, is unbounded. -/
alias b47_bubble_unbounded := ForwardValuation.bubble_unbounded

/-- B48 (1037). Fiat money priced with transversality is worth nothing. -/
alias b48_no_bubble := FiatNoBubble.no_bubble

/-- B49 (1037). A positive constant price of fiat money violates the Euler equation. -/
alias b49_constant_not_priced := FiatNoBubble.constant_not_priced

/-- B50 (1037). Every positive Euler path of fiat money violates transversality. -/
alias b50_euler_path_not_tvc := FiatNoBubble.euler_path_not_tvc

/-- B51 (1037). Finitely many households with individual transversality: fiat money has zero
value. -/
alias b51_fiat_zero := FiatNoBubble.fiat_zero

/-- B52 (1035). Stone-Geary demand with subsistence equal to capacity: two equilibria, so
uniqueness fails at the boundary `γ = K`. -/
alias b52_les_two_equilibria := StoneGearyComplements.les_two_equilibria

/-- Concrete witness applying atlas entry `b49_constant_not_priced` by
name: at `β = 1 / 2`, a constant fiat price `c = 1` is not priced. -/
theorem witness_b49_constant_not_priced :
    ¬ FiatNoBubble.Prices (fun t : ℕ => (1 / 2 : ℝ) ^ t) (fun _ : ℕ => (1 : ℝ))
      (fun _ : ℕ => (0 : ℝ))
```

### 16. `formal/BoundaryAtlas.lean:238` — `b52_les_two_equilibria`

- Verdict: several / not unique (alias)
- Economy: BoundaryAtlas
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
alias b52_les_two_equilibria := StoneGearyComplements.les_two_equilibria

/-- Concrete witness applying atlas entry `b49_constant_not_priced` by
name: at `β = 1 / 2`, a constant fiat price `c = 1` is not priced. -/
theorem witness_b49_constant_not_priced :
    ¬ FiatNoBubble.Prices (fun t : ℕ => (1 / 2 : ℝ) ^ t) (fun _ : ℕ => (1 : ℝ))
      (fun _ : ℕ => (0 : ℝ))
```

### 17. `formal/CESComplementsUnique.lean:86` — `ces_unique_complements`

- Verdict: unique
- Economy: CESComplementsUnique [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha, h, h'

```lean
theorem ces_unique_complements [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ha : ∀ k, 0 < a k) {q q' : J → ℝ} (h : MultiJoint θ K (cesDemand W σ a) q)
    (h' : MultiJoint θ K (cesDemand W σ a) q') : q = q'
```

### 18. `formal/CESComplementsUnique.lean:101` — `ces_unique_pos`

- Verdict: unique
- Economy: CESComplementsUnique [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha, h, h'

```lean
theorem ces_unique_pos [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ0 : 0 < σ) (ha : ∀ k, 0 < a k) {q q' : J → ℝ}
    (h : MultiJoint θ K (cesDemand W σ a) q) (h' : MultiJoint θ K (cesDemand W σ a) q') :
    q = q'
```

### 19. `formal/CESComplementsUnique.lean:110` — `leontief_two_equilibria`

- Verdict: several / not unique
- Economy: CESComplementsUnique [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem leontief_two_equilibria :
    MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![1, 2] ∧
      MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![2, 1] ∧
      (![1, 2] : Fin 2 → ℝ) ≠ ![2, 1]
```

### 20. `formal/CESComplementsUnique.lean:123` — `ces_unique_pos_witness`

- Verdict: unique (witness)
- Economy: CESComplementsUnique [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ces_unique_pos_witness :
    MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 1 (fun _ => 1))
        ![3 / 2, 3 / 2] ∧
      ∀ q', MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1)
          (cesDemand 3 1 (fun _ => 1)) q' → q' = ![3 / 2, 3 / 2]
```

### 21. `formal/CESComplementsUnique.lean:140` — `ces_unique_pos_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: CESComplementsUnique [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ces_unique_pos_NEGATIVE :
    ¬ (0 : ℝ) < 0 ∧
    ¬ ∀ q q', MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1)
        (cesDemand 3 0 (fun _ => 1)) q →
        MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1)
          (cesDemand 3 0 (fun _ => 1)) q' → q = q'
```

### 22. `formal/CESExistence.lean:120` — `ces_exists_unique`

- Verdict: unique
- Economy: CESExistence [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha

```lean
theorem ces_exists_unique (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W σ : ℝ}
    {a : J → ℝ} (hW : 0 < W) (hσ : 1 ≤ σ) (ha : ∀ k, 0 < a k) :
    ∃! q, MultiJoint θ K (cesDemand W σ a) q
```

### 23. `formal/CESExistence.lean:130` — `stage431_witness_ces_exists_unique`

- Verdict: unique (witness)
- Economy: CESExistence [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage431_witness_ces_exists_unique :
    ∃! q : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q
```

### 24. `formal/CESGrossSubstitutesBoundary.lean:351` — `ces_unique_equilibrium_on_PFin`

- Verdict: unique
- Economy: CESGrossSubstitutesBoundary [equilibrium]
- Assumptions: named hypotheses: h1, h2, hp1, hp2, hz1, hz2

```lean
theorem ces_unique_equilibrium_on_PFin {D G J : Type*} [Fintype D] [Fintype G] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq D] (d₀ : D)
    {ω α : I → ((D × G) ⊕ J) → ℝ} {σ : I → ℝ}
    (hω : ∀ i s, 0 < ω i s) (hα : ∀ i s, 0 < α i s) (hσ : ∀ i, 1 ≤ σ i)
    {pv₁ pv₂ : ((D × G) ⊕ J) → ℝ}
    (h1 : pv₁ ∈ PFin D G J d₀) (h2 : pv₂ ∈ PFin D G J d₀)
    (hp1 : ∀ s, 0 < pv₁ s) (hp2 : ∀ s, 0 < pv₂ s)
    (hz1 : cesExcess ω α σ pv₁ = 0) (hz2 : cesExcess ω α σ pv₂ = 0) :
    pv₁ = pv₂
```

### 25. `formal/CRRAMultiIssue.lean:155` — `crra_exists_unique`

- Verdict: unique
- Economy: CRRAMultiIssue [MultiJoint]
- Assumptions: named hypotheses: hK, hw

```lean
theorem crra_exists_unique {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (w β γ : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hγ : ∀ i j, 0 < γ i j) :
    ∃! q, MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q
```

### 26. `formal/CRRAMultiIssue.lean:166` — `stage426_witness_crra_exists_unique`

- Verdict: unique (witness)
- Economy: CRRAMultiIssue [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage426_witness_crra_exists_unique :
    ∃! q : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (sepDemand (fun (j : Fin 2) (x : ℝ) => ∑ i : Fin 2,
          crraSave (![![(2 : ℝ), 3], ![4, 5]] i j) (![![(1 : ℝ), 2], ![3, 4]] i j)
            (![![(2 : ℝ), 1], ![1, 3]] i j) x)) q
```

### 27. `formal/CRRAMultiplicity.lean:245` — `multiplicity_exhibit`

- Verdict: several / not unique
- Economy: CRRAMultiplicity
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem multiplicity_exhibit :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
      ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
      ∧ statePrices p₁ ≠ statePrices p₂
      ∧ statePrices p₁
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
      ∧ statePrices p₂
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
      ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₁ s)
      ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₂ s)
```

### 28. `formal/CRRAMultiplicity.lean:346` — `uniqueness_regression`

- Verdict: unique (bundle/unsure)
- Economy: CRRAMultiplicity
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem uniqueness_regression :
    (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂ → p₁ < p₂
        → CRRAComputeHouseholds.share 1 θ p₁
          = CRRAComputeHouseholds.share 1 θ p₂)
      ∧ (∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0
          ∧ exhibitExcess p₂ = 0)
```

### 29. `formal/CRRAMultiplicity.lean:362` — `multiplicity_not_identification_failure`

- Verdict: several / not unique
- Economy: CRRAMultiplicity [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem multiplicity_not_identification_failure :
    ∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
      ∧ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
          (fun p : ℝ => p) p₁ = {p₁}
      ∧ p₂ ∉ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
          (fun p : ℝ => p) p₁
```

### 30. `formal/CRRAMultiplicity.lean:383` — `selection_not_canonical`

- Verdict: several or mixed (unsure)
- Economy: CRRAMultiplicity
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem selection_not_canonical :
    ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0
```

### 31. `formal/CRRAMultiplicity.lean:399` — `multiplicity_witness`

- Verdict: several / not unique (witness)
- Economy: CRRAMultiplicity
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem multiplicity_witness :
    ((∀ p : ℝ, exhibitExcess p
          = CRRAComputeHouseholds.share
              (StochasticFiniteCRRA.witnessEconomy.σ 0) (1 / 2) p
            * (1 / (2 * p) + 2) - 3 / 2)
        ∧ StochasticFiniteCRRA.witnessEconomy.σ 0 = 2
        ∧ StochasticFiniteCRRA.witnessEconomy.θ 0 = 1 / 4
        ∧ StochasticFiniteCRRA.witnessEconomy.θ 0 ≠ 1 / 2
        ∧ ∀ p : ℝ, 0 < p → exhibitExcess p = 0 →
          goodsExcess p = p / 2 ∧ 0 < goodsExcess p)
      ∧ (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
          ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
          ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₁ s)
          ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₂ s))
```

### 32. `formal/CanonicalJointTuple.lean:846` — `witness_strong_scale_unique`

- Verdict: unique (witness)
- Economy: CanonicalJointTuple [JointEquilibrium, Equilibrium]
- Assumptions: named hypotheses: h

```lean
theorem witness_strong_scale_unique {a : ℝ}
    (h : StrongJointEquilibrium witnessPrimitives
      (fun _ => witnessState a)) :
    a = 1 / 2
```

### 33. `formal/CanonicalJointTuple.lean:908` — `equilibrium_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: CanonicalJointTuple [JointEquilibrium, Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_not_unique_NEGATIVE :
    ∃ z z' : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPrimitives z ∧
        JointEquilibrium witnessPrimitives z' ∧ z ≠ z'
```

### 34. `formal/ClaimantHouseholds.lean:162` — `tpath_exists_unique`

- Verdict: unique
- Economy: ClaimantHouseholds
- Assumptions: named hypotheses: hT, hd1, hl0, hl1, hp0

```lean
theorem tpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {T : (Hh → J → ℝ) → Hh → J → ℝ}
    (hT : ∀ H : Hh → J → ℝ, (∀ h j, 0 ≤ H h j) → ∀ h j, 0 ≤ T H h j) {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, TStep P oc T d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, TStep P oc T d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa
```

### 35. `formal/ClaimsCycle.lean:282` — `kpath_exists_unique`

- Verdict: unique
- Economy: ClaimsCycle
- Assumptions: named hypotheses: hcov, hpay, hS0

```lean
theorem kpath_exists_unique [Nonempty Hh] (hcov : ∀ s, ∃ j, 0 < net C E.R s j)
    (hpay : ∀ j, ∃ s, 0 < net C E.R s j) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, KStep E C γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, KStep E C γ (T t) (ω t) (T (t + 1))) → T = S
```

### 36. `formal/ClaimsCycle.lean:355` — `kpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: ClaimsCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem kpath_exists_unique_witness :
    (∀ s, ∃ j, 0 < net witnessClaims EndogenousCycle.witnessEconomy.R s j) ∧
      (∀ j, ∃ s, 0 < net witnessClaims EndogenousCycle.witnessEconomy.R s j) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (4 : ℝ)) h) ∧
      ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
          ∀ t, KStep EndogenousCycle.witnessEconomy witnessClaims
            (fun _ : Fin 1 => (1 : ℝ)) (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
            ∀ t, KStep EndogenousCycle.witnessEconomy witnessClaims
              (fun _ : Fin 1 => (1 : ℝ)) (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 37. `formal/ClaimsCycle.lean:390` — `kpath_exists_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ClaimsCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem kpath_exists_unique_NEGATIVE :
    (∀ s, ∃ j, 0 < net witnessClaims EndogenousCycle.witnessEconomy.R s j) ∧
      (∀ j, ∃ s, 0 < net witnessClaims EndogenousCycle.witnessEconomy.R s j) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      ¬ (∀ h, 0 < (fun _ : Fin 1 => (-4 : ℝ)) h) ∧
      ¬ ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
          ∀ t, KStep EndogenousCycle.witnessEconomy witnessClaims
            (fun _ : Fin 1 => (1 : ℝ)) (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
            ∀ t, KStep EndogenousCycle.witnessEconomy witnessClaims
              (fun _ : Fin 1 => (1 : ℝ)) (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 38. `formal/CombinedCycle.lean:523` — `xpath_exists_unique`

- Verdict: unique
- Economy: CombinedCycle
- Assumptions: named hypotheses: hS0

```lean
theorem xpath_exists_unique [Nonempty Hh] {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, XStep P δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, XStep P δ (T t) (ω t) (T (t + 1))) → T = S
```

### 39. `formal/CombinedLoop.lean:217` — `kpath_exists_unique`

- Verdict: unique
- Economy: CombinedLoop
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem kpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (σ : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, KStep P oc ω d lam (Pa t) (σ t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, KStep P oc ω d lam (Qa t) (σ t) (Qa (t + 1))) →
        Qa = Pa
```

### 40. `formal/CombinedLoop.lean:257` — `kpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: CombinedLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem kpath_exists_unique_witness :
    ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, KStep (fun _ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ => 1 / 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, KStep (fun _ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ => 1 / 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 41. `formal/CombinedLoop.lean:285` — `kpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: CombinedLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem kpath_exists_unique_hd1_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    Ok (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)), 1) :
      St (Fin 1) (Fin 1)) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, KStep (fun _ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ => 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, KStep (fun _ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ => 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 42. `formal/CompetitiveOwnershipFinanceEquilibrium.lean:473` — `equilibrium_existence_uniqueness_restricted`

- Verdict: unique
- Economy: CompetitiveOwnershipFinanceEquilibrium [equilibrium]
- Assumptions: named hypotheses: hS, hF

```lean
theorem equilibrium_existence_uniqueness_restricted {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hF : 0 < m.entryCost) :
    (∀ f : ℝ, m.unitCost < f → ∃ α : ℝ, ∃ n : ℝ, IsCompetitiveEq m α f n ∧
      n = zeroProfitCount m f ∧ (netFixed m < netOwn m → α = 1) ∧
      (netOwn m < netFixed m → α = 0)) ∧
    (∀ f : ℝ, ∀ α₁ : ℝ, ∀ n₁ : ℝ, ∀ α₂ : ℝ, ∀ n₂ : ℝ,
      IsCompetitiveEq m α₁ f n₁ → IsCompetitiveEq m α₂ f n₂ → n₁ = n₂) ∧
    (∀ f : ℝ, ∀ α : ℝ, ∀ n : ℝ, IsCompetitiveEq m α f n →
      netFixed m < netOwn m → α = 1) ∧
    (∀ f : ℝ, ∀ α : ℝ, ∀ n : ℝ, IsCompetitiveEq m α f n →
      netOwn m < netFixed m → α = 0)
```

### 43. `formal/ComplementUniqueness.lean:187` — `hetero_unique_pos`

- Verdict: unique
- Economy: ComplementUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha, h1, h2

```lean
theorem hetero_unique_pos [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : Hh → ℝ} {a : Hh → J → ℝ} (hW : ∀ h, 0 ≤ W h) (hσ : ∀ h, 0 < σ h)
    (ha : ∀ h k, 0 < a h k) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (aggDemand W σ a) q) (h2 : MultiJoint θ K (aggDemand W σ a) q') :
    q = q'
```

### 44. `formal/ComplementUniqueness.lean:227` — `crra_hetero_unique_all`

- Verdict: unique
- Economy: ComplementUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hS, hpb, hx, h1, h2

```lean
theorem crra_hetero_unique_all [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h)
    (hγ : ∀ h, 0 < γ h) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (crraDemand S γ pb x) q) (h2 : MultiJoint θ K (crraDemand S γ pb x) q') :
    q = q'
```

### 45. `formal/ComplementUniqueness.lean:236` — `crra_hetero_exists_unique`

- Verdict: unique
- Economy: ComplementUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hS, hpb, hx, h0, hS0

```lean
theorem crra_hetero_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h)
    (hγ : ∀ h, 0 < γ h) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) (h0 : Hh)
    (hS0 : 0 < S h0) : ∃! q, MultiJoint θ K (crraDemand S γ pb x) q
```

### 46. `formal/ComplementUniqueness.lean:249` — `crra_hetero_exists_unique_witness`

- Verdict: unique (witness)
- Economy: ComplementUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_hetero_exists_unique_witness :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ h, 0 ≤ (![1, 2] : Fin 2 → ℝ) h) ∧
      (∀ h, 0 < (![2, 3] : Fin 2 → ℝ) h) ∧
      (∀ h j, 0 < (fun _ _ : Fin 2 => (1 / 2 : ℝ)) h j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (0 : ℝ) < (![1, 2] : Fin 2 → ℝ) 0 ∧
      ∃! q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (crraDemand (![1, 2] : Fin 2 → ℝ) (![2, 3] : Fin 2 → ℝ)
          (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) q
```

### 47. `formal/ComplementUniqueness.lean:274` — `crra_hetero_exists_unique_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: ComplementUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_hetero_exists_unique_NEGATIVE :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ h, 0 ≤ (fun _ : Fin 2 => (0 : ℝ)) h) ∧
      (∀ h, 0 < (![2, 3] : Fin 2 → ℝ) h) ∧
      (∀ h j, 0 < (fun _ _ : Fin 2 => (1 / 2 : ℝ)) h j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      ¬ (0 : ℝ) < (fun _ : Fin 2 => (0 : ℝ)) 0 ∧
      ¬ ∃! q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (crraDemand (fun _ : Fin 2 => (0 : ℝ)) (![2, 3] : Fin 2 → ℝ)
          (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) q
```

### 48. `formal/CompleteLoopCRRA.lean:225` — `crra_loop_closes`

- Verdict: unique
- Economy: CompleteLoopCRRA [Complete, jointMap]
- Assumptions: named hypotheses: hP, hk, hx0, hCap, hLevy; hypothesis bundles: CanonicalPrimitives

```lean
theorem crra_loop_closes (P : CanonicalPrimitives I κ J) (hP : Regular P) (σ : I → ℝ)
    (hσ : ∀ i, 0 < σ i) (hk : ∀ i, P.β i * growth P ^ (1 - σ i) < 1) (u : ℝ)
    (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hCap : PriceCapacity (crraPar P σ))
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteProperties (crraPar P σ) u x0 d (compPath (crraPar P σ) u x0 d) ∧
    (∃! path, jointMap (crraPar P σ) u x0 d path = path) ∧
    (∀ i, 0 < crraSave P σ i ∧ crraSave P σ i < 1) ∧
    (∀ i, σ i = 1 → crraSave P σ i = P.β i) ∧
    (∀ t i, 0 < ownerCons (compPath (crraPar P σ) u x0 d t).econ i) ∧
    (∀ t i, σ i ≠ 1 →
      CRRAOptimalAt P σ i (ownerWealth (crraPar P σ) (compPath (crraPar P σ) u x0 d t).econ i)) ∧
    (∀ t i, (ownerCons (compPath (crraPar P σ) u x0 d t).econ i) ^ (-σ i)
      = P.β i * growth P * (ownerCons (compPath (crraPar P σ) u x0 d (t + 1)).econ i) ^ (-σ i))
```

### 49. `formal/CompleteLoopCore.lean:495` — `joint_fixed_point`

- Verdict: unique
- Economy: CompleteLoopCore [Complete, jointMap, fixed]
- Assumptions: named hypotheses: hP, hx0, hCap, hLevy; hypothesis bundles: CanonicalPrimitives

```lean
theorem joint_fixed_point (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) (hCap : PriceCapacity P)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    (∃! path, jointMap P u x0 d path = path) ∧
      ∀ path, jointMap P u x0 d path = path → CompleteProperties P u x0 d path
```

### 50. `formal/CompleteLoopCore.lean:537` — `free_map_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: CompleteLoopCore
- Assumptions: hypothesis bundles: CanonicalPrimitives

```lean
theorem free_map_not_unique_NEGATIVE (P : CanonicalPrimitives I κ J) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    ¬ ∃! path, freeMap P u d path = path
```

### 51. `formal/CompleteLoopCore.lean:609` — `complete_witness`

- Verdict: unique (witness)
- Economy: CompleteLoopCore [Complete, jointMap]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem complete_witness :
    (∀ i, shrinkPar.β i * growth shrinkPar < 1) ∧
    (∀ t, fundingPath canonicalInstitutionalState (fun _ => Disturbance.none) t = 400) ∧
    (∀ t, compK shrinkPar t ≤ 10000 * (1 / 2) ^ t) ∧
    (∃! path, jointMap shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none) path = path) ∧
    CompleteProperties shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none)
      (compPath shrinkPar (1 / 1000) canonicalInstitutionalState (fun _ => Disturbance.none))
```

### 52. `formal/CompleteLoopProduction.lean:609` — `prod_joint_fixed_point`

- Verdict: unique
- Economy: CompleteLoopProduction [prodMap, fixed]
- Assumptions: named hypotheses: hP, hB, hD, hx0, hLevy; hypothesis bundles: CanonicalPrimitives

```lean
theorem prod_joint_fixed_point (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) {m M : ℝ} (hB : Band P m M) (hD : DemandAtBand P M) (u : ℝ)
    (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    (∃! path, prodMap P u x0 d path = path) ∧
      ∀ path, prodMap P u x0 d path = path → ProdProperties P u x0 d m M path
```

### 53. `formal/CompleteLoopProduction.lean:741` — `production_witness`

- Verdict: unique (witness)
- Economy: CompleteLoopProduction [prodMap]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem production_witness :
    (∀ K, 0 < K → outY witY K = 16 * K ^ (2 / 3 : ℝ)) ∧
    prodK witY 0 = 64 ∧ prodK witY 1 = 40 ∧ Rt witY 0 = 2 ∧ Rt witY 1 ≠ 2 ∧
    (∃! path, prodMap witY (1 / 2000) canonicalInstitutionalState
      (fun _ => Disturbance.none) path = path) ∧
    ProdProperties witY (1 / 2000) canonicalInstitutionalState (fun _ => Disturbance.none) 1 64
      (prodPath witY (1 / 2000) canonicalInstitutionalState (fun _ => Disturbance.none))
```

### 54. `formal/ComputeAuditBudgetEquilibrium.lean:441` — `zero_unit_cost_no_unique_audit_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ComputeAuditBudgetEquilibrium
- Assumptions: named hypotheses: hF, hc, hex

```lean
theorem zero_unit_cost_no_unique_audit_NEGATIVE (m : AuditMarket ι)
    (hF : 0 < m.penalty) (hc : m.unitCost = 0)
    (hex : ∃ i, 0 < m.gain i) :
    ∃ a : ι → ℝ, (∀ i, m.gain i ≤ a i * m.penalty) ∧
      auditSpend m a ≤ auditSpend m (requiredAudit m) ∧
      ∃ i, a i ≠ requiredAudit m i
```

### 55. `formal/ComputeCapitalInvariantLaw.lean:380` — `grid_stationary_not_unique_not_convergent`

- Verdict: several / not unique
- Economy: ComputeCapitalInvariantLaw [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem grid_stationary_not_unique_not_convergent :
    MarkovStationary.Law ![1, 0] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![1, 0] ∧
      MarkovStationary.Law ![0, 1] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![0, 1] ∧
      gridMean ![1, 0]
          ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ = 0 ∧
      gridMean ![0, 1]
          ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ = 1 ∧
      ¬ StationaryDistributionComputeGE.ErgodicRegime
          ![![1, 0], ![0, 1]]
```

### 56. `formal/ComputeEquilibriumMultiplicityBoundaries.lean:207` — `aggregates_unique_splits_free`

- Verdict: unique
- Economy: ComputeEquilibriumMultiplicityBoundaries [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem aggregates_unique_splits_free :
    (∀ (A α β γ uc K C K' C' : ℝ), 0 < A → 0 < α → 0 < β →
      0 < γ → γ < 1 → α + γ < 1 → 0 < uc → 0 < K → 0 < C →
      0 < K' → 0 < C' →
      uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = α * β * (1 - γ) * ComputeAugmentedProduction.Y A α γ K 1 C →
      uc * C' = γ * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K' = α * β * (1 - γ)
        * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K = K' ∧ C = C') ∧
    (∀ (A α γ uc β δ K C K' C' : ℝ), 0 < A → 0 < α → 0 < γ →
      γ < 1 → α + γ < 1 → 0 < β → β < 1 → 0 < δ → δ < 1 →
      0 < uc → 0 < K → 0 < C → 0 < K' → 0 < C' →
      uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = StationaryPartialDepreciationComputeGE.kappa α β δ
        * ComputeAugmentedProduction.Y A α γ K 1 C →
      uc * C' = γ * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K' = StationaryPartialDepreciationComputeGE.kappa α β δ
        * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K = K' ∧ C = C') ∧
    (∀ {c₀ u₀ M δc : ℝ} {a : J → ι → ℝ} {X : ι → ℝ}
      (E E' : LongRunComputeIndustryEquilibrium.LongRunEq
        (fun _ => c₀) (fun _ => u₀) a X M δc),
      (∃ j, E.cap j ≠ 0) → (∃ j, E'.cap j ≠ 0) →
      E.p = E'.p ∧ ∑ j, E.cap j = ∑ j, E'.cap j) ∧
    (∀ [DecidableEq ι] {X : ι → ℝ} {M Q₀ : ℝ} {k₁ k₂ : ι},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ → X k₂ = Q₀ →
      k₁ ≠ k₂ →
      ∃ w₁ w₂ : ι → ℝ, w₁ ≠ w₂ ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (fun k => t * w₁ k + (1 - t) * w₂ k) ∈
            IdentifiedSet (fun w : ι → ℝ => ∑ k, w k) (M / Q₀)) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
            (fun k => t * w₁ k + (1 - t) * w₂ k)) ∧
    (∀ {c cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {D : ℝ}
      {x : J → ℝ} {i j : J} {ε lam : ℝ},
      i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lam →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∃ x' : J → ℝ, x' ≠ x ∧
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x' ∧
        x' ∈ IdentifiedSet (CostBasedComputeDispatch.dispatchCost c)
          (CostBasedComputeDispatch.dispatchCost c x)) ∧
    (∃ A A' : Finset (Fin 2), A ≠ A' ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ => 1) (fun _ => 1)
          (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x) ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ => 1) (fun _ => 1)
          (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A' 1 1 x)) ∧
    (∀ [DecidableEq I] (γ lam : ℝ) (κ : I → ℝ),
      (∀ i, 0 < κ i) → 1 + γ ≠ 0 → (γ = 0 ∨ lam = 1) →
      ∀ k l : I, k ≠ l →
      ∃ s s' : I → ℝ, VotedOwnership.Simplex s ∧
        VotedOwnership.Simplex s' ∧
        ConstrainedShares.stepK γ lam κ s = s ∧
        ConstrainedShares.stepK γ lam κ s' = s' ∧ s ≠ s')
```

### 57. `formal/ComputeEquilibriumMultiplicityBoundaries.lean:527` — `multiplicity_regressions`

- Verdict: several / not unique (bundle/unsure)
- Economy: ComputeEquilibriumMultiplicityBoundaries [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem multiplicity_regressions :
    (∀ [DecidableEq I] (γ lam c : ℝ), 0 < c → 1 + γ ≠ 0 →
      (γ = 0 ∨ lam = 1) →
      {s : I → ℝ | VotedOwnership.Simplex s ∧
          ConstrainedShares.stepK γ lam (fun _ => c) s = s}
        = {s : I → ℝ | VotedOwnership.Simplex s}) ∧
    (∀ [Nonempty I] (γ lam : ℝ) (κ : I → ℝ), 0 < γ → 0 ≤ lam →
      lam < 1 → (∀ i, 0 < κ i) →
      ∀ s s' : I → ℝ, VotedOwnership.Simplex s →
        VotedOwnership.Simplex s' →
        ConstrainedShares.stepK γ lam κ s = s →
        ConstrainedShares.stepK γ lam κ s' = s' → s = s') ∧
    (∀ {β : ℝ}, 0 ≤ β → β < 1 → ∀ (d v v' : ℕ →ᵇ ℝ),
      ForwardValuation.T β d v = v →
      ForwardValuation.T β d v' = v' → v = v') ∧
    (∀ {β : ℝ}, 1 ≤ β →
      ForwardValuation.Solves β (fun _ => 0) (fun _ => 0) ∧
      ForwardValuation.Solves β (fun _ => 0) (fun t => β⁻¹ ^ t) ∧
      (fun t : ℕ => β⁻¹ ^ t) ≠ fun _ => 0) ∧
    (∀ (P : S → S → ℝ) (μ ν : S → ℝ),
      MarkovStationary.Law μ → MarkovStationary.Law ν →
      InvariantLaws.Stationary P μ → InvariantLaws.Stationary P ν →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ f : S → ℝ,
      MarkovStationary.Law (fun s => a * μ s + (1 - a) * ν s) ∧
      InvariantLaws.Stationary P (fun s => a * μ s + (1 - a) * ν s) ∧
      StationaryDistributionComputeGE.StationaryAggregates
          (fun s => a * μ s + (1 - a) * ν s) f
        = a * StationaryDistributionComputeGE.StationaryAggregates μ f
          + (1 - a)
            * StationaryDistributionComputeGE.StationaryAggregates
              ν f) ∧
    (∃ (P : Fin 2 → Fin 2 → ℝ) (μ ν f : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
      MarkovStationary.Law ν ∧ InvariantLaws.Stationary P ν ∧
      StationaryDistributionComputeGE.StationaryAggregates μ f = 0 ∧
      StationaryDistributionComputeGE.StationaryAggregates ν f = 1 ∧
      ¬ StationaryDistributionComputeGE.ErgodicRegime P)
```

### 58. `formal/ComputeEquityIssueClearing.lean:233` — `demand_side_clearing`

- Verdict: unique
- Economy: ComputeEquityIssueClearing [MultiJoint, Equilibrium, clearing]
- Assumptions: named hypotheses: hK, hA, hw

```lean
theorem demand_side_clearing {J I : Type*} [Fintype J] [Fintype I]
    [Nonempty I] (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) (hA : ∀ j, 0 < A j)
    (w β σ : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hσ : ∀ i j, 0 < σ i j) :
    (∃ q, MultiIssueEquilibrium.MultiJoint θ K
        (MultiIssueEquilibrium.logDemand A) q ∧
      (∀ j, 0 < q j) ∧
      ∀ j, MultiIssueEquilibrium.logDemand A q j
        = JointProduction.supplyAt (θ j) (K j) (q j)) ∧
    ∃! q, MultiIssueEquilibrium.MultiJoint θ K
      (BeyondLogUniqueness.sepDemand
        fun j x => ∑ i, BeyondLogUniqueness.crraSave (w i j) (β i j)
          (σ i j) x) q
```

### 59. `formal/ComputePriceGeneral.lean:100` — `scarcity_price_unique`

- Verdict: unique
- Economy: ComputePriceGeneral
- Assumptions: named hypotheses: hA, hK, hL, huc, hcap, hbind

```lean
theorem scarcity_price_unique (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : 0 < ∑ j, cap j)
    (hbind : (∑ j, cap j)
      < FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a)) :
    ∃! p : ℝ, JointComputeFactorChoice.unitCost q a < p ∧
      FirmOptimalComputeDemand.Cstar A α γ K L p = ∑ j, cap j
```

### 60. `formal/ComputePriceGeneral.lean:154` — `capacity_one_drop_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: ComputePriceGeneral
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem capacity_one_drop_NEGATIVE :
    ¬ ∃! p : ℝ, JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) < p ∧
      FirmOptimalComputeDemand.Cstar 2 (1 / 4) (1 / 2) 1 1 p
        = ∑ j, (fun _ : Fin 1 => (1 : ℝ)) j
```

### 61. `formal/ComputeTransitionStability.lean:119` — `transition_unique`

- Verdict: unique
- Economy: ComputeTransitionStability
- Assumptions: named hypotheses: h, hK0, hKc0, hKstep, hKcstep

```lean
theorem transition_unique (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0)
    {K' Kc' : ℕ → ℝ} (hK0 : K' 0 = K0) (hKc0 : Kc' 0 = Kc0)
    (hKstep : ∀ t, K' (t + 1)
      = α * β * FactorPrices.output A α (K' t) 1)
    (hKcstep : ∀ t, Kc' (t + 1)
      = (1 - ComputeCapitalTransition.δc δw δr δo t) * Kc' t
        + ComputeCapitalTransition.inv A α β K0 θ lam q h t) :
    ∀ t, K' t = JointHouseholdSaving.Kp A α β K0 t
      ∧ Kc' t = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t
```

### 62. `formal/ConnectedEnterpriseDemo.lean:54` — `formation_unique`

- Verdict: unique
- Economy: ConnectedEnterpriseDemo [Equilibrium]
- Assumptions: named hypotheses: h

```lean
theorem formation_unique {q : ℝ} {a : Fin 2 → ℝ}
    (h : PrimaryCRRAFormation.Equilibrium plan economy q a) :
    q=2 ∧ a=(fun _ => 3)
```

### 63. `formal/ConstitutionMenu.lean:462` — `selection_multiplicity_value_conditional`

- Verdict: several / not unique
- Economy: ConstitutionMenu [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem selection_multiplicity_value_conditional
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (eq : FixedRuleEquilibrium (P := P) par b menu c r) :
    (∃ eq' : FixedRuleEquilibrium (P := P) par b menu c r,
      eq'.sel ≠ eq.sel ∧
      ∀ (β : ℝ) (T : ℕ) (i : I),
        equilibriumValue menu β T c eq' i
          = equilibriumValue menu β T c eq i) ∧
    (∀ (eq₁ eq₂ : FixedRuleEquilibrium (P := P) par b menu c r) (T : ℕ)
        (i : I), 0 < T →
      GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq₁.s.x c i
        ≠ GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq₂.s.x c i →
      equilibriumValue menu 1 T c eq₁ i
        ≠ equilibriumValue menu 1 T c eq₂ i)
```

### 64. `formal/ConstitutionUnique.lean:29` — `return_unique`

- Verdict: unique
- Economy: ConstitutionUnique
- Assumptions: named hypotheses: hy, hS1, hR, hR'

```lean
theorem return_unique {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < y h)
    (hS1 : 0 < IncomeFixedPoint.S δ w y 1) {n R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w y R = n) (e' : (R' - 1) * IncomeFixedPoint.S δ w y R' = n) :
    R = R'
```

### 65. `formal/ConstitutionUnique.lean:48` — `numbers_unique`

- Verdict: unique
- Economy: ConstitutionUnique
- Assumptions: named hypotheses: hy, hS1, hx, hxo, hx', hxo', hR, hR'

```lean
theorem numbers_unique {δ w yo : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < yo h)
    (hS1 : 0 < IncomeFixedPoint.S δ w yo 1)
    {ι : Type*} [Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} {x x' : ι → ℝ}
    (hx : EnergyAllocation.feasible cp Eg x)
    (hxo : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x)
    (hx' : EnergyAllocation.feasible cp Eg x')
    (hxo' : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x')
    {al be : ℝ → ℝ} {πp D wf B k : ℝ} {σ σ' : ℝ}
    (hσ : σ ∈ GeneralEvidence.feas al B k)
    (hσo : ∀ s ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ)
    (hσ' : σ' ∈ GeneralEvidence.feas al B k)
    (hσo' : ∀ s ∈ GeneralEvidence.feas al B k,
      GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ')
    {δb K0 Q R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w yo R = GeneralEvidence.flg πp D wf al be σ +
      (1 - Q / ((EnergyAllocation.value v x - δb) * K0)) * ((EnergyAllocation.value v x - δb) * K0))
    (e' : (R' - 1) * IncomeFixedPoint.S δ w yo R' = GeneralEvidence.flg πp D wf al be σ' +
      (1 - Q / ((EnergyAllocation.value v x' - δb) * K0)) * ((EnergyAllocation.value v x' - δb) * K0)) :
    EnergyAllocation.value v x = EnergyAllocation.value v x' ∧
    GeneralEvidence.flg πp D wf al be σ = GeneralEvidence.flg πp D wf al be σ' ∧
    R = R' ∧
    (∀ h, IncomeFixedPoint.ts (δ h) (w h) (yo h) R = IncomeFixedPoint.ts (δ h) (w h) (yo h) R') ∧
    IncomeFixedPoint.S δ w yo R = IncomeFixedPoint.S δ w yo R'
```

### 66. `formal/ConstitutionUnique.lean:117` — `numbers_unique_witness`

- Verdict: unique (witness)
- Economy: ConstitutionUnique
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem numbers_unique_witness :
    EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] =
      EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] ∧
    GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 =
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 ∧
    (2 : ℝ) = 2 ∧
    (∀ h : Bool, IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
        ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2 =
      IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
        ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2) ∧
    IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
        (fun _ : Bool => (1 : ℝ)) 2 =
      IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
        (fun _ : Bool => (1 : ℝ)) 2
```

### 67. `formal/ConstitutionUnique.lean:198` — `numbers_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ConstitutionUnique
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem numbers_unique_NEGATIVE :
    ¬ (EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(0 : ℝ), 0] =
        EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] ∧
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 =
        GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 ∧
      (2 : ℝ) = 2 ∧
      (∀ h : Bool, IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
          ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2 =
        IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
          ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2) ∧
      IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (fun _ : Bool => (1 : ℝ)) 2 =
        IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (fun _ : Bool => (1 : ℝ)) 2)
```

### 68. `formal/ContinuumLimitIdentification.lean:106` — `continuum_price_unique_leg`

- Verdict: unique
- Economy: ContinuumLimitIdentification
- Assumptions: named hypotheses: hc, hP, hpos, hne

```lean
theorem continuum_price_unique_leg {S : Type*} [Fintype S]
    [DecidableEq S] (P : Set (S → ℝ)) (ε c : ℝ) (hε : 0 < ε)
    (hc : 0 < c) (k : S)
    (hP : ∀ q ∈ P, ∑ s, q s ^ 2 = 1)
    (hpos : ∀ q ∈ P, ∀ s, ε ≤ q s) (hne : P.Nonempty) :
    ∃ u : (S → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ y z : S → ℝ, (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
        u y < u z) ∧
      ∀ p ∈ P, ContinuumUnique.dot p
          (fun s => c * ContinuumUnique.dirk k p s) = 0 ∧
        ∀ y, ContinuumUnique.dot p y ≤ 0 →
          y ≠ (fun s => c * ContinuumUnique.dirk k p s) →
          u y < u (fun s => c * ContinuumUnique.dirk k p s)
```

### 69. `formal/ControlCycle.lean:215` — `cpath_exists_unique`

- Verdict: unique
- Economy: ControlCycle
- Assumptions: named hypotheses: hinj, hB0, hB, hz, hS0

```lean
theorem cpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh)
    (hinj : ∀ x y : J → ℝ, (∀ s, W E.R x s = W E.R y s) → x = y) {B : Sx → J → ℝ}
    (hB0 : ∀ s j, 0 ≤ B s j) (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E B z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E B z γ (T t) (ω t) (T (t + 1))) → T = S
```

### 70. `formal/ControlCycle.lean:372` — `cpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: ControlCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cpath_exists_unique_witness :
    (∀ x y : Fin 2 → ℝ,
        (∀ s, W EndogenousCycle.witnessEconomy.R x s
          = W EndogenousCycle.witnessEconomy.R y s) → x = y) ∧
      (∀ s j, 0 ≤ (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ)) s j) ∧
      (∀ s j, 0 < EndogenousCycle.witnessEconomy.R s j →
        0 < (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ)) s j) ∧
      (∀ h s, 0 < (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ)) h s) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (4 : ℝ)) h) ∧
      ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
          ∀ t, CStep EndogenousCycle.witnessEconomy
            (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ))
            (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
            (fun _ : Fin 1 => (1 : ℝ)) (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
            ∀ t, CStep EndogenousCycle.witnessEconomy
              (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ))
              (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
              (fun _ : Fin 1 => (1 : ℝ)) (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 71. `formal/ControlCycle.lean:436` — `cpath_exists_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ControlCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cpath_exists_unique_NEGATIVE :
    (∀ x y : Fin 2 → ℝ,
        (∀ s, W EndogenousCycle.witnessEconomy.R x s
          = W EndogenousCycle.witnessEconomy.R y s) → x = y) ∧
      (∀ s j, 0 ≤ (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ)) s j) ∧
      (∀ s j, 0 < EndogenousCycle.witnessEconomy.R s j →
        0 < (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ)) s j) ∧
      (∀ h s, 0 < (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ)) h s) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      ¬ (∀ h, 0 < (fun _ : Fin 1 => (-4 : ℝ)) h) ∧
      ¬ ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
          ∀ t, CStep EndogenousCycle.witnessEconomy
            (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ))
            (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
            (fun _ : Fin 1 => (1 : ℝ)) (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
            ∀ t, CStep EndogenousCycle.witnessEconomy
              (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ℝ))
              (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
              (fun _ : Fin 1 => (1 : ℝ)) (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 72. `formal/CoordinationLockIn.lean:215` — `two_equilibria`

- Verdict: several / not unique
- Economy: CoordinationLockIn [Equilibrium]
- Assumptions: named hypotheses: hcost, hlone, hfull

```lean
theorem two_equilibria (vA exitCost : ℝ) (vB : ℕ → ℝ)
    [Nonempty I] (hcost : 0 ≤ exitCost)
    (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    Equilibrium vA exitCost vB (fun _ : I => false) ∧
    Equilibrium vA exitCost vB (fun _ : I => true) ∧
    (∀ i : I, payoff vA exitCost vB (fun _ : I => false) i
      < payoff vA exitCost vB (fun _ : I => true) i) ∧
    vA < vB (Fintype.card I)
```

### 73. `formal/CoordinationLockIn.lean:413` — `two_equilibria_witness_1305`

- Verdict: several / not unique (witness)
- Economy: CoordinationLockIn [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem two_equilibria_witness_1305 :
    Equilibrium (I := Fin 3) (10 : ℝ) (1 : ℝ)
        (fun m : ℕ => (8 : ℝ) + 2 * (m : ℝ)) (fun _ => false) ∧
    Equilibrium (I := Fin 3) (10 : ℝ) (1 : ℝ)
        (fun m : ℕ => (8 : ℝ) + 2 * (m : ℝ)) (fun _ => true) ∧
    ∀ i : Fin 3, payoff (10 : ℝ) (1 : ℝ)
        (fun m : ℕ => (8 : ℝ) + 2 * (m : ℝ)) (fun _ => false) i <
      payoff (10 : ℝ) (1 : ℝ)
        (fun m : ℕ => (8 : ℝ) + 2 * (m : ℝ)) (fun _ => true) i
```

### 74. `formal/CorrectedSavingLeg.lean:143` — `pinned_level_unique`

- Verdict: unique
- Economy: CorrectedSavingLeg
- Assumptions: named hypotheses: hb, h, h'

```lean
theorem pinned_level_unique (par : Primitives I κ J)
    {z : JointState I κ J}
    (hb : aggPatience par z.x ≠ 0) {c c' : ℝ}
    (h : sOf par z.K z.x = c * aggPatience par z.x)
    (h' : sOf par z.K z.x = c' * aggPatience par z.x) :
    c = c'
```

### 75. `formal/CostlyScale.lean:76` — `cpath_exists_unique`

- Verdict: unique
- Economy: CostlyScale
- Assumptions: named hypotheses: hdep, hx0

```lean
theorem cpath_exists_unique [Nonempty Hh] (hσ : 0 < σ) (hσ1 : σ < 1) (hdep : dep ≤ 1)
    (hκ : 0 < κ) {x0 : (Hh → ℝ) × ℝ} (hx0 : Good x0) (ω : ℕ → Sx) :
    ∃ x : ℕ → (Hh → ℝ) × ℝ, (x 0 = x0 ∧ ∀ t, CStep E σ dep κ (x t) (ω t) (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Hh → ℝ) × ℝ, (y 0 = x0 ∧ ∀ t, CStep E σ dep κ (y t) (ω t) (y (t + 1))) →
        y = x
```

### 76. `formal/CostlyScale.lean:198` — `cpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: CostlyScale
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cpath_exists_unique_witness :
    ∃ x : ℕ → (Fin 1 → ℝ) × ℝ,
      (x 0 = ((![4] : Fin 1 → ℝ), 1) ∧
        ∀ t, CStep InvestmentGrowth.growthWitnessEconomy (1 / 2) 0 1 (x t)
          ((fun _ => 0) t) (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Fin 1 → ℝ) × ℝ,
        (y 0 = ((![4] : Fin 1 → ℝ), 1) ∧
          ∀ t, CStep InvestmentGrowth.growthWitnessEconomy (1 / 2) 0 1 (y t)
            ((fun _ => 0) t) (y (t + 1))) →
        y = x
```

### 77. `formal/CrossPriceUniqueness.lean:78` — `cross_unique`

- Verdict: unique
- Economy: CrossPriceUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hgs, hsc, h, h'

```lean
theorem cross_unique (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (D : (J → ℝ) → J → ℝ) (hgs : GrossSubst D) (hsc : ScaleSpend D) {q q' : J → ℝ}
    (h : MultiJoint θ K D q) (h' : MultiJoint θ K D q') : q = q'
```

### 78. `formal/CrossPriceUniqueness.lean:130` — `ces_unique`

- Verdict: unique
- Economy: CrossPriceUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha, h, h'

```lean
theorem ces_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ : 1 ≤ σ) (ha : ∀ k, 0 < a k) {q q' : J → ℝ}
    (h : MultiJoint θ K (cesDemand W σ a) q) (h' : MultiJoint θ K (cesDemand W σ a) q') :
    q = q'
```

### 79. `formal/CrossPriceUniqueness.lean:140` — `stage429_witness_ces_unique`

- Verdict: unique (witness)
- Economy: CrossPriceUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage429_witness_ces_unique :
    ∀ q q' : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q →
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q' →
      q = q'
```

### 80. `formal/CrraCycle.lean:97` — `joint_unique`

- Verdict: unique
- Economy: CrraCycle
- Assumptions: named hypotheses: hy, hk, hc, hv, hWv, hb, hge

```lean
theorem joint_unique {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ) {R : Sx → J → ℝ} {q u v : J → ℝ}
    (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u) (hc : 0 < c) (hv : ∀ j, 0 ≤ v j)
    (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : V γ π δ R (y / (1 + γ)) u ≤ V γ π δ R c v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s
```

### 81. `formal/CrraCycle.lean:244` — `cpath_exists_unique`

- Verdict: unique
- Economy: CrraCycle
- Assumptions: named hypotheses: hS0

```lean
theorem cpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, 0 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E δ (T t) (ω t) (T (t + 1))) → T = S
```

### 82. `formal/CrraStrictQC.lean:133` — `crra_prices_unique`

- Verdict: unique
- Economy: CrraStrictQC
- Assumptions: named hypotheses: hinj, hpos, hce, hhom, hconc, hB, hD, he, he'

```lean
theorem crra_prices_unique {B : ι → ℝ} {R : Sx → J → ℝ}
    (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hpos : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → ∀ s, 0 < pay R z s)
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), (∀ s, 0 < pay R z s) →
      0 < M k z ∧ ut (δ k) (M k z) = EU (δ k) (π k) (pay R z))
    (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {Dv : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (Dv k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') :
    x = x' ∧ q = q'
```

### 83. `formal/CrraStrictQC.lean:168` — `crra_prices_unique_witness`

- Verdict: unique (witness)
- Economy: CrraStrictQC
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_prices_unique_witness :
    (∃ x q, Eqm (ι := Fin 1) (J := Fin 1) (fun _ : Fin 1 => (1 : ℝ))
      (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q) ∧
    ∀ x x' q q', Eqm (ι := Fin 1) (J := Fin 1) (fun _ : Fin 1 => (1 : ℝ))
        (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q →
      Eqm (ι := Fin 1) (J := Fin 1) (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x' q' →
      x = x' ∧ q = q'
```

### 84. `formal/CrraStrictQC.lean:247` — `crra_prices_unique_hinj_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: CrraStrictQC
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_prices_unique_hinj_drop_NEGATIVE :
    ¬ (∀ z w : Fin 2 → ℝ,
      pay (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) z = pay (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) w → z = w) ∧
    (∀ k : Fin 2, -1 < (fun _ : Fin 2 => (0 : ℝ)) k) ∧
    (∀ (k : Fin 2) (s : Fin 2), 0 < (fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) k s) ∧
    (∀ k : Fin 2, ∀ z : Fin 2 → ℝ, z ∈ C → 0 < (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k z →
      ∀ s, 0 < pay (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) z s) ∧
    (∀ k : Fin 2, ∀ z : Fin 2 → ℝ, z ∈ C →
      (∀ s, 0 < pay (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) z s) →
      0 < (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k z ∧
        ut ((fun _ : Fin 2 => (0 : ℝ)) k) ((fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k z) =
          EU ((fun _ : Fin 2 => (0 : ℝ)) k) ((fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) k)
            (pay (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) z)) ∧
    (∀ (k : Fin 2) (z : Fin 2 → ℝ) (t : ℝ), z ∈ C → 0 < t →
      (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k (t • z) = t * (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k z) ∧
    (∀ k : Fin 2, ConcaveOn ℝ C ((fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k)) ∧
    (∀ k : Fin 2, 0 < (fun _ : Fin 2 => (1 : ℝ)) k) ∧
    (∀ (k : Fin 2) (z : Fin 2 → ℝ) (j : Fin 2), z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k (z + t • Pi.single j (1 : ℝ)))
        ((fun (_ : Fin 2) (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) k z j) 0) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ : Fin 2 => (1 : ℝ)) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2))
      (fun (k j : Fin 2) => if j = k then (1 : ℝ) else 0) (fun _ : Fin 2 => (1 : ℝ)) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ : Fin 2 => (1 : ℝ)) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2))
      (fun (k j : Fin 2) => if j = k then (0 : ℝ) else 1) (fun _ : Fin 2 => (1 : ℝ)) ∧
    ¬ ((fun (k j : Fin 2) => if j = k then (1 : ℝ) else 0) =
        (fun (k j : Fin 2) => if j = k then (0 : ℝ) else 1) ∧
      (fun _ : Fin 2 => (1 : ℝ)) = (fun _ : Fin 2 => (1 : ℝ)))
```

### 85. `formal/CrraZeroState.lean:120` — `crra_prices_unique0`

- Verdict: unique
- Economy: CrraZeroState
- Assumptions: named hypotheses: hinj, hRD, hce, hhom, hconc, hB, hD, he, he'

```lean
theorem crra_prices_unique0 {B : ι → ℝ} {R : Sx → J → ℝ}
    (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ1 : ∀ k, -1 < δ k) (hδ0 : ∀ k, δ k < 0) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hRD : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → pay R z ∈ (D0 : Set (Sx → ℝ)))
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), pay R z ∈ (D0 : Set (Sx → ℝ)) →
      0 < M k z ∧ u0 (δ k) (M k z) = EU0 (δ k) (π k) (pay R z))
    (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {Dv : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (Dv k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') :
    x = x' ∧ q = q'
```

### 86. `formal/DatedJointExistence.lean:448` — `equilibrium_path_unique`

- Verdict: unique
- Economy: DatedJointExistence [JointEquilibrium, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hz, hz'

```lean
theorem equilibrium_path_unique (par : Primitives I κ J)
    {z z' : ℕ → JointState I κ J}
    (hz : JointEquilibrium par z) (hz' : JointEquilibrium par z') :
    ∀ t, (z t).K = (z' t).K ∧ (z t).x = (z' t).x
      ∧ (z t).s = (z' t).s ∧ (z t).kappa = (z' t).kappa
      ∧ (z t).m = (z' t).m ∧ (z t).ballot = (z' t).ballot
      ∧ (z t).ph = (z' t).ph ∧ (z t).w = (z' t).w
      ∧ (z t).retained = (z' t).retained
      ∧ (z t).floor = (z' t).floor ∧ (z t).esc = (z' t).esc
      ∧ (z t).p = (z' t).p ∧ (z t).Kc = (z' t).Kc
      ∧ (z t).sector = (z' t).sector
```

### 87. `formal/DecentralisedEquilibriumImplementation.lean:499` — `implementing_price_exists_unique`

- Verdict: unique
- Economy: DecentralisedEquilibriumImplementation
- Assumptions: named hypotheses: ha

```lean
theorem implementing_price_exists_unique {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    allocAtPrice m (pigouvianPrice m) = socialAlloc m ∧
    (∀ q : ℝ, allocAtPrice m q = socialAlloc m ↔ q = pigouvianPrice m) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, allocAtPrice m q₁ = socialAlloc m →
      allocAtPrice m q₂ = socialAlloc m → q₁ = q₂) ∧
    (∀ q : ℝ, allocAtPrice m q - socialAlloc m =
      (pigouvianPrice m - q) / m.curvature) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, q₁ < q₂ →
      allocAtPrice m q₂ < allocAtPrice m q₁)
```

### 88. `formal/DisputeCost.lean:203` — `dpath_exists_unique`

- Verdict: unique
- Economy: DisputeCost
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem dpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {φ : Hh → Sx → ℝ}
    {d : J → ℝ} (hφ1 : ∀ h s, φ h s ≤ 1) (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, DStep P φ d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, DStep P φ d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 89. `formal/DisputedFund.lean:261` — `cpath_exists_unique`

- Verdict: unique
- Economy: DisputedFund
- Assumptions: named hypotheses: hAv, hr, hg, hq0; hypothesis bundles: COk

```lean
theorem cpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (cert : CSt Hh J → Ξ → Sx → Prop) {q0 : CSt Hh J} (hq0 : COk q0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, COk (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t)) ∧
    (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t) (ξ t)
      (σ t) (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ (t + 1))) ∧
    ∀ Qa : ℕ → CSt Hh J, Qa 0 = q0 →
      (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ
```

### 90. `formal/DividendHours.lean:69` — `labour_fixed`

- Verdict: unique
- Economy: DividendHours [fixed]
- Assumptions: named hypotheses: hw

```lean
theorem labour_fixed [Nonempty I] {w : ℝ} (hw : 0 < w) {μ φ θ : I → ℝ} (hμ : ∀ i, 0 < μ i)
    (hφ : ∀ i, 0 < φ i) (hθ : ∀ i, 0 ≤ θ i) :
    ∃! L : ℝ, 0 < L ∧ supply w μ φ θ L = L
```

### 91. `formal/DividendHours.lean:176` — `no_labour_without_mass_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: DividendHours
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem no_labour_without_mass_NEGATIVE :
    ¬ (∀ i : Unit, 0 < (fun _ => (0 : ℝ)) i) ∧
      ¬ ∃! L : ℝ, 0 < L ∧
        supply (I := Unit) 1 (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) L = L
```

### 92. `formal/DomainAtlas.lean:127` — `equilibrium_unique`

- Verdict: unique
- Economy: DomainAtlas [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_unique (D : Domain e) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 93. `formal/DomainAtlas.lean:137` — `stationary_unique`

- Verdict: unique
- Economy: DomainAtlas [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_unique (D : Domain e) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 94. `formal/DomainAtlas.lean:307` — `lambda_one_not_unique`

- Verdict: several / not unique
- Economy: DomainAtlas
- Assumptions: named hypotheses: hkl

```lean
theorem lambda_one_not_unique (V : e.Valid) {k l : I} (hkl : k ≠ l) :
    ∃ K L w r γ : ℝ, ∃ ℓ y y' : I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y ∧
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y' ∧
      y ≠ y'
```

### 95. `formal/EffortLearning.lean:99` — `mpath_exists_unique`

- Verdict: unique
- Economy: EffortLearning
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem mpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh}
    {d lr : J → ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : ∀ j, 0 ≤ lr j) (hl1 : ∀ j, lr j < 1)
    {p0 : St Hh J} (hp0 : (∀ h, 0 < p0.1 h) ∧ (∀ h j, 0 ≤ p0.2.1 h j) ∧ ∀ j, 0 < p0.2.2 j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, MStep P d lr (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ (∀ h j, 0 ≤ (Pa t).2.1 h j) ∧ ∀ j, 0 < (Pa t).2.2 j) ∧
      ∀ Qa : ℕ → St Hh J,
        (Qa 0 = p0 ∧ ∀ t, MStep P d lr (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 96. `formal/EffortLearning.lean:171` — `mpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: EffortLearning
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem mpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, fun _ => 8) ∧
        ∀ t, MStep (fun _ _ => unitSetup) (fun _ => 1 / 2) (fun _ => 1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ (∀ h j, 0 ≤ (Pa t).2.1 h j) ∧
        ∀ j, 0 < (Pa t).2.2 j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, fun _ => 8) ∧
          ∀ t, MStep (fun _ _ => unitSetup) (fun _ => 1 / 2) (fun _ => 1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 97. `formal/EffortLearning.lean:194` — `mpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: EffortLearning
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem mpath_exists_unique_hd1_drop_NEGATIVE :
    (∀ _j : Fin 1, (0 : ℝ) ≤ 1 / 2) ∧ (∀ _j : Fin 1, (1 / 2 : ℝ) < 1) ∧
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ (∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
      ∀ _j : Fin 1, (0 : ℝ) < 8) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, fun _ => 8) ∧
        ∀ t, MStep (fun _ _ => unitSetup) (fun _ => 2) (fun _ => 1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ (∀ h j, 0 ≤ (Pa t).2.1 h j) ∧
        ∀ j, 0 < (Pa t).2.2 j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, fun _ => 8) ∧
          ∀ t, MStep (fun _ _ => unitSetup) (fun _ => 2) (fun _ => 1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 98. `formal/EndToEnd.lean:250` — `uniqueEquilibrium`

- Verdict: unique
- Economy: EndToEnd [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem uniqueEquilibrium (V : e.Valid) : UniqueEquilibrium e
```

### 99. `formal/EndToEnd.lean:259` — `stationaryUnique`

- Verdict: unique
- Economy: EndToEnd [stationary]
- Assumptions: named hypotheses: hl

```lean
theorem stationaryUnique (V : e.Valid) (hl : e.lam < 1) : StationaryUnique e
```

### 100. `formal/EndogenousCycle.lean:147` — `path_exists_unique`

- Verdict: unique
- Economy: EndogenousCycle
- Assumptions: named hypotheses: hS0

```lean
theorem path_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, Step E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, Step E (T t) (ω t) (T (t + 1))) → T = S
```

### 101. `formal/EndogenousCycle.lean:345` — `path_exists_unique_witness`

- Verdict: unique (witness)
- Economy: EndogenousCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem path_exists_unique_witness :
    (∀ h, 0 < (fun _ : Fin 1 => (4 : ℝ)) h) ∧
      ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
          ∀ t, Step witnessEconomy (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
            ∀ t, Step witnessEconomy (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 102. `formal/EndogenousCycle.lean:363` — `path_exists_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: EndogenousCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem path_exists_unique_NEGATIVE :
    ¬ (∀ h, 0 < (fun _ : Fin 1 => (-4 : ℝ)) h) ∧
      ¬ ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
          ∀ t, Step witnessEconomy (S t) ((fun _ : ℕ => (0 : Fin 2)) t)
            (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (-4 : ℝ)) ∧
            ∀ t, Step witnessEconomy (T t) ((fun _ : ℕ => (0 : Fin 2)) t)
              (T (t + 1))) → T = S
```

### 103. `formal/EndogenousFactorPriceClearing.lean:339` — `clearing_price_unique`

- Verdict: unique
- Economy: EndogenousFactorPriceClearing [clearing]
- Assumptions: named hypotheses: hA, hK, hL, huc, h, h'

```lean
theorem clearing_price_unique (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x)
    (h' : FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
      invG' Mh' x') :
    p = p' ∧ C = C' ∧ Mh = Mh'
```

### 104. `formal/EndogenousFactorPriceClearing.lean:412` — `scarcity_price_exists`

- Verdict: unique
- Economy: EndogenousFactorPriceClearing
- Assumptions: named hypotheses: hA, hK, hL, huc, hcap, hbind

```lean
theorem scarcity_price_exists (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : 0 < ∑ j, cap j)
    (hbind : (∑ j, cap j)
      < FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a)) :
    ∃! p : ℝ, JointComputeFactorChoice.unitCost q a < p ∧
      FirmOptimalComputeDemand.Cstar A α γ K L p = ∑ j, cap j
```

### 105. `formal/EndogenousFiniteHorizonExistence.lean:423` — `acceptance_tests_wave11`

- Verdict: unique (bundle/unsure)
- Economy: EndogenousFiniteHorizonExistence [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem acceptance_tests_wave11 :
    (∀ (par : ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
        (s0 : DynamicState I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      ¬ ∀ (t : ℕ) (s : DynamicState I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        0 < s.K ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency par tr (ctx t) s) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (C : ℝ), ParamsValid par → (∀ i, 0 < par.μ i) →
      (∑ i, par.μ i = 1) → VotedOwnership.Simplex s.x →
      0 < s.K → 0 < C →
      ∃! L : ℝ, 0 < L ∧ L < 1 ∧
        L = EndogenousLabourAndHours.labourMap par s C L ∧
        ∃ i, 0 < EndogenousLabourAndHours.hoursOf par s L C i) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (L C Rg Dmax : ℝ), ParamsValid par →
      (∀ i, 0 < par.μ i) → VotedOwnership.Simplex s.x →
      0 < s.K → 0 < C → 0 < L →
      L = EndogenousLabourAndHours.labourMap par s C L →
      0 < Rg → 0 < par.θ → par.θ < 1 → 0 ≤ Dmax →
      ((∃ D : ℝ, D ∈ Set.Icc 0 Dmax ∧
          EndogenousIncomeExpenditureSaving.expenditureOf par s L C
              D Rg
            = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
                s.K L C / par.θ) ↔
        EndogenousIncomeExpenditureSaving.expenditureOf par s L C 0
            Rg
          ≤ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
              s.K L C / par.θ ∧
        par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K
            L C / par.θ
          ≤ EndogenousIncomeExpenditureSaving.expenditureOf par s L
              C Dmax Rg)) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (L : ℝ),
      0 ≤ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a) →
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a) ≤ s.Kc →
      0 < JointComputeFactorChoice.unitCost par.q par.a →
      ∃ x : J → ℝ,
        x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
            (fun _ => par.a)
            (OperatorSupplyAttainability.capOf s)
            (JointComputeFactorChoice.unitCost par.q par.a) ∧
        (∑ j, x j) = FirmOptimalComputeDemand.Cstar par.A par.α
          par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a)) ∧
    (∀ (savings retained alloc Rg Rc ph : ℝ), 0 ≤ savings →
      0 ≤ retained → 0 < ph →
      alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
        (FundingPortfolioAndGoodsClosure.fundsOf savings retained) →
      FirmComputeInvestmentFunding.Funding savings retained alloc
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained
            - alloc) ∧
      ph * FundingPortfolioAndGoodsClosure.invCOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
          alloc
        = FundingPortfolioAndGoodsClosure.fundsOf savings retained
          - alloc) ∧
    (∀ (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J)
        (s : ESCBookBudgetDynamics.DatedStocks J),
      (ESCBookBudgetDynamics.budgetLinesOf ψ q).receipts
        = ψ * q.p * q.C + q.falseSettled ∧
      (ESCBookBudgetDynamics.stepStocks ψ q s).receivables
          - s.receivables
        = (1 - ψ) * q.p * q.C) ∧
    (∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      c ∈ menu.constitutions → r ∈ menu.accessRegimes →
      (∀ c' ∈ menu.constitutions, ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges (I := I) c' r') →
      (GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).1
          ∈ menu.constitutions ∧
      (GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).2
          ∈ menu.accessRegimes) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s : ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : DerivedSelection J), ParamsValid par →
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b →
      0 < b.Kmin → 0 ≤ b.Kcmin → DerivedRegime par b s sel →
      FiniteHorizonComputeEquilibriumExistence.DateConsistency par
        (InvariantDomainAndTruncation.truncationOf par b)
        (ctxOf par s sel) s.toDynamicState ∧
      ComputeMarketClearingMap.ClearingSelection par
        (InvariantDomainAndTruncation.truncationOf par b)
        (ctxOf par s sel) s.toDynamicState
        (JointComputeFactorChoice.unitCost par.q par.a))
```

### 106. `formal/EndogenousLabourAndHours.lean:313` — `labour_fixed_point_exists_unique`

- Verdict: unique
- Economy: EndogenousLabourAndHours [Simplex, Equilibrium, fixed]
- Assumptions: named hypotheses: hx, hK, hC; hypothesis bundles: ParamsValid

```lean
theorem labour_fixed_point_exists_unique
    (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
    (C : ℝ) (V : ParamsValid par) (hμ : ∀ i, 0 < par.μ i)
    (hμsum : ∑ i, par.μ i = 1) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) :
    ∃! L : ℝ, 0 < L ∧ L < 1 ∧ L = labourMap par s C L ∧
      ∃ i, 0 < hoursOf par s L C i
```

### 107. `formal/EndogenousLabourAndHours.lean:536` — `labour_regressions`

- Verdict: unique (bundle/unsure)
- Economy: EndogenousLabourAndHours [Equilibrium]
- Assumptions: named hypotheses: hK; hypothesis bundles: ParamsValid

```lean
theorem labour_regressions (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hK : 0 < s.K) :
    (∃! L : ℝ, 0 < L ∧ L = LabourAggregate.Lsup par.μ par.m par.φ
        (FactorPrices.wage par.A par.α s.K L)) ∧
    (∀ (w : ℝ) (θ : I → ℝ), 0 < w → (∀ i, 0 ≤ θ i) →
      ∃! L : ℝ, 0 < L ∧ DividendHours.supply w par.μ par.φ θ L = L) ∧
    (∀ (w : ℕ → ℝ) (m : ℕ → I → ℝ) (A α γ K C : ℝ) (t : ℕ),
      (∀ t, 0 < w t) → 0 < A → 0 < K → 0 < C → α + γ < 1 →
      (∀ i, w t ≤ par.φ i * m t i) →
      TransitionDividendLabour.labourAgg par.μ w m par.φ t = 0 ∧
      (1 : ℝ) - TransitionDividendLabour.labourAgg par.μ w m par.φ t
        = 1)
```

### 108. `formal/EndogenousLabourAndHours.lean:568` — `labour_fixed_point_exists_unique_witness`

- Verdict: unique (witness)
- Economy: EndogenousLabourAndHours [Equilibrium, fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem labour_fixed_point_exists_unique_witness :
    ∃! L : ℝ, 0 < L ∧ L < 1 ∧
      L = labourMap DynamicComputeEquilibriumState.witnessParamsFin1
        DynamicComputeEquilibriumState.witnessStateFin1 1 L ∧
      ∃ i, 0 < hoursOf
        DynamicComputeEquilibriumState.witnessParamsFin1
        DynamicComputeEquilibriumState.witnessStateFin1 L 1 i
```

### 109. `formal/EndogenousLoopClosure.lean:871` — `loop_econ_unique`

- Verdict: unique
- Economy: EndogenousLoopClosure [JointEquilibrium, Equilibrium]
- Assumptions: named hypotheses: hP, h; hypothesis bundles: CanonicalPrimitives

```lean
theorem loop_econ_unique (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {path : ℕ → LoopState I κ J} (h : JointEquilibrium P (fun t => (path t).econ)) :
    ∀ t, (path t).econ.K = (econPath P t).K ∧ (path t).econ.x = (econPath P t).x
```

### 110. `formal/EndogenousLoopClosure.lean:1112` — `saving_investment_unique`

- Verdict: unique
- Economy: EndogenousLoopClosure [JointEquilibrium, Equilibrium]
- Assumptions: named hypotheses: hP, hEq; hypothesis bundles: CanonicalPrimitives

```lean
theorem saving_investment_unique (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {path : ℕ → LoopState I κ J} (hEq : JointEquilibrium P (fun t => (path t).econ))
    (t : ℕ) :
    settledSaving (path t).econ = settledSaving (econPath P t) ∧
      investment P (path t).econ = investment P (econPath P t)
```

### 111. `formal/EndogenousMenu.lean:91` — `epath_exists_unique`

- Verdict: unique
- Economy: EndogenousMenu
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem epath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, EStep Av P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, EStep Av P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 112. `formal/EndogenousMenu.lean:264` — `epath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: EndogenousMenu
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem epath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 113. `formal/EndogenousMenu.lean:284` — `epath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: EndogenousMenu
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem epath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 114. `formal/EndogenousPriceDiscovery.lean:283` — `clearing_existence_uniqueness`

- Verdict: unique
- Economy: EndogenousPriceDiscovery [clearing]
- Assumptions: named hypotheses: hb, hd

```lean
theorem clearing_existence_uniqueness (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    excess m (clearingPrice m) = 0 ∧
    demand m (clearingPrice m) = clearingQty m ∧
    supply m (clearingPrice m) = clearingQty m ∧
    (∀ p : ℝ, excess m p = 0 → p = clearingPrice m) ∧
    (0 < clearingPrice m ↔ m.supplyBase < m.demandIntercept) ∧
    (0 < clearingQty m ↔
      0 < m.supplySlope * m.demandIntercept
        + m.demandSlope * m.supplyBase)
```

### 115. `formal/EndogenousWealthDistribution.lean:681` — `long_run_distribution_characterisation`

- Verdict: unique
- Economy: EndogenousWealthDistribution [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0

```lean
theorem long_run_distribution_characterisation
    (par : ComputeEquilibriumParams I κ J)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γ lam τ : ℝ) (x0 : I → ℝ) (i : I)
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) :
    ((0 ≤ γ → 0 < x0 i
        → (∀ j, j ≠ i → par.βi j < par.βi i)
        → Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1
                (OwnershipShareMap.weightsOf par) x0 t i)
            atTop (𝓝 1)
          ∧ (∀ j, j ≠ i → Tendsto (fun t =>
                UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t j)
              atTop (𝓝 0))
          ∧ Tendsto (fun t => CaptureConcentration.herf
                (UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t))
              atTop (𝓝 1))
      ∧ (0 < γ → 0 ≤ lam → lam < 1
          → ∃ ss : I → ℝ, VotedOwnership.Simplex ss
              ∧ ConstrainedShares.stepK γ lam
                    (OwnershipShareMap.weightsOf par) ss = ss
              ∧ (∀ y0 : I → ℝ, VotedOwnership.Simplex y0
                  → ∀ k, Tendsto (fun t =>
                        UnequalPatienceComputeGE.sharePath
                          γ lam
                          (OwnershipShareMap.weightsOf par)
                          y0 t k)
                      atTop (𝓝 (ss k)))
              ∧ (∀ i j, par.βi i < par.βi j → ss i < ss j)
              ∧ ∀ k, (1 - lam) * γ / (Fintype.card I : ℝ)
                    / (1 + γ) ≤ ss k ∧ 0 < ss k)
      ∧ (∀ wmin wmax : ℝ, 0 ≤ γ → 0 ≤ lam → lam ≤ 1
          → 0 < τ → τ ≤ 1
          → (∀ k, wmin ≤ OwnershipShareMap.weightsOf par k)
          → (∀ k, OwnershipShareMap.weightsOf par k ≤ wmax)
          → 0 < wmin
          → (∀ t, VotedOwnership.Simplex
                (LeviesAndInheritance.levyPath γ lam
                  (OwnershipShareMap.weightsOf par) τ x0 t))
              ∧ (∀ t k, τ / (Fintype.card I : ℝ)
                  ≤ LeviesAndInheritance.levyPath γ lam
                      (OwnershipShareMap.weightsOf par) τ x0
                      (t + 1) k)
              ∧ (∃ xstar, VotedOwnership.Simplex xstar
                  ∧ LeviesAndInheritance.levySuccessor γ lam
                        (OwnershipShareMap.weightsOf par) τ
                        xstar = xstar
                  ∧ ∀ k, τ / (Fintype.card I : ℝ) ≤ xstar k)
              ∧ ((1 - τ) * (wmax / wmin
                    + (Fintype.card I : ℝ) * wmax ^ 2
                      / wmin ^ 2) < 1
                  → ∃! xstar, VotedOwnership.Simplex xstar
                      ∧ LeviesAndInheritance.levySuccessor
                            γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ xstar = xstar
                      ∧ Tendsto
                          (LeviesAndInheritance.levyPath γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ x0)
                          atTop (𝓝 xstar)))
      ∧ ∀ c : ℝ, 0 < c → (∀ k, par.βi k = c)
          → con.lo = 1 → 0 ≤ γ
          → ∀ t, EqualPatienceFrozen.sharePathOf par con γ
              x0 t = x0)
```

### 116. `formal/EnterpriseOwnership.lean:42` — `values_exist_unique`

- Verdict: unique
- Economy: EnterpriseOwnership
- Assumptions: named hypotheses: hC, hP, hy

```lean
theorem values_exist_unique {C : G → G → ℝ} (hC : ∀ g j, 0 ≤ C g j) (hP : Productive C)
    {y : G → ℝ} (hy : ∀ g, 0 ≤ y g) :
    ∃! V : G → ℝ, (∀ g, 0 ≤ V g) ∧ ∀ g, V g = mulVec C V g + y g
```

### 117. `formal/EqualPatienceN.lean:67` — `stationary_unique`

- Verdict: unique
- Economy: EqualPatienceN [Simplex, stationary]
- Assumptions: named hypotheses: hl1, hc, hs, hfix

```lean
theorem stationary_unique [Nonempty I] (γ lam c : ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hc : 0 < c) (s : I → ℝ) (hs : Simplex s) (hfix : jointStep γ lam (fun _ => c) s = s)
    (i : I) : s i = 1 / (Fintype.card I : ℝ)
```

### 118. `formal/EventEconomy.lean:67` — `institutional_and_network_bundle`

- Verdict: unique (bundle/unsure)
- Economy: EventEconomy
- Assumptions: named hypotheses: hs, h, hA, hP, hw, hl, hc

```lean
theorem institutional_and_network_bundle {adm upholds closed : ℕ → Prop} {s : St}
    (hs : Reach adm upholds closed s) (cs : List (Contract P K)) (h : List (Event K))
    {G : Type*} [Fintype G] [DecidableEq G] {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (payable cs h s.paid ≤ payable cs h s.fin ∧ payable cs h s.fin ≤ payable cs h s.recog ∧
      (∀ i ∈ s.recog, adm i) ∧ Disjoint s.rev s.recog) ∧
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j)
```

### 119. `formal/EventEconomy.lean:113` — `witness_institutional_and_network_bundle`

- Verdict: unique (witness, bundle/unsure)
- Economy: EventEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_institutional_and_network_bundle :
    ((payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ∧
      payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ∧
      (∀ i ∈ ({0} : Finset ℕ), (fun _ => True) i) ∧
      Disjoint (∅ : Finset ℕ) ({0} : Finset ℕ)) ∧
    ((∃! x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = mulVec (fun _ _ : Unit => (1 / 2 : ℝ)) x g +
          (fun _ : Unit => (1 : ℝ)) g) ∧
      ∃ p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
        ∀ j, p j = (1 + (0 : ℝ)) * vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j +
          1 * (fun _ : Unit => (1 : ℝ)) j)) ∧
    payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) = 1
```

### 120. `formal/FailureLoop.lean:58` — `fpath_exists_unique`

- Verdict: unique
- Economy: FailureLoop
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem fpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, FStep P F dS (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, FStep P F dS (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 121. `formal/FailureLoop.lean:128` — `fpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: FailureLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, FStep (fun _ => unitSetup) (fun _ _ => False) (fun _ _ => 1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, FStep (fun _ => unitSetup) (fun _ _ => False) (fun _ _ => 1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 122. `formal/FailureLoop.lean:148` — `fpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: FailureLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _s _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, FStep (fun _ => unitSetup) (fun _ _ => False) (fun _ _ => 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, FStep (fun _ => unitSetup) (fun _ _ => False) (fun _ _ => 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 123. `formal/FinalCapstone.lean:880` — `no_complete_economy_claim`

- Verdict: several or mixed (unsure)
- Economy: FinalCapstone [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem no_complete_economy_claim :
    (¬ ∃ T : ℕ, ∀ t ≥ T,
        InfiniteAmendmentCycles.cyclePath t
          = InfiniteAmendmentCycles.cyclePath T) ∧
      (¬ ∃! p : ℝ, 0 < p ∧
        CRRAMultiplicity.exhibitExcess p = 0) ∧
      ((∀ y : ℝ, 0 < y →
            FloorDesignCosts.utilWelfare y 1 ![0, 1]
              < FloorDesignCosts.utilWelfare y 1
                ![1 / 4, 3 / 4]) ∧
        FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
            (1 / 10) 1 ![0, 1]
          < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
              (1 / 10) 1 ![1 / 4, 3 / 4] ∧
        FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] 1 1
            ![1 / 4, 3 / 4]
          < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
              1 1 ![0, 1]) ∧
      ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK (1 / 3)
          (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6]
          x = x
```

### 124. `formal/FiniteHorizonComputeEquilibriumExistence.lean:752` — `existence_not_uniqueness`

- Verdict: several / not unique
- Economy: FiniteHorizonComputeEquilibriumExistence [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem existence_not_uniqueness
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) :
    (∀ (c cap : J → ℝ) (a : J → κ → ℝ) (X : κ → ℝ) (D : ℝ)
        (x : J → ℝ) {i j : J} {ε lamM : ℝ},
      i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lamM →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∀ (s s' : DynamicComputeEquilibriumState.DynamicState
          I P),
        DynamicComputeEquilibriumState.Step par s s' →
        ∃ x' : J → ℝ, x' ≠ x ∧
          CostBasedComputeDispatch.FeasibleDispatch cap a X D
            x' ∧
          CostBasedComputeDispatch.dispatchCost c x'
            = CostBasedComputeDispatch.dispatchCost c x ∧
          (∀ y, (∀ l, 0 ≤ y l ∧ y l ≤ cap l) →
            ∑ l, y l = D →
            CostBasedComputeDispatch.dispatchCost c x'
              ≤ CostBasedComputeDispatch.dispatchCost c y) ∧
          DynamicComputeEquilibriumState.Step par s s') ∧
    (∀ {ι' : Type*} [Fintype ι'] [DecidableEq ι']
        (X : ι' → ℝ) {M Q₀ : ℝ} {k₁ k₂ : ι'},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ →
      X k₂ = Q₀ → k₁ ≠ k₂ →
      let w₁ : ι' → ℝ := Function.update 0 k₁ (M / Q₀)
      let w₂ : ι' → ℝ := Function.update 0 k₂ (M / Q₀)
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₁ ∧
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₂ ∧
      w₁ ≠ w₂ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
          (fun k => t * w₁ k + (1 - t) * w₂ k))
```

### 125. `formal/FiniteToInfinite.lean:689` — `infinite_existence_uniqueness_scope`

- Verdict: unique
- Economy: FiniteToInfinite [Equilibrium]
- Assumptions: named hypotheses: hGood, hs0, hbK, hbKc; hypothesis bundles: ParamsValid

```lean
theorem infinite_existence_uniqueness_scope
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : GoodStates par menu b Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∃ inf : InfiniteEndogenousEquilibrium (P := P) par menu b,
      inf.state 0 = s0) ∧
    ∀ (rule : SelectionRule par b Good)
      (inf inf' : InfiniteEndogenousEquilibrium (P := P) par menu b),
      inf.state = canonicalState par b Good rule s0 →
      inf'.state = canonicalState par b Good rule s0 →
      ∀ t : ℕ, inf.state t = inf'.state t ∧
        projState (inf.state t) = projState (inf'.state t)
```

### 126. `formal/FisherPrices.lean:112` — `prices_unique`

- Verdict: unique
- Economy: FisherPrices
- Assumptions: named hypotheses: hM, hconc, hB, he, he'

```lean
theorem prices_unique (hM : CE M g) (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : q = q'
```

### 127. `formal/FisherPrices.lean:134` — `prices_unique_witness`

- Verdict: unique (witness)
- Economy: FisherPrices
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem prices_unique_witness : (fun _ : Fin 1 => (1 : ℝ)) = fun _ => 1
```

### 128. `formal/FisherPrices.lean:157` — `prices_unique_hM_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: FisherPrices
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem prices_unique_hM_drop_NEGATIVE :
    (∀ k : Fin 2, ConcaveOn ℝ (C (J := Fin 2)) ((fun (_ : Fin 2) (z : Fin 2 → ℝ) => min (z (0 : Fin 2)) (z (1 : Fin 2))) k)) ∧
    (∀ _k : Fin 2, 0 < (1 : ℝ)) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ => 1) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => min (z (0 : Fin 2)) (z (1 : Fin 2)))
      (fun _ _ => 1 / 2) (fun _ => 1) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ => 1) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => min (z (0 : Fin 2)) (z (1 : Fin 2)))
      (fun _ _ => 1 / 2) (![(1 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) ∧
    ¬ CE (ι := Fin 2) (J := Fin 2) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => min (z (0 : Fin 2)) (z (1 : Fin 2))) (fun (_ : Fin 2) (_ : Fin 2 → ℝ) (_ : Fin 2) => (0 : ℝ)) ∧
    (fun _ : Fin 2 => (1 : ℝ)) ≠ (![(1 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ)
```

### 129. `formal/FisherUnique.lean:207` — `prices_unique`

- Verdict: unique
- Economy: FisherUnique
- Assumptions: named hypotheses: _hv, hB, he, he'

```lean
theorem prices_unique {v : ι → J → ℝ} (_hv : ∀ k j, 0 ≤ v k j) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B (Lin v) x q) (he' : Eqm B (Lin v) x' q') : q = q'
```

### 130. `formal/ForeseenCycle.lean:116` — `wpath_exists_unique`

- Verdict: unique
- Economy: ForeseenCycle
- Assumptions: named hypotheses: hS0

```lean
theorem wpath_exists_unique [Nonempty Hh] {E : Economy Sx J Unit} (hτ : 0 < E.τ) {ς γ : Hh → ℝ}
    (hς : ∀ h, 0 ≤ ς h) (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ} (hS0 : Good S0) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, WStep E ς γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t, Good (S t)) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, WStep E ς γ (T t) (ω t) (T (t + 1))) → T = S
```

### 131. `formal/ForwardFormation.lean:340` — `forward_formation_unique`

- Verdict: unique
- Economy: ForwardFormation
- Assumptions: named hypotheses: h1, h2

```lean
theorem forward_formation_unique {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    {V : S → ℝ} {p q : ℝ} {a b : I → ℝ} (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C V q b) :
    p = q ∧ a = b
```

### 132. `formal/ForwardLoop.lean:56` — `dpath_exists_unique`

- Verdict: unique
- Economy: ForwardLoop
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem dpath_exists_unique [Nonempty Hh] {P : ℕ → (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
      (Pa 0 = p0 ∧ ∀ t, PStep (P t) d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, PStep (P t) d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 133. `formal/ForwardLoop.lean:123` — `dpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: ForwardLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem dpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, PStep ((fun _ _ => unitSetup) t) (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, PStep ((fun _ _ => unitSetup) t) (fun _ => 1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 134. `formal/ForwardLoop.lean:141` — `dpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ForwardLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem dpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, PStep ((fun _ _ => unitSetup) t) (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, PStep ((fun _ _ => unitSetup) t) (fun _ => 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 135. `formal/ForwardUnique.lean:31` — `fixed_unique_concave`

- Verdict: unique
- Economy: ForwardUnique [fixed]
- Assumptions: named hypotheses: hmono, hsub, hV, hW, hVf, hWf

```lean
theorem fixed_unique_concave [Nonempty S] {Φ : (S → ℝ) → (S → ℝ)}
    (hmono : ∀ V W : S → ℝ, V ≤ W → Φ V ≤ Φ W)
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ s, μ * Φ V s < Φ (μ • V) s)
    {V W : S → ℝ} (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s) (hVf : Φ V = V) (hWf : Φ W = W) : V = W
```

### 136. `formal/ForwardUnique.lean:59` — `fixed_unique_anti`

- Verdict: unique
- Economy: ForwardUnique [fixed]
- Assumptions: named hypotheses: hanti, hVf, hWf

```lean
theorem fixed_unique_anti [Subsingleton S] {Φ : (S → ℝ) → (S → ℝ)}
    (hanti : ∀ V W : S → ℝ, V ≤ W → Φ W ≤ Φ V) {V W : S → ℝ} (hVf : Φ V = V) (hWf : Φ W = W) : V = W
```

### 137. `formal/ForwardUnique.lean:110` — `fixed_unique_concave_witness`

- Verdict: unique (witness)
- Economy: ForwardUnique [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fixed_unique_concave_witness :
    ∀ V W : Bool → ℝ, (∀ s : Bool, 0 < V s) → (∀ s : Bool, 0 < W s) →
      (fun V : Bool → ℝ => fun s : Bool => (V s + 1) / 2) V = V →
      (fun V : Bool → ℝ => fun s : Bool => (V s + 1) / 2) W = W → V = W
```

### 138. `formal/ForwardUnique.lean:138` — `fixed_unique_concave_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ForwardUnique [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fixed_unique_concave_NEGATIVE :
    ¬ ∀ V W : Bool → ℝ, (∀ s : Bool, 0 < V s) → (∀ s : Bool, 0 < W s) →
      (fun V : Bool → ℝ => V) V = V → (fun V : Bool → ℝ => V) W = W → V = W
```

### 139. `formal/FrontierResults.lean:91` — `equilibrium_unique_of_warp`

- Verdict: unique
- Economy: Uniqueness [equilibrium]
- Assumptions: named hypotheses: hwarp, hp, hp'

```lean
theorem equilibrium_unique_of_warp
    (z : (S → ℝ) → (S → ℝ))
    (hwarp : ∀ q q' : S → ℝ,
      (∑ s, q s * z q' s) ≤ 0 → z q' ≠ z q → 0 < ∑ s, q' s * z q s)
    (p p' : S → ℝ) (hp : ∀ s, z p s = 0) (hp' : ∀ s, z p' s = 0) :
    z p = z p'
```

### 140. `formal/FullCycle.lean:301` — `fpath_exists_unique`

- Verdict: unique
- Economy: FullCycle
- Assumptions: named hypotheses: hS0

```lean
theorem fpath_exists_unique [Nonempty Hh] {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, FStep P (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, FStep P (T t) (ω t) (T (t + 1))) → T = S
```

### 141. `formal/FundamentalClaimValuation.lean:251` — `pricing_unique_patience`

- Verdict: unique
- Economy: FundamentalClaimValuation [Equilibrium]
- Assumptions: named hypotheses: hi, hj; hypothesis bundles: ParamsValid

```lean
theorem pricing_unique_patience
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) (j : I)
    (hi : FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par i)
      (TransversalityNoBubble.claimPrice par menu b eq)
      (TransversalityNoBubble.dividendOf par menu b eq))
    (hj : FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par j)
      (TransversalityNoBubble.claimPrice par menu b eq)
      (TransversalityNoBubble.dividendOf par menu b eq)) :
    par.βi i = par.βi j
```

### 142. `formal/FundedCycle.lean:375` — `gpath_exists_unique`

- Verdict: unique
- Economy: FundedCycle
- Assumptions: named hypotheses: hAv, hr, hp0; hypothesis bundles: FOk

```lean
theorem gpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (cert : FSt Hh J → Ξ → Sx → Prop)
    {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, FOk (path Av P r cert p0 ξ σ t)) ∧
    (∀ t, GStep Av P r cert (path Av P r cert p0 ξ σ t) (ξ t) (σ t) (path Av P r cert p0 ξ σ (t + 1))) ∧
    ∀ Qa : ℕ → FSt Hh J, Qa 0 = p0 → (∀ t, GStep Av P r cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = path Av P r cert p0 ξ σ
```

### 143. `formal/GateNegativeAtlasUpdate.lean:88` — `negative_atlas_update`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: GateNegativeAtlasUpdate [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_atlas_update :
    (∀ (γ : ℕ → ℝ), (∀ t, 0 ≤ γ t) → ∀ n x0 : ℝ, x0 ≠ 1 / n →
      ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))) ∧
    (∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2)) ∧
    (∀ (m : EndogenousPriceDiscovery.PriceMarket),
      0 < m.demandSlope → 0 < m.supplySlope →
      ∀ p : ℝ, p ≠ EndogenousPriceDiscovery.clearingPrice m →
      (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
        EndogenousPriceDiscovery.nextPrice m p
          ≠ EndogenousPriceDiscovery.clearingPrice m) ∧
      (m.adjustmentSpeed = 0 →
        EndogenousPriceDiscovery.nextPrice m p = p ∧
          EndogenousPriceDiscovery.excess m p ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice { m with
          demandIntercept := m.demandIntercept
            + (m.demandSlope + m.supplySlope) }
        = EndogenousPriceDiscovery.clearingPrice m + 1) ∧
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption) ∧
    (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
```

### 144. `formal/GateNegativeAtlasUpdate.lean:175` — `headline_witness`

- Verdict: several or mixed (unsure) (witness, bundle/unsure)
- Economy: GateNegativeAtlasUpdate [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_witness :
    (∀ (γ : ℕ → ℝ), (∀ t, 0 ≤ γ t) → ∀ n x0 : ℝ, x0 ≠ 1 / n →
      ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))) ∧
    (∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2)) ∧
    (∀ (m : EndogenousPriceDiscovery.PriceMarket),
      0 < m.demandSlope → 0 < m.supplySlope →
      ∀ p : ℝ, p ≠ EndogenousPriceDiscovery.clearingPrice m →
      (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
        EndogenousPriceDiscovery.nextPrice m p
          ≠ EndogenousPriceDiscovery.clearingPrice m) ∧
      (m.adjustmentSpeed = 0 →
        EndogenousPriceDiscovery.nextPrice m p = p ∧
          EndogenousPriceDiscovery.excess m p ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice { m with
          demandIntercept := m.demandIntercept
            + (m.demandSlope + m.supplySlope) }
        = EndogenousPriceDiscovery.clearingPrice m + 1) ∧
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption) ∧
    (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0) := negative_atlas_update

/-- **Strict witness.** Atlas legs at concrete values: unit
issuance from `0` against equal share `1/2`, the constant-share
leg at unit values with distinct ratios `1` and `1/2`, witness
market at price `0`, exhibit dominance and non-selection. -/
theorem concrete_atlas_witness :
    (¬ Tendsto (ShareConvergence.path (fun _ => 1) 1 2 0)
        atTop (𝓝 (1 / 2))) ∧
    ¬ ((1 / 4 : ℝ) * 1 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 1) * 1 ∧
        (1 / 4 : ℝ) * 2 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 2) * 1) ∧
    ((EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          * (EndogenousPriceDiscovery.witnessMarket.demandSlope
            + EndogenousPriceDiscovery.witnessMarket.supplySlope)
        = 2 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0
          ≠ EndogenousPriceDiscovery.clearingPrice
            EndogenousPriceDiscovery.witnessMarket) ∧
      (EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          = 0 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0 = 0 ∧
          EndogenousPriceDiscovery.excess
            EndogenousPriceDiscovery.witnessMarket 0 ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice
          { EndogenousPriceDiscovery.witnessMarket with
            demandIntercept
```

### 145. `formal/GeneralGovernance.lean:107` — `equilibrium_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: GeneralGovernance [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_not_unique_NEGATIVE :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1)
```

### 146. `formal/GeneralPriceSystem.lean:87` — `general_price_unique_PARTIAL`

- Verdict: unique
- Economy: GeneralPriceSystem
- Assumptions: named hypotheses: hA, hK, hL, huc, h, h'

```lean
theorem general_price_unique_PARTIAL {κ J : Type*} [Fintype κ]
    [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x)
    (h' : FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
      invG' Mh' x') :
    p = p' ∧ C = C' ∧ Mh = Mh'
```

### 147. `formal/GeneralProductionEquilibrium.lean:318` — `existence_and_uniqueness`

- Verdict: unique
- Economy: GeneralProductionEquilibrium [Equilibrium]
- Assumptions: named hypotheses: hpbar, hcont, hlo, hhi, hb, hmono

```lean
theorem existence_and_uniqueness {e : EquilibriumEconomy}
    {supply : ℝ → ℝ} {pbar : ℝ} (hpbar : 0 ≤ pbar)
    (hcont : ContinuousOn supply (Set.Icc 0 pbar))
    (hlo : 0 ≤ excess e supply 0)
    (hhi : excess e supply pbar ≤ 0)
    (hb : 0 < e.b) (hmono : Monotone supply) :
    (∃ p : ℝ, p ∈ Set.Icc 0 pbar ∧ demand e p = supply p) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, demand e p₁ = supply p₁ →
      demand e p₂ = supply p₂ → p₁ = p₂)
```

### 148. `formal/GeneralProductionEquilibrium.lean:768` — `flat_demand_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: GeneralProductionEquilibrium [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem flat_demand_not_unique_NEGATIVE :
    (∀ e : EquilibriumEconomy, e.b = 0 →
      ∀ p₁ : ℝ, ∀ p₂ : ℝ, demand e p₁ = demand e p₂) ∧
    (∀ p : ℝ, (fun _ : ℝ => (5 : ℝ)) p
      = (fun _ : ℝ => (5 : ℝ)) p) ∧
    (1 : ℝ) ≠ 2
```

### 149. `formal/GovernanceBallotEquilibrium.lean:130` — `ballot_equilibrium_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: GovernanceBallotEquilibrium [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ballot_equilibrium_not_unique_NEGATIVE :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      eq₀.p ≠ eq₁.p
```

### 150. `formal/HawkinsSimon.lean:152` — `price_unique`

- Verdict: unique
- Economy: HawkinsSimon
- Assumptions: named hypotheses: hA, hv

```lean
theorem price_unique {A : Matrix n n ℝ} (hA : Productive A) {v : n → ℝ}
    (hv : ∀ j, 0 ≤ v j) : ∃! p : n → ℝ, (∀ j, 0 ≤ p j) ∧ p = p ᵥ* A + v
```

### 151. `formal/HawkinsSimon.lean:178` — `productive_witness_composition`

- Verdict: unique (witness, bundle/unsure)
- Economy: HawkinsSimon
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem productive_witness_composition :
    Productive (fun _ _ : Unit => (1 / 2 : ℝ)) ∧
    (∃! x : Unit → ℝ, (∀ i, 0 ≤ x i) ∧
      x = (fun _ _ : Unit => (1 / 2 : ℝ)) *ᵥ x + (fun _ => 1)) ∧
    (∃! p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
      p = p ᵥ* (fun _ _ : Unit => (1 / 2 : ℝ)) + (fun _ => 1))
```

### 152. `formal/HeterogeneousCRRA.lean:47` — `hetero_unique`

- Verdict: unique
- Economy: HeterogeneousCRRA [MultiJoint]
- Assumptions: named hypotheses: hK, hW, ha, h1, h2

```lean
theorem hetero_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : Hh → ℝ} {a : Hh → J → ℝ} (hW : ∀ h, 0 ≤ W h) (hσ : ∀ h, 1 ≤ σ h)
    (ha : ∀ h k, 0 < a h k) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (aggDemand W σ a) q) (h2 : MultiJoint θ K (aggDemand W σ a) q') :
    q = q'
```

### 153. `formal/HeterogeneousCRRA.lean:210` — `crra_hetero_unique`

- Verdict: unique
- Economy: HeterogeneousCRRA [MultiJoint]
- Assumptions: named hypotheses: hK, hS, hpb, hx, h1, h2

```lean
theorem crra_hetero_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h) (hγ : ∀ h, 0 < γ h)
    (hγ1 : ∀ h, γ h ≤ 1) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (crraDemand S γ pb x) q) (h2 : MultiJoint θ K (crraDemand S γ pb x) q') :
    q = q'
```

### 154. `formal/HeterogeneousIssuance.lean:61` — `clearing_unique`

- Verdict: unique
- Economy: HeterogeneousIssuance [clearing]
- Assumptions: named hypotheses: hb1, h

```lean
theorem clearing_unique (b Q D : ℝ) (hb1 : b < 1) (h : b * (Q + D) = Q) :
    Q = b * D / (1 - b)
```

### 155. `formal/IncompleteMarketsComputeGE.lean:192` — `state_prices_exist_not_unique`

- Verdict: several / not unique
- Economy: IncompleteMarketsComputeGE
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem state_prices_exist_not_unique (ψ : S → ℝ) (d : J → S → ℝ)
    (θh : J → ℝ) :
    (∀ j, IncompleteNegishi.qp ψ d j = ∑ s, ψ s * d j s) ∧
    IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) θh
      = ∑ s, ψ s * IncompleteNegishi.pay d θh s ∧
    (∀ s, 0 < (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    StateContingentComputeClaims.priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun _ => (1 : ℝ) : StateContingentComputeClaims.Claim (Fin 2)) = 1 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun _ => (1 : ℝ) : StateContingentComputeClaims.Claim (Fin 2)) = 1 ∧
    StateContingentComputeClaims.priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 2 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 4
```

### 156. `formal/InstalledCapital.lean:135` — `lpath_exists_unique`

- Verdict: unique
- Economy: InstalledCapital
- Assumptions: named hypotheses: hd1, hinj, hp0

```lean
theorem lpath_exists_unique [Nonempty Hh] {E : (J → ℝ) → Economy Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    (hinj : ∀ X, ∀ z w : J → ℝ, (∀ s, W (E X).R z s = W (E X).R w s) → z = w)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ P : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (P 0 = p0 ∧ ∀ t, LStep E d (P t) (ω t) (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Q 0 = p0 ∧ ∀ t, LStep E d (Q t) (ω t) (Q (t + 1))) → Q = P
```

### 157. `formal/InstalledCapital.lean:231` — `lpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: InstalledCapital
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem lpath_exists_unique_witness :
    ∃ P : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (P 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, LStep (fun _ => unitEconomy) (fun _ => 1 / 2) (P t) 0 (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Q 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, LStep (fun _ => unitEconomy) (fun _ => 1 / 2) (Q t) 0 (Q (t + 1))) →
        Q = P
```

### 158. `formal/InstalledCapital.lean:249` — `lpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: InstalledCapital
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem lpath_exists_unique_hd1_drop_NEGATIVE :
    (∀ X : Fin 1 → ℝ, ∀ z w : Fin 1 → ℝ,
      (∀ s, W ((fun _ => unitEconomy) X).R z s =
        W ((fun _ => unitEconomy) X).R w s) → z = w) ∧
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ P : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (P 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, LStep (fun _ => unitEconomy) (fun _ => 2) (P t) 0 (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Q 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, LStep (fun _ => unitEconomy) (fun _ => 2) (Q t) 0 (Q (t + 1))) →
        Q = P
```

### 159. `formal/InstalledVote.lean:233` — `vpath_exists_unique`

- Verdict: unique
- Economy: InstalledVote
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem vpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) {p0 : (Hh → ℝ) × (Hh → J → ℝ)}
    (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j) (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, VStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, VStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 160. `formal/InstalledVote.lean:268` — `vpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: InstalledVote
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem vpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, VStep (fun _ => unitSetup) (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, VStep (fun _ => unitSetup) (fun _ => 1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 161. `formal/InstalledVote.lean:286` — `vpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: InstalledVote
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem vpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, VStep (fun _ => unitSetup) (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, VStep (fun _ => unitSetup) (fun _ => 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 162. `formal/IntegratedNetwork.lean:51` — `network_equilibrium`

- Verdict: unique
- Economy: IntegratedNetwork [equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc

```lean
theorem network_equilibrium {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
    ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j
```

### 163. `formal/IntegratedNetwork.lean:73` — `no_double_count_1075`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias no_double_count_1075 := EnterpriseOwnership.no_double_count
alias resilience_1078 := NetworkResilience.output_mono_demand
alias stationary_878 := StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 164. `formal/IntegratedNetwork.lean:74` — `resilience_1078`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias resilience_1078 := NetworkResilience.output_mono_demand
alias stationary_878 := StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 165. `formal/IntegratedNetwork.lean:75` — `stationary_878`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias stationary_878 := StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 166. `formal/IntegratedNetwork.lean:76` — `balanced_growth_879`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 167. `formal/IntegratedNetwork.lean:77` — `growing_funded_880`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 168. `formal/IntegratedNetwork.lean:78` — `energy_fund_817`

- Verdict: unique (alias)
- Economy: IntegratedNetwork [stationary, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 169. `formal/IntegratedNetwork.lean:89` — `network_equilibrium_composition`

- Verdict: unique (bundle/unsure)
- Economy: IntegratedNetwork [equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hc, hV

```lean
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g
```

### 170. `formal/IntegratedNetwork.lean:104` — `network_equilibrium_composition_witness`

- Verdict: unique (witness, bundle/unsure)
- Economy: IntegratedNetwork [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem network_equilibrium_composition_witness :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (0 : ℝ) ≤ 0 ∧
    Productive (fun j g : Fin 1 => (1 + (0 : ℝ)) * (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    (0 : ℝ) ≤ 1 ∧
    (∀ j : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) j) ∧
    (∀ g : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (2 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (2 : ℝ)) g + (fun _ => (1 : ℝ)) g) ∧
    (((∃! x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = mulVec (fun _ _ => (1 / 2 : ℝ)) x g + (fun _ => (1 : ℝ)) g) ∧
      ∃ p : Fin 1 → ℝ, (∀ j, 0 ≤ p j) ∧
        ∀ j, p j = (1 + (0 : ℝ)) * vecMul p (fun _ _ => (1 / 2 : ℝ)) j +
          1 * (fun _ => (1 : ℝ)) j) ∧
    ∑ j : Fin 1, EnterpriseOwnership.outside (fun _ _ => (1 / 2 : ℝ)) j *
        (fun _ => (2 : ℝ)) j = ∑ g : Fin 1, (fun _ => (1 : ℝ)) g)
```

### 171. `formal/IntegratedStability.lean:495` — `lambda_one_not_unique`

- Verdict: several / not unique
- Economy: IntegratedStability [Simplex]
- Assumptions: named hypotheses: hc, hy

```lean
theorem lambda_one_not_unique {c : ℝ} (hc : 0 < (c : ℝ)) (hδ : 0 < δ) (hδ1 : δ < 1)
    (S : IsStationary μ m φ (fun _ => c) A α s δ 1 K L w r γ ℓ x) {y : I → ℝ}
    (hy : Simplex y) : IsStationary μ m φ (fun _ => c) A α s δ 1 K L w r γ ℓ y
```

### 172. `formal/IntegratedStationary.lean:212` — `exists_unique`

- Verdict: unique
- Economy: IntegratedStationary
- Assumptions: named hypotheses: hs, hl0, hl1

```lean
theorem exists_unique [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x →
      IsStationary μ m φ κ A α s δ lam K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 173. `formal/IntegratedStationary.lean:321` — `witness_exists_unique`

- Verdict: unique (witness)
- Economy: IntegratedStationary
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_exists_unique :
    (∃ K L w r γ : ℝ, ∃ ℓ x : Fin 1 → ℝ,
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) (1 / 2)
        (1 / 2) (1 / 2) K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : Fin 1 → ℝ,
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) (1 / 2)
          (1 / 2) (1 / 2) K L w r γ ℓ x →
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) (1 / 2)
          (1 / 2) (1 / 2) K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 174. `formal/IntegratedStationary.lean:349` — `exists_unique_NEGATIVE_dropping_hs`

- Verdict: unique (NEGATIVE)
- Economy: IntegratedStationary
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_NEGATIVE_dropping_hs :
    ¬ ((∃ K L w r γ : ℝ, ∃ ℓ x : Fin 1 → ℝ,
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) 0
        (1 / 2) (1 / 2) K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : Fin 1 → ℝ,
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) 0
          (1 / 2) (1 / 2) K L w r γ ℓ x →
      IsStationary (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) 0
          (1 / 2) (1 / 2) K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x')
```

### 175. `formal/InvariantLaws.lean:63` — `share_law_unique_614`

- Verdict: several or mixed (unsure) (alias)
- Economy: InvariantLaws [stationary]
- Assumptions: named hypotheses: hb, hx1, h

```lean
alias share_law_unique_614 := StationaryUnique.unique
/-- Stage 615: convergence in law from every start. -/
alias share_law_converge_615 := ShareLawConvergence.converge
/-- Stage 638: dependent ergodic returns, one type takes all without contributions. -/
alias ergodic_share_638 := ErgodicShares.share_one_ae

/-- Composition (fix-brief alias round, PARTIAL integration): `two_state_law`
composed with Stage 613's `stationary` (`share_law_613`), applied in the proof,
not merely cited. `share_law_unique_614`, `share_law_converge_615` and
`ergodic_share_638` remain aliases not used in proofs; uniqueness and rates of
convergence for general kernels remain OPEN here (existence is Stage 1110). -/
theorem two_state_share_composition {H A : Type*} [Fintype H] [Nonempty H]
    [MeasurableSpace A] (ν : MeasureTheory.Measure A)
    [MeasureTheory.IsProbabilityMeasure ν] {g e : A → H → ℝ} {G ε D : ℝ}
    (hb : StationaryShares.Bounds g e G ε D) [Nonempty A]
    (hΦ : Measurable (StationaryLaw.Φ g e)) {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) {p q : ℝ} (h : 0 < p + q) :
    ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀) =
      (ν.prod ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀))).map (StationaryLaw.Φ g e)) ∧
      Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)]
```

### 176. `formal/InvestmentGrowth.lean:151` — `gpath_exists_unique`

- Verdict: unique
- Economy: InvestmentGrowth
- Assumptions: named hypotheses: hS0

```lean
theorem gpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, GStep E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, GStep E (T t) (ω t) (T (t + 1))) → T = S
```

### 177. `formal/IssuanceFloorFixedPoint.lean:208` — `unique_stationary_iff`

- Verdict: unique
- Economy: IssuanceFloorFixedPoint [Simplex, stationary]
- Assumptions: named hypotheses: hl0, hl1, hkl

```lean
theorem unique_stationary_iff [DecidableEq I]
    (γ lam : ℝ) (β : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ i, 0 < β i)
    (k l : I) (hkl : k ≠ l) :
    (∃! x : I → ℝ, VotedOwnership.Simplex x ∧
        ConstrainedShares.stepK γ lam β x = x) ↔
      0 < γ ∧ lam < 1
```

### 178. `formal/JointComputeFactorChoice.lean:80` — `joint_unique`

- Verdict: unique
- Economy: JointComputeFactorChoice
- Assumptions: named hypotheses: hq, hc, hF, hQD, heq

```lean
theorem joint_unique (hq : ∀ k, 0 < q k) (hc : unitCost q a < p)
    (hF : Feasible a Q X) (hQD : Q ≤ D)
    (heq : profit p q Q X = profit p q D (fun k => a k * D)) :
    Q = D ∧ ∀ k, X k = a k * D
```

### 179. `formal/JointEquilibriumMultiplicityNegative.lean:92` — `joint_multiplicity_negative`

- Verdict: several / not unique (NEGATIVE)
- Economy: JointEquilibriumMultiplicityNegative [IsEq, Equilibrium]
- Assumptions: named hypotheses: hcost, hlone, hfull

```lean
theorem joint_multiplicity_negative {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    (OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply (OwnershipMultiplicity.prices 0)
        (OwnershipMultiplicity.current 0)
        (OwnershipMultiplicity.holdings 0) ∧
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply (OwnershipMultiplicity.prices 1)
        (OwnershipMultiplicity.current 1)
        (OwnershipMultiplicity.holdings 1) ∧
      OwnershipMultiplicity.prices 0 ≠ OwnershipMultiplicity.prices 1 ∧
      OwnershipMultiplicity.holdings 0
        ≠ OwnershipMultiplicity.holdings 1) ∧
    (CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => true) ∧
      (∀ i : I, CoordinationLockIn.payoff vA exitCost vB
          (fun _ => false) i
        < CoordinationLockIn.payoff vA exitCost vB (fun _ => true) i)) ∧
    (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      CRRAMultiplicity.exhibitExcess p₁ = 0 ∧
      CRRAMultiplicity.exhibitExcess p₂ = 0 ∧
      CRRAMultiplicity.goodsExcess p₁ = p₁ / 2 ∧
      0 < CRRAMultiplicity.goodsExcess p₁ ∧
      CRRAMultiplicity.goodsExcess p₂ = p₂ / 2 ∧
      0 < CRRAMultiplicity.goodsExcess p₂) ∧
    (1 : Fin 2) ∉ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
      OwnershipMultiplicity.prices (OwnershipMultiplicity.prices 0)
```

### 180. `formal/JointEquilibriumMultiplicityNegative.lean:144` — `uniqueness_and_canonical_selection_false_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: JointEquilibriumMultiplicityNegative [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem uniqueness_and_canonical_selection_false_NEGATIVE :
    (¬ ∀ (q r c d : Fin 2 → ℝ) (a b : Fin 2 → Fin 2 → ℝ),
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply q c a →
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply r d b → q = r) ∧
    ¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0
```

### 181. `formal/JointEquilibriumUniquenessConditions.lean:85` — `joint_uniqueness_conditions_supplied_bundle`

- Verdict: unique (bundle/unsure)
- Economy: JointEquilibriumUniquenessConditions [IsEq]
- Assumptions: named hypotheses: hA, hk, hR, hL, hbL, hbLU, hb, hx0, hspread, he, he', hQ, hQ', hv, hq0, hq1, hd, hstep

```lean
theorem joint_uniqueness_conditions_supplied_bundle {H : Type*} [Fintype H] [Nonempty H]
    (α A β δ φ Lw k L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hk : 0 < k)
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (σ c γp bL bU : ℝ) (b x0 : H → ℝ) (hγp : 1 < γp) (hbL : 0 < bL)
    (hbLU : bL ≤ bU) (hb : ∀ h, bL ≤ b h ∧ b h ≤ bU)
    (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (hspread : (γp - 1) * (1 - Real.sqrt ((bL / bU) ^ N))
      < 1 + Real.sqrt ((bL / bU) ^ N))
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : PathUniquenessNoIssuance.IsEqN 0 σ c γp b x0 N x Q)
    (he' : PathUniquenessNoIssuance.IsEqN 0 σ c γp b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t)
    (v d : ℕ → ℝ) (q : ℝ) (hv : ∀ n, 0 ≤ v n) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hd : Filter.Tendsto d Filter.atTop (nhds 0))
    (hstep : ∀ n, v (n + 1) ≤ q * v n + d n) :
    (k = DepreciationGolden.kstar_d α A β δ ∧
      L = HolderFixedPoint.Lstar
        (WageGrant.wage α A (DepreciationGolden.kstar_d α A β δ))
        ((DepreciationGolden.rgross α A δ
          (DepreciationGolden.kstar_d α A β δ) - 1)
          * DepreciationGolden.kstar_d α A β δ) φ Lw) ∧
    ((∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t) ∧
    Filter.Tendsto v Filter.atTop (nhds 0)
```

### 182. `formal/JointEquilibriumUniquenessConditions.lean:121` — `equal_fractions_full_sale_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: JointEquilibriumUniquenessConditions [Simplex]
- Assumptions: named hypotheses: hc, hy, hz, hyz

```lean
theorem equal_fractions_full_sale_not_unique_NEGATIVE {I : Type*}
    [Fintype I] (γ' c : ℝ) (hγ' : 0 ≤ γ') (hc : 0 < c)
    (y z : I → ℝ) (hy : VotedOwnership.Simplex y)
    (hz : VotedOwnership.Simplex z) (hyz : y ≠ z) :
    ConstrainedShares.stepK γ' 1 (fun _ => c) y = y ∧
    ConstrainedShares.stepK γ' 1 (fun _ => c) z = z ∧ y ≠ z
```

### 183. `formal/JointGoodsLabourComputeClearing.lean:261` — `price_unique_slack`

- Verdict: unique
- Economy: JointGoodsLabourComputeClearing
- Assumptions: named hypotheses: h

```lean
theorem price_unique_slack (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ)
    (h : JointClearing A α γ K L C w r p cons invG Mh q a) :
    p = unitCost q a
```

### 184. `formal/JointLoop.lean:119` — `jpath_exists_unique`

- Verdict: unique
- Economy: JointLoop
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem jpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, JStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, JStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 185. `formal/JointLoop.lean:228` — `jpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: JointLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem jpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, JStep (fun _ => unitSetup) (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, JStep (fun _ => unitSetup) (fun _ => 1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 186. `formal/JointLoop.lean:246` — `jpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: JointLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem jpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, JStep (fun _ => unitSetup) (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, JStep (fun _ => unitSetup) (fun _ => 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 187. `formal/JointMarketOwnershipBalance1810.lean:127` — `claimPrice_unique_of_clearing`

- Verdict: unique
- Economy: JointMarketOwnershipBalance1810 [clearing]
- Assumptions: named hypotheses: hI, hq; hypothesis bundles: DatedPrimitives

```lean
theorem claimPrice_unique_of_clearing
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    {q : ℝ} (hI : investment par t z ≠ 0)
    (hq : q * investment par t z
      = aggregateSaving par t z) :
    q = claimPrice par t z
```

### 188. `formal/LabourConverge.lean:151` — `fixed_unique`

- Verdict: unique
- Economy: LabourConverge [fixed]
- Assumptions: named hypotheses: hs

```lean
theorem fixed_unique (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {K₁ K₂ : ℝ}
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (e₁ : next μ m φ A α s δ K₁ = K₁)
    (e₂ : next μ m φ A α s δ K₂ = K₂) : K₁ = K₂
```

### 189. `formal/LabourEquilibrium.lean:92` — `equilibrium_unique`

- Verdict: unique
- Economy: LabourEquilibrium [equilibrium]
- Assumptions: named hypotheses: hm, hA, hK

```lean
theorem equilibrium_unique (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (e₁ : L₁ = Lsup μ m φ (wage A α K L₁)) (e₂ : L₂ = Lsup μ m φ (wage A α K L₂)) :
    L₁ = L₂
```

### 190. `formal/LabourEquilibrium.lean:112` — `exists_unique_equilibrium`

- Verdict: unique
- Economy: LabourEquilibrium [equilibrium]
- Assumptions: named hypotheses: hm, hA, hK, hm0

```lean
theorem exists_unique_equilibrium (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (i0 : I) (hm0 : m i0 = 0) (hμ0 : 0 < μ i0) :
    ∃! L, 0 < L ∧ L = Lsup μ m φ (wage A α K L)
```

### 191. `formal/LabourEquilibrium.lean:126` — `exists_unique_equilibrium_witness`

- Verdict: unique (witness)
- Economy: LabourEquilibrium [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_equilibrium_witness :
    ∃! L : ℝ, 0 < L ∧
      L = Lsup (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (wage 2 (1 / 2) 1 L)
```

### 192. `formal/LabourEquilibrium.lean:144` — `exists_unique_equilibrium_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: LabourEquilibrium [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_equilibrium_NEGATIVE :
    ¬ ∃! L : ℝ, 0 < L ∧
      L = Lsup (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (wage 2 (1 / 2) 1 L)
```

### 193. `formal/LabourSearchAndMatching.lean:1138` — `cited_labour_legs_beside_headline`

- Verdict: unique (bundle/unsure)
- Economy: LabourSearchAndMatching
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cited_labour_legs_beside_headline :
    (∀ {I : Type*} [Fintype I] (μ : I → ℝ) (m : I → ℝ)
        (φ : I → ℝ) (A : ℝ) (α : ℝ) (K : ℝ),
      (∀ i : I, 0 ≤ μ i) → (∀ i : I, 0 ≤ m i) →
      (∀ i : I, 0 < φ i) → 0 < α → α < 1 → 0 < A →
      0 < K → ∀ i0 : I, m i0 = 0 → 0 < μ i0 →
      ∃! L : ℝ, 0 < L ∧ L = LabourAggregate.Lsup μ m φ
        (FactorPrices.wage A α K L)) ∧
    (∀ {w : ℝ} {m : ℝ} {φ : ℝ},
      0 < w → 0 ≤ m → 0 < φ → φ * m ≤ w →
      (0 ≤ LabourChoice.lstar w m φ ∧
        LabourChoice.lstar w m φ < 1) ∧
      ∀ ℓ : ℝ, ℓ < 1 → 0 < m + w * ℓ →
        LabourChoice.util w m φ ℓ
          ≤ LabourChoice.util w m φ
              (LabourChoice.lstar w m φ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E]
        [NormedSpace ℝ E] (K : Set E),
      IsCompact K → K.Nonempty →
      ∀ f : E → ℝ, ContinuousOn f K →
        StrictConcaveOn ℝ K f →
        ∃! x : E, x ∈ K ∧ ∀ y : E, y ∈ K → f y ≤ f x) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R)
```

### 194. `formal/LemonsActive.lean:168` — `resale_path`

- Verdict: unique
- Economy: LemonsActive [IsEq]
- Assumptions: named hypotheses: hU, hw, hv, hg, hgf

```lean
theorem resale_path (U : ℕ → Finset ι) (hU : ∀ t, (U t).Nonempty) (w v : ℕ → ι → ℝ)
    (hw : ∀ t, ∀ k ∈ U t, 0 < w t k) (hv : ∀ t, ∀ k ∈ U t, 0 < v t k) (f g : ℕ → ℝ)
    (hg : ∀ t, 0 < g t) (hgf : ∀ t, 1 < g t * (1 - f t)) :
    ∃! P : ℕ → ℝ, ∀ t, IsEq (U t) (w t) (v t) (f t) (g t) (P t) ∧
      ∀ p', IsEq (U t) (w t) (v t) (f t) (g t) p' → p' ≤ P t
```

### 195. `formal/LeviesAndInheritance.lean:459` — `levy_interior_limit`

- Verdict: unique
- Economy: LeviesAndInheritance [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hwmin, hwmax, hwminpos, hx0

```lean
theorem levy_interior_limit {γi lam τ : ℝ} {w x0 : I → ℝ}
    {wmin wmax : ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin) (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, VotedOwnership.Simplex (levyPath γi lam w τ x0 t))
      ∧ (∀ t i, τ / (Fintype.card I : ℝ)
          ≤ levyPath γi lam w τ x0 (t + 1) i)
      ∧ (∃ xstar, VotedOwnership.Simplex xstar
          ∧ levySuccessor γi lam w τ xstar = xstar
          ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i)
      ∧ ((1 - τ) * (wmax / wmin
            + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) < 1
          → ∃! xstar, VotedOwnership.Simplex xstar
              ∧ levySuccessor γi lam w τ xstar = xstar
              ∧ Tendsto (levyPath γi lam w τ x0) atTop
                  (𝓝 xstar))
```

### 196. `formal/LeviesAndInheritance.lean:1033` — `levy_interior_limit_witness`

- Verdict: unique (witness)
- Economy: LeviesAndInheritance [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem levy_interior_limit_witness :
    (∀ t, VotedOwnership.Simplex
      (levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) ![0, 1] t))
    ∧ (∀ t i, (9 / 10) / (Fintype.card (Fin 2) : ℝ)
        ≤ levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) ![0, 1]
          (t + 1) i)
    ∧ (∃ xstar, VotedOwnership.Simplex xstar
        ∧ levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) xstar
            = xstar
        ∧ ∀ i, (9 / 10) / (Fintype.card (Fin 2) : ℝ) ≤ xstar i)
    ∧ (1 - 9 / 10 : ℝ)
        * ((5 / 6) / (1 / 2)
          + (Fintype.card (Fin 2) : ℝ) * (5 / 6) ^ 2
            / (1 / 2) ^ 2) < 1
    ∧ (∃! xstar, VotedOwnership.Simplex xstar
        ∧ levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) xstar
            = xstar
        ∧ Tendsto (levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10)
            ![0, 1]) atTop (𝓝 xstar))
```

### 197. `formal/LogUniqueness.lean:47` — `multi_log_unique`

- Verdict: unique
- Economy: LogUniqueness [MultiJoint]
- Assumptions: named hypotheses: hK, h, h'

```lean
theorem multi_log_unique {J : Type*} [Fintype J] (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {q q' : J → ℝ} (h : MultiJoint θ K (logDemand A) q)
    (h' : MultiJoint θ K (logDemand A) q') : q = q'
```

### 198. `formal/LogUniqueness.lean:65` — `secondary_log_unique`

- Verdict: unique
- Economy: LogUniqueness
- Assumptions: named hypotheses: hK, hR, h, h'

```lean
theorem secondary_log_unique (H : Households I) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 < K)
    (hR : 0 < ∑ i, (1 - H.β i) * H.a i) {qn qo qn' qo' : ℝ}
    (h : SecJoint H θ K qn qo) (h' : SecJoint H θ K qn' qo') : qo = qo' ∧ qn = qn'
```

### 199. `formal/LogUniqueness.lean:84` — `witness_multi_log_unique`

- Verdict: unique (witness)
- Economy: LogUniqueness [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_multi_log_unique :
    (∀ q : Fin 2 → ℝ, MultiJoint (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (10 : ℝ)) (logDemand (fun _ : Fin 2 => (1 : ℝ))) q →
      q = fun _ : Fin 2 => (1 : ℝ)) ∧
    (∀ qn qo : ℝ, SecJoint exH (3 / 4) 10 qn qo → qo = 2 / 3 ∧ qn = 4 / 3)
```

### 200. `formal/LongRunOwnership.lean:495` — `stationary_unique`

- Verdict: unique
- Economy: LongRunOwnership [stationary]
- Assumptions: named hypotheses: hg, hc0, hs, hx, hy, hxs, hys, hfx, hfy

```lean
theorem stationary_unique [Nonempty H] (g σ c : ℝ) (s x y : H → ℝ) (hg : 0 < g) (hσ : 0 < σ)
    (hc0 : 0 < c) (hs : ∀ h, 0 < s h) (hx : ∀ h, 0 < x h) (hy : ∀ h, 0 < y h)
    (hxs : ∑ h, x h = 1) (hys : ∑ h, y h = 1)
    (hfx : ∀ h, step g σ c Finset.univ s x h = x h)
    (hfy : ∀ h, step g σ c Finset.univ s y h = y h) : x = y
```

### 201. `formal/LucasCRRA.lean:191` — `price_unique`

- Verdict: unique
- Economy: LucasCRRA
- Assumptions: named hypotheses: hY, hw, hP

```lean
theorem price_unique (π : S → S → ℝ) (Y w P : S → ℝ) (p β : ℝ) (hY : ∀ s, 0 < Y s)
    (hπ : ∀ s s', 0 ≤ π s s') (hπ1 : ∀ s, ∑ s', π s s' = 1) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hw : ∀ s, w s = Y s ^ p + β * ∑ s', π s s' * w s')
    (hP : ∀ s, Y s ^ (p - 1) * P s = β * ∑ s', π s s' * (Y s' ^ (p - 1) * (Y s' + P s'))) :
    ∀ s, P s = price Y w p s
```

### 202. `formal/MainExistence.lean:73` — `exists_unique`

- Verdict: unique
- Economy: MainExistence [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 203. `formal/ManySaverConverge.lean:97` — `converges_unique`

- Verdict: unique
- Economy: ManySaverConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem converges_unique (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i, Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i))
```

### 204. `formal/ManySaverConverge.lean:105` — `three_converges`

- Verdict: unique
- Economy: ManySaverConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem three_converges (γ lam : ℝ) (κ : Fin 3 → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : Fin 3 → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : Fin 3 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i))
```

### 205. `formal/ManySaverInvariant.lean:115` — `exists_unique_fixed`

- Verdict: unique
- Economy: ManySaverInvariant [Simplex, fixed]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem exists_unique_fixed (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! s : I → ℝ, Simplex s ∧ stepK γ lam κ s = s
```

### 206. `formal/ManySaverInvariant.lean:131` — `witness_exists_unique_fixed`

- Verdict: unique (witness)
- Economy: ManySaverInvariant [Simplex, fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_exists_unique_fixed :
    ∃! s : Fin 2 → ℝ, Simplex s ∧ stepK 1 0 ![1, 1] s = s
```

### 207. `formal/ManySaverInvariant.lean:140` — `exists_unique_fixed_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: ManySaverInvariant [Simplex, fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_fixed_NEGATIVE :
    ¬ ∃! s : Fin 2 → ℝ, Simplex s ∧ stepK 1 1 ![2, 1] s = s
```

### 208. `formal/MarkovGovernance.lean:282` — `stationary_value_exists_unique`

- Verdict: unique
- Economy: MarkovGovernance [stationary]
- Assumptions: named hypotheses: hp

```lean
theorem stationary_value_exists_unique (prop : G → G) (pay : G → I → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) {p : G → ℝ}
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : G → I → ℝ, V = valueOp prop pay β p V ∧
      (∀ W : G → I → ℝ, W = valueOp prop pay β p W → W = V) ∧
      ∀ V0 : G → I → ℝ,
        Tendsto (fun n => (valueOp prop pay β p)^[n] V0) atTop (𝓝 V)
```

### 209. `formal/MarkovGovernance.lean:669` — `equilibrium_not_unique`

- Verdict: several / not unique
- Economy: MarkovGovernance [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_not_unique :
    ∃ eq₀ eq₁ : MixedStationaryVotingEquilibrium
        ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 2 → ℝ)
        ((fun _ => 1 / 2) : Fin 2 → ℝ)
        (fun c : Fin 2 => 1 - c)
        ((fun _ _ => 0) : Fin 2 → Fin 2 → ℝ) (1 / 2),
      (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1)
```

### 210. `formal/MarkovHom.lean:65` — `fixed_unique`

- Verdict: unique
- Economy: MarkovHom [fixed]
- Assumptions: named hypotheses: hB, hB', h0, h0'

```lean
theorem fixed_unique {B B' : E → ℝ} (hB : ∀ e, B e = 1 + M e B) (hB' : ∀ e, B' e = 1 + M e B')
    (h0 : 0 ≤ B) (h0' : 0 ≤ B') : B = B'
```

### 211. `formal/MarkovPerfectGovernanceExistence.lean:249` — `equilibrium_value_unique_of_same_adoption`

- Verdict: unique
- Economy: MarkovPerfectGovernanceExistence [Equilibrium, equilibrium]
- Assumptions: named hypotheses: h, hp

```lean
theorem equilibrium_value_unique_of_same_adoption
    (d : GovernanceData G I) (h : AdmissibleData d)
    (eq₁ eq₂ : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (hp : eq₁.p = eq₂.p) :
    eq₁.V = eq₂.V
```

### 212. `formal/MarkovPerfectGovernanceExistence.lean:664` — `negative_equilibrium_not_unique`

- Verdict: several / not unique (NEGATIVE)
- Economy: MarkovPerfectGovernanceExistence [Equilibrium, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_equilibrium_not_unique :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      PureAdoption
          (d := ⟨fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ),
            fun _ => 1 / 2, fun c : Fin 2 => 1 - c,
            fun (_ : Fin 2) (_ : Fin 2) => 0, 1 / 2⟩) eq₀ ∧
        PureAdoption
          (d := ⟨fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ),
            fun _ => 1 / 2, fun c : Fin 2 => 1 - c,
            fun (_ : Fin 2) (_ : Fin 2) => 0, 1 / 2⟩) eq₁ ∧
        (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1)
```

### 213. `formal/MarkovShocks.lean:58` — `stationary_unique`

- Verdict: unique
- Economy: MarkovShocks [stationary]
- Assumptions: named hypotheses: h, hx

```lean
theorem stationary_unique {p q x : ℝ} (h : 0 < p + q) (hx : step p q x = x) : x = pstar p q
```

### 214. `formal/MasterLoop.lean:136` — `mpath_exists_unique`

- Verdict: unique
- Economy: MasterLoop
- Assumptions: named hypotheses: hd1, hl0, hl1, hr0, hr1, hp0; hypothesis bundles: MOk

```lean
theorem mpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J, (Pa 0 = p0 ∧ ∀ t, MStep Av P oc ω F dS lr lam (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, MStep Av P oc ω F dS lr lam (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa
```

### 215. `formal/MixedCycle.lean:67` — `joint_unique`

- Verdict: unique
- Economy: MixedCycle
- Assumptions: named hypotheses: hy, hk, hc, hv, hWv, hb, hge

```lean
theorem joint_unique (hγ : 0 < γ) (hy : 0 < y) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ) (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u)
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : Real.log (y / (1 + γ)) + γ * MixedCrra.Val π δ R u
      ≤ Real.log c + γ * MixedCrra.Val π δ R v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s
```

### 216. `formal/MixedCycle.lean:107` — `mpath_exists_unique`

- Verdict: unique
- Economy: MixedCycle
- Assumptions: named hypotheses: hS0

```lean
theorem mpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E δ (T t) (ω t) (T (t + 1))) → T = S
```

### 217. `formal/MonotoneBoxConvergence.lean:412` — `existsUnique_fixedPoint_of_rightLt`

- Verdict: unique
- Economy: MonotoneBoxConvergence.BoydWongCore [Complete, fixed]
- Assumptions: named hypotheses: hT, hlt, hbound

```lean
theorem existsUnique_fixedPoint_of_rightLt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) (φ : ℝ → ℝ) (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) :
    ∃! xStar : α, IsFixedPt T xStar
```

### 218. `formal/MonotoneBoxConvergence.lean:438` — `existsUnique_fixedPoint`

- Verdict: unique
- Economy: MonotoneBoxConvergence.BoydWongCore.IsBoydWongGauge [Complete, fixed]
- Assumptions: named hypotheses: hT

```lean
theorem existsUnique_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃! xStar : α, IsFixedPt T xStar
```

### 219. `formal/MonotoneBoxConvergence.lean:449` — `existsUnique_fixedPointOn`

- Verdict: unique
- Economy: MonotoneBoxConvergence.BoydWongCore.IsBoydWongGauge [Complete, fixed]
- Assumptions: named hypotheses: hs_closed, hs_ne, hmaps, hT

```lean
theorem existsUnique_fixedPointOn {α : Type*} [MetricSpace α] [CompleteSpace α] {s : Set α}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) {T : α → α} (hmaps : MapsTo T s s)
    {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃ xStar ∈ s, IsFixedPt T xStar ∧ (∀ y ∈ s, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ ∈ s, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar)
```

### 220. `formal/MonotoneBoxConvergence.lean:1738` — `existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`

- Verdict: several or mixed (unsure)
- Economy: MonotoneBoxConvergence.OrthantCore [fixed]
- Assumptions: named hypotheses: hab, hcont, hmaps, hmono, huniq

```lean
theorem existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn W (Set.Icc a b))
    (hmaps : Set.MapsTo W (Set.Icc a b) (Set.Icc a b)) (hmono : MonotoneOn W (Set.Icc a b))
    (huniq : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b, Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar)
```

### 221. `formal/MonotoneBoxConvergence.lean:1794` — `existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`

- Verdict: unique
- Economy: MonotoneBoxConvergence.OrthantCore [fixed]
- Assumptions: named hypotheses: hab, hcd, hcont, hmaps, hcoop, huniq

```lean
theorem existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps : Set.MapsTo W (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b ×ˢ Set.Icc c d))
    (hcoop : IsCooperativeOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar)
```

### 222. `formal/MonotoneBoxConvergence.lean:1857` — `existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`

- Verdict: several or mixed (unsure)
- Economy: MonotoneBoxConvergence.OrthantCore [fixed]
- Assumptions: named hypotheses: hab, hcd, huniq

```lean
theorem existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hcont₁ : ContinuousOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hcont₂ : ContinuousOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps₁ : Set.MapsTo f₁ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b))
    (hmaps₂ : Set.MapsTo f₂ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc c d))
    (hmono₁ : MonotoneOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmono₂ : MonotoneOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      f₁ p = p.1 ∧ f₂ p = p.2 → f₁ q = q.1 ∧ f₂ q = q.2 → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧
      Function.IsFixedPt (fun z ↦ (f₁ z, f₂ z)) zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ (fun z ↦ (f₁ z, f₂ z))^[k] z₀) Filter.atTop (nhds zStar)
```

### 223. `formal/MonotoneBoxConvergence.lean:1940` — `exists_continuousOn_unitSquare_unique_fixedPt_not_convergent`

- Verdict: several or mixed (unsure)
- Economy: MonotoneBoxConvergence.OrthantCore [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_continuousOn_unitSquare_unique_fixedPt_not_convergent :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∃! zStar, zStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ Function.IsFixedPt W zStar) ∧
      ¬ ∃ zLim, Filter.Tendsto (fun k ↦ W^[k] (0, 0)) Filter.atTop (nhds zLim)
```

### 224. `formal/MonotoneBoxConvergence.lean:2002` — `forward_ownership_boydWong_unique`

- Verdict: unique
- Economy: MonotoneBoxConvergence [Complete]
- Assumptions: named hypotheses: hS_closed, hS_ne, hMaps, hc1, hBound

```lean
theorem forward_ownership_boydWong_unique {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    {T : X → X} (hMaps : Set.MapsTo T S S)
    {c a₀ : ℝ} (hc1 : c ≤ 1) (ha₀ : 0 < a₀)
    (hBound : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ c * dist x y / (1 + a₀ * dist x y)) :
    ∃! xStar, xStar ∈ S ∧ Function.IsFixedPt T xStar ∧
      ∀ x₀ ∈ S, Tendsto (fun k => T^[k] x₀) atTop (𝓝 xStar)
```

### 225. `formal/MultiIssueUnique.lean:357` — `path_unique_multi`

- Verdict: unique
- Economy: MultiIssueUnique [IsEq]
- Assumptions: named hypotheses: hR, hy, h0, hp, hp'

```lean
theorem path_unique_multi {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (σ : ℕ → Sx) {S S' : ℕ → Hh → ℝ} {x x' : ℕ → (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (h0 : S 0 = S' 0)
    (hp : ∀ t, (∀ h, 0 < S t h) ∧ IsEq θ K c π R y (S t) (x t) ∧
      ∀ h, S (t + 1) h = β * (W R ((x t).2.2 h) (σ t) + y h))
    (hp' : ∀ t, (∀ h, 0 < S' t h) ∧ IsEq θ K c π R y (S' t) (x' t) ∧
      ∀ h, S' (t + 1) h = β * (W R ((x' t).2.2 h) (σ t) + y h)) :
    ∀ t, S t = S' t ∧ (∀ h, W R ((x t).2.2 h) = W R ((x' t).2.2 h)) ∧ (x t).1 = (x' t).1
```

### 226. `formal/MultiProjectComputePortfolioGE.lean:192` — `multi_project_clearing_exists`

- Verdict: unique
- Economy: MultiProjectComputePortfolioGE [MultiJoint, Equilibrium, clearing]
- Assumptions: named hypotheses: hK, hA, hlo0, hlh, hD, hbudget, hlow, hhigh, hw

```lean
theorem multi_project_clearing_exists [Nonempty ι]
    (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hA : ∀ j, 0 < A j)
    (lo hi : J → ℝ) (hlo0 : ∀ j, 0 < lo j) (hlh : lo ≤ hi) (W : ℝ)
    (D : (J → ℝ) → J → ℝ)
    (hD : ∀ j, ContinuousOn (fun q => D q j) (Set.Icc lo hi))
    (hbudget : ∀ q ∈ Set.Icc lo hi, ∀ j, q j * D q j ≤ W)
    (hlow : ∀ q ∈ Set.Icc lo hi, ∀ j, q j = lo j →
      JointProduction.supplyAt (θ j) (K j) (lo j) ≤ D q j)
    (hhigh : ∀ j, W ≤ hi j * JointProduction.supplyAt (θ j) (K j)
      (hi j))
    (w β σ : ι → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hσ : ∀ i j, 0 < σ i j) :
    (∃ q ∈ Set.Icc lo hi,
      MultiIssueEquilibrium.MultiJoint θ K D q) ∧
    (∃ q, MultiIssueEquilibrium.MultiJoint θ K
      (MultiIssueEquilibrium.logDemand A) q) ∧
    (∃! q, MultiIssueEquilibrium.MultiJoint θ K
      (BeyondLogUniqueness.sepDemand
        fun j x => ∑ i, BeyondLogUniqueness.crraSave (w i j)
          (β i j) (σ i j) x) q) ∧
    ∃ e : MultiProjectGE ι J, Clears e ∧ (∀ j, 0 < e.price j) ∧
      ∀ j, e.subscribed j
        = e.price j * MultiIssueEquilibrium.logDemand A e.price j
```

### 227. `formal/MultiSectorProductionNetwork.lean:561` — `price_unique`

- Verdict: unique
- Economy: MultiSectorProductionNetwork
- Assumptions: named hypotheses: hA, hT, hp, hq

```lean
theorem price_unique (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j))
    (v : ι → ℝ) (p : ι → ℝ) (q : ι → ℝ)
    (hp : ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j)
    (hq : ∀ (j : ι), q j = SelfReproduction.vecMul q N.A j + v j) :
    p = q
```

### 228. `formal/MultiSectorProductionNetwork.lean:614` — `price_exists_unique`

- Verdict: unique
- Economy: MultiSectorProductionNetwork
- Assumptions: named hypotheses: hA, hT, hv

```lean
theorem price_exists_unique (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j))
    (v : ι → ℝ) (hv : ∀ (j : ι), 0 ≤ v j) :
    ∃! p : ι → ℝ, (∀ (j : ι), 0 ≤ p j) ∧
      ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j
```

### 229. `formal/MultiSectorProductionNetwork.lean:709` — `negative_price_not_unique_without_productivity`

- Verdict: several / not unique (NEGATIVE)
- Economy: MultiSectorProductionNetwork
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_price_not_unique_without_productivity :
    ¬ ∀ (p : Unit → ℝ) (q : Unit → ℝ),
      (∀ (j : Unit),
        p j = SelfReproduction.vecMul p
          (fun (_i : Unit) (_j : Unit) => 1) j + 0) →
      (∀ (j : Unit),
        q j = SelfReproduction.vecMul q
          (fun (_i : Unit) (_j : Unit) => 1) j + 0) →
      p = q
```

### 230. `formal/MultiplicityBoundary1283.lean:65` — `multiplicity_boundary`

- Verdict: several or mixed (unsure)
- Economy: MultiplicityBoundary1283
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem multiplicity_boundary :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0 ∧
      statePrices p₁ ≠ statePrices p₂ ∧
      goodsExcess p₁ = p₁ / 2 ∧ 0 < goodsExcess p₁ ∧
      goodsExcess p₂ = p₂ / 2 ∧ 0 < goodsExcess p₂ ∧
      ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0
```

### 231. `formal/MultiplicityBoundary1283.lean:112` — `headline_witness`

- Verdict: several or mixed (unsure) (witness, bundle/unsure)
- Economy: MultiplicityBoundary1283
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_witness :
    0 < (7 - 3 * Real.sqrt 5) / 2 ∧
      0 < (7 + 3 * Real.sqrt 5) / 2 ∧
      (7 - 3 * Real.sqrt 5) / 2 ≠ (7 + 3 * Real.sqrt 5) / 2 ∧
      exhibitExcess ((7 - 3 * Real.sqrt 5) / 2) = 0 ∧
      exhibitExcess ((7 + 3 * Real.sqrt 5) / 2) = 0 ∧
      0 < goodsExcess ((7 - 3 * Real.sqrt 5) / 2) ∧
      0 < goodsExcess ((7 + 3 * Real.sqrt 5) / 2) ∧
      ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0
```

### 232. `formal/NashBargaining.lean:20` — `nash_bargaining_solution`

- Verdict: unique
- Economy: NashBargaining
- Assumptions: named hypotheses: hKcmp, hKne, hfcont, hfsc

```lean
theorem nash_bargaining_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hKcmp : IsCompact K) (hKne : K.Nonempty)
    (f : E → ℝ) (hfcont : ContinuousOn f K) (hfsc : StrictConcaveOn ℝ K f) :
    ∃! x : E, x ∈ K ∧ ∀ y ∈ K, f y ≤ f x
```

### 233. `formal/NetMaster.lean:104` — `nmpath_exists_unique`

- Verdict: unique
- Economy: NetMaster
- Assumptions: named hypotheses: hd1, hl0, hl1, hr0, hr1, hp0; hypothesis bundles: MOk

```lean
theorem nmpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : ∀ p ξ s, 0 ≤ Lam p ξ s)
    (hl1 : ∀ p ξ s, Lam p ξ s ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J, (Pa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr Lam (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr Lam (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa
```

### 234. `formal/NetMaster.lean:177` — `nmpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: NetMaster
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem nmpath_exists_unique_witness :
    ∃ Pa : ℕ → MSt (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
        ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
          (fun _ _ _ _ => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ _ => False) (fun _ _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))
          (fun _ _ _ => (1 / 2 : ℝ)) (Pa t) (0 : Fin 1) (0 : Fin 1) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
          ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
            (fun _ _ _ _ => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ _ => False) (fun _ _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))
            (fun _ _ _ => (1 / 2 : ℝ)) (Qa t) (0 : Fin 1) (0 : Fin 1) (Qa (t + 1))) →
        Qa = Pa
```

### 235. `formal/NetMaster.lean:213` — `nmpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: NetMaster
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem nmpath_exists_unique_hd1_drop_NEGATIVE :
    (∀ _p : MSt (Fin 1) (Fin 1), ∀ _ξ _s : Fin 1, (0 : ℝ) ≤ 1 / 2) ∧
    (∀ _p : MSt (Fin 1) (Fin 1), ∀ _ξ _s : Fin 1, (1 / 2 : ℝ) ≤ 1) ∧
    (∀ _j : Fin 1, (0 : ℝ) ≤ 1 / 2) ∧ (∀ _j : Fin 1, (1 / 2 : ℝ) < 1) ∧
    MOk (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)), (1 : ℝ),
      (fun _ : Fin 1 => (8 : ℝ))) : MSt (Fin 1) (Fin 1)) ∧
    ¬ (∀ _s _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → MSt (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
        ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
          (fun _ _ _ _ => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ _ => False) (fun _ _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))
          (fun _ _ _ => (1 / 2 : ℝ)) (Pa t) (0 : Fin 1) (0 : Fin 1) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
          ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
            (fun _ _ _ _ => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ _ => False) (fun _ _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))
            (fun _ _ _ => (1 / 2 : ℝ)) (Qa t) (0 : Fin 1) (0 : Fin 1) (Qa (t + 1))) →
        Qa = Pa
```

### 236. `formal/NetVote.lean:279` — `npath_exists_unique`

- Verdict: unique
- Economy: NetVote
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem npath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (σ : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, NStep P oc ω d lam (Pa t) (σ t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, NStep P oc ω d lam (Qa t) (σ t) (Qa (t + 1))) →
        Qa = Pa
```

### 237. `formal/NetVote.lean:319` — `npath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: NetVote
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem npath_exists_unique_witness :
    ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, NStep (fun _ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ => 1 / 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, NStep (fun _ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ => 1 / 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 238. `formal/NetVote.lean:347` — `npath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: NetVote
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem npath_exists_unique_hd1_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    Ok (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)), 1) :
      St (Fin 1) (Fin 1)) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, NStep (fun _ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ => 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, NStep (fun _ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ => 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 239. `formal/NetworkClearingAndBottlenecks.lean:191` — `clearing_output_unique`

- Verdict: unique
- Economy: NetworkClearingAndBottlenecks [clearing]
- Assumptions: named hypotheses: hd

```lean
theorem clearing_output_unique {J : Type*} [Fintype J]
    {chain : SupplyChain J} {E : Clearing J chain} {F : Clearing J chain}
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i) :
    E.output = F.output ∧ E.price = F.price ∧
    ∀ i : ℕ, i < chain.classes →
      E.allocation i = F.allocation i
```

### 240. `formal/NetworkPrices.lean:100` — `prices_unique`

- Verdict: unique
- Economy: NetworkPrices
- Assumptions: named hypotheses: hA, hP, hp, hq

```lean
theorem prices_unique {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : -1 ≤ π)
    (hP : Productive (M π A)) {w : ℝ} {l p q : G → ℝ} (hp : Prices A π w l p)
    (hq : Prices A π w l q) : p = q
```

### 241. `formal/NetworkPrices.lean:153` — `network_prices`

- Verdict: unique
- Economy: NetworkPrices
- Assumptions: named hypotheses: hA, hP, hl, hW0, hv

```lean
theorem network_prices {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hP : Productive (M (1 / β - 1) A)) {l d : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {W0 : ℝ} (hW0 : 0 < W0)
    (hv : ∀ p₁ : G → ℝ, Prices A (1 / β - 1) 1 l p₁ → 0 < ∑ g, p₁ g * d g) :
    (∀ t, polW β W0 (fun _ => 1 + (1 / β - 1)) t = W0) ∧
    ∃! wp : ℝ × (G → ℝ), (∀ j, 0 ≤ wp.2 j) ∧ Prices A (1 / β - 1) wp.1 l wp.2 ∧
      ∑ g, wp.2 g * d g = 1
```

### 242. `formal/NetworkPrices.lean:191` — `income_identity_1079`

- Verdict: several or mixed (unsure) (alias)
- Economy: NetworkPrices [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
alias income_identity_1079 := IntegratedNetwork.income_identity

/-- **NEGATIVE: a basket with zero labour value cannot be the numeraire.**
One good. It needs no inputs and no labour. The basket is one unit of it.
Discounting is `β = 1 / 2`, so the stationary return is `1`.
Every `network_prices` hypothesis holds except positive labour value.
Labour-value prices are zero. Every price vector meeting the price equations is zero.
So no wage and price vector make the basket cost one. -/
theorem zero_labour_value_no_numeraire_NEGATIVE :
    (∀ g j : Unit, 0 ≤ (fun _ _ : Unit => (0 : ℝ)) g j) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      Productive (M (1 / (1 / 2 : ℝ) - 1) (fun _ _ : Unit => (0 : ℝ))) ∧
      (∀ j : Unit, 0 ≤ (fun _ : Unit => (0 : ℝ)) j) ∧ 0 < (1 : ℝ) ∧
      ¬ (∀ p₁ : Unit → ℝ,
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) 1
            (fun _ : Unit => (0 : ℝ)) p₁ →
          0 < ∑ g, p₁ g * (fun _ : Unit => (1 : ℝ)) g) ∧
      ¬ ∃! wp : ℝ × (Unit → ℝ), (∀ j, 0 ≤ wp.2 j) ∧
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) wp.1
          (fun _ : Unit => (0 : ℝ)) wp.2 ∧
        ∑ g, wp.2 g * (fun _ : Unit => (1 : ℝ)) g = 1
```

### 243. `formal/NetworkPrices.lean:199` — `zero_labour_value_no_numeraire_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: NetworkPrices
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem zero_labour_value_no_numeraire_NEGATIVE :
    (∀ g j : Unit, 0 ≤ (fun _ _ : Unit => (0 : ℝ)) g j) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      Productive (M (1 / (1 / 2 : ℝ) - 1) (fun _ _ : Unit => (0 : ℝ))) ∧
      (∀ j : Unit, 0 ≤ (fun _ : Unit => (0 : ℝ)) j) ∧ 0 < (1 : ℝ) ∧
      ¬ (∀ p₁ : Unit → ℝ,
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) 1
            (fun _ : Unit => (0 : ℝ)) p₁ →
          0 < ∑ g, p₁ g * (fun _ : Unit => (1 : ℝ)) g) ∧
      ¬ ∃! wp : ℝ × (Unit → ℝ), (∀ j, 0 ≤ wp.2 j) ∧
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) wp.1
          (fun _ : Unit => (0 : ℝ)) wp.2 ∧
        ∑ g, wp.2 g * (fun _ : Unit => (1 : ℝ)) g = 1
```

### 244. `formal/NetworkPrices.lean:237` — `network_prices_witness`

- Verdict: unique (witness)
- Economy: NetworkPrices
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem network_prices_witness :
    (∀ g j : Unit, 0 ≤ (fun _ _ : Unit => (0 : ℝ)) g j) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      Productive (M (1 / (1 / 2 : ℝ) - 1) (fun _ _ : Unit => (0 : ℝ))) ∧
      (∀ j : Unit, 0 ≤ (fun _ : Unit => (1 : ℝ)) j) ∧ 0 < (1 : ℝ) ∧
      (∀ p₁ : Unit → ℝ,
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) 1
            (fun _ : Unit => (1 : ℝ)) p₁ →
          0 < ∑ g : Unit, p₁ g * (fun _ : Unit => (1 : ℝ)) g) ∧
      (∀ t : ℕ, OwnerTransition.polW (1 / 2) 1
          (fun _ : ℕ => 1 + (1 / (1 / 2 : ℝ) - 1)) t = 1) ∧
      ∃! wp : ℝ × (Unit → ℝ), (∀ j : Unit, 0 ≤ wp.2 j) ∧
        Prices (fun _ _ : Unit => (0 : ℝ)) (1 / (1 / 2 : ℝ) - 1) wp.1
          (fun _ : Unit => (1 : ℝ)) wp.2 ∧
        ∑ g : Unit, wp.2 g * (fun _ : Unit => (1 : ℝ)) g = 1
```

### 245. `formal/NonlinearPhysicalBoundary.lean:135` — `small_remainder_response_unique`

- Verdict: unique
- Economy: NonlinearComplementarityBridge
- Assumptions: named hypotheses: hK, hsmall, hbound, hz, hw, hE

```lean
theorem small_remainder_response_unique
    (A : H → ((J → ℝ) →ₗ[ℝ] (J → ℝ))) (lambda : H → ℝ)
    (a0 gap : H → J → ℝ) (E : MarketState H J → H → J → ℝ)
    (b : J → ℝ) (K eps : ℝ) (hK : 0 ≤ K) (hsmall : K*eps < 1)
    (hbound : ∀ f g b c z w, IsResponse A lambda a0 gap f b z →
      IsResponse A lambda a0 gap g c w → ‖z-w‖ ≤ K*‖(f-g,b-c)‖)
    (z w : MarketState H J) (hz : IsResponse A lambda a0 gap (E z) b z)
    (hw : IsResponse A lambda a0 gap (E w) b w)
    (hE : ‖E z-E w‖ ≤ eps*‖z-w‖) : z=w
```

### 246. `formal/NonlinearPhysicalBoundary.lean:158` — `physical_small_remainder_unique`

- Verdict: unique
- Economy: NonlinearComplementarityBridge
- Assumptions: named hypotheses: he, ha0, hstock, hs

```lean
theorem physical_small_remainder_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : MarketState H J → H → J → ℝ)
      (b : J → ℝ) (z w : MarketState H J),
      PhysicalResponse D e a0 qstar (E z) b z →
      PhysicalResponse D e a0 qstar (E w) b w →
      ‖E z-E w‖ ≤ (1/(2*K))*‖z-w‖ → z=w
```

### 247. `formal/NonlinearPhysicalBoundary.lean:343` — `nearby_actual_boundary_uniqueness`

- Verdict: unique
- Economy: PhysicalBoundaryResponse [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hs, hsupport

```lean
theorem nearby_actual_boundary_uniqueness (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (hsupport : SupportsInitial D e a0 qstar) :
    ∀ᶠ v in 𝓝 0, ∀ h : Admissible D e a0 v, ∀ q c a q' c' a',
      IsEquilibrium (changedData D e a0 v h) (currentResources e v)
        (initialPortfolio a0 v) (assetSupply supply v) q c a →
      IsEquilibrium (changedData D e a0 v h) (currentResources e v)
        (initialPortfolio a0 v) (assetSupply supply v) q' c' a' → (q,c,a)=(q',c',a')
```

### 248. `formal/NonlinearPhysicalBoundary.lean:391` — `nearby_actual_boundary_exists_unique`

- Verdict: unique
- Economy: PhysicalBoundaryResponse [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hs, hsupport

```lean
theorem nearby_actual_boundary_exists_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (hsupport : SupportsInitial D e a0 qstar) :
    ∀ᶠ v in 𝓝 0, ∀ h : Admissible D e a0 v,
      ∃! z : (J → ℝ) × (H → ℝ) × (H → J → ℝ),
        IsEquilibrium (changedData D e a0 v h) (currentResources e v)
          (initialPortfolio a0 v) (assetSupply supply v) z.1 z.2.1 z.2.2
```

### 249. `formal/NonlinearPhysicalBoundary.lean:604` — `actual_boundary_response_exists_unique`

- Verdict: unique
- Economy: PhysicalBoundaryResponse [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hs, hsupport, h, hEq, ht, hv, hd

```lean
theorem actual_boundary_response_exists_unique {N : Type*} (l : Filter N)
    (D : H → Data J S) (e : H → ℝ) (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (hsupport : SupportsInitial D e a0 qstar)
    (t : N → ℝ) (v : N → PrimitiveShock H J S) (h : ∀ n, Admissible D e a0 (v n))
    (q : N → J → ℝ) (c : N → H → ℝ) (a : N → H → J → ℝ)
    (hEq : ∀ n, IsEquilibrium (changedData D e a0 (v n) (h n)) (currentResources e (v n))
      (initialPortfolio a0 (v n)) (assetSupply supply (v n)) (q n) (c n) (a n))
    (ht : ∀ᶠ n in l, 0 < t n) (hv : Tendsto v l (𝓝 0))
    (d : PrimitiveShock H J S) (hd : Tendsto (fun n => (t n)⁻¹ • v n) l (𝓝 d)) :
    ∃! zstar : MarketState H J,
      PhysicalResponse D e a0 qstar (parameterForce D e a0 supply qstar d)
        (supplyDerivative d) zstar ∧
      Tendsto (fun n => (t n)⁻¹ • ((q n,a n)-(qstar,a0))) l (𝓝 zstar)
```

### 250. `formal/OperatingCost.lean:261` — `opath_exists_unique`

- Verdict: unique
- Economy: OperatingCost
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem opath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, OStep P oc d lam (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, OStep P oc d lam (Qa t) (ω t) (Qa (t + 1))) →
        Qa = Pa
```

### 251. `formal/OperatingCost.lean:301` — `opath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: OperatingCost
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem opath_exists_unique_witness :
    ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) ∧
        ∀ t, OStep (fun _ => unitSetup) (fun _ _ _ => 1 / 2)
          (fun _ => 1 / 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) ∧
          ∀ t, OStep (fun _ => unitSetup) (fun _ _ _ => 1 / 2)
            (fun _ => 1 / 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 252. `formal/OperatingCost.lean:323` — `opath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: OperatingCost
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem opath_exists_unique_hd1_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    Ok (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1)
      : St (Fin 1) (Fin 1)) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) ∧
        ∀ t, OStep (fun _ => unitSetup) (fun _ _ _ => 1 / 2)
          (fun _ => 2) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) ∧
          ∀ t, OStep (fun _ => unitSetup) (fun _ _ _ => 1 / 2)
            (fun _ => 2) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 253. `formal/OutsideClaims.lean:154` — `cpath_exists_unique`

- Verdict: unique
- Economy: OutsideClaims
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem cpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, CStep P oc ω d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, CStep P oc ω d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa
```

### 254. `formal/OutsideClaims.lean:194` — `cpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: OutsideClaims
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cpath_exists_unique_witness :
    ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) :
          St (Fin 1) (Fin 1)) ∧
        ∀ t, CStep (fun _ : Fin 1 → ℝ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ : Fin 1 => (1 / 2 : ℝ)) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) :
            St (Fin 1) (Fin 1)) ∧
          ∀ t, CStep (fun _ : Fin 1 → ℝ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ : Fin 1 => (1 / 2 : ℝ)) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 255. `formal/OutsideClaims.lean:225` — `cpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: OutsideClaims
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cpath_exists_unique_hd1_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    Ok (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) :
      St (Fin 1) (Fin 1)) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) :
          St (Fin 1) (Fin 1)) ∧
        ∀ t, CStep (fun _ : Fin 1 → ℝ => unitSetup)
          (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ : Fin 1 => (2 : ℝ)) (1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = (((fun _ : Fin 1 => (1 : ℝ)), fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ), 1) :
            St (Fin 1) (Fin 1)) ∧
          ∀ t, CStep (fun _ : Fin 1 → ℝ => unitSetup)
            (fun (_ : Fin 1 → ℝ) (_ : Fin 1) (_ : Fin 1) => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ : Fin 1 => (2 : ℝ)) (1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 256. `formal/OverlapBoundaryTangent.lean:65` — `response_unique`

- Verdict: unique
- Economy: OverlapBoundaryTangent
- Assumptions: named hypotheses: hlambda, hA, howner, hz, hw

```lean
theorem response_unique
    (A : H → ((J → ℝ) →ₗ[ℝ] (J → ℝ))) (lambda : H → ℝ)
    (a0 gap force : H → J → ℝ) (total : J → ℝ)
    (hlambda : ∀ i, 0 < lambda i)
    (hA : ∀ i v, v ≠ 0 → 0 < pair v (A i v))
    (howner : ∀ j, ∃ i, 0 < a0 i j) (z w : MarketState H J)
    (hz : IsResponse A lambda a0 gap force total z)
    (hw : IsResponse A lambda a0 gap force total w) : z=w
```

### 257. `formal/OverlapBoundaryTangent.lean:179` — `physical_tangent_unique`

- Verdict: unique
- Economy: OverlapBoundaryTangent
- Assumptions: named hypotheses: he, ha0, hstock, hs, hz, hw

```lean
theorem physical_tangent_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (force : H → J → ℝ) (total : J → ℝ) (z w : MarketState H J)
    (hz : PhysicalResponse D e a0 qstar force total z)
    (hw : PhysicalResponse D e a0 qstar force total w) : z=w
```

### 258. `formal/OverlapGlobalWeightUniqueness.lean:166` — `interior_globally_unique_trading_family`

- Verdict: unique
- Economy: OverlapStability [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem interior_globally_unique_trading_family :
    ∃ psi : ℝ → MarketState (Fin 2) (Fin 2),
      psi 0=(CornerControl.qstar,InteriorControl.initial) ∧ ContDiffAt ℝ 1 psi 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ hw : ∀ i s, 0 < (InteriorControl.D i).weight s+t*interiorShock i s,
        IsEquilibrium (affineData InteriorControl.D interiorShock t hw)
          InteriorControl.endowment InteriorControl.initial CornerControl.supply
          (psi t).1 (budgetValue InteriorControl.endowment InteriorControl.initial (psi t))
          (psi t).2 ∧
        (∀ q c a, IsEquilibrium (affineData InteriorControl.D interiorShock t hw)
          InteriorControl.endowment InteriorControl.initial CornerControl.supply q c a →
          q=(psi t).1 ∧ c=budgetValue InteriorControl.endowment InteriorControl.initial (psi t) ∧
          a=(psi t).2) ∧
        (t ≠ 0 → (psi t).2 ≠ InteriorControl.initial))
```

### 259. `formal/OverlapMultipleEquilibria.lean:153` — `market_price_uniqueness_false`

- Verdict: several or mixed (unsure)
- Economy: OwnershipMultiplicity [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem market_price_uniqueness_false :
    ¬(∀ (q r c d : Fin 2 → ℝ) (a b : Fin 2 → Fin 2 → ℝ),
      IsEquilibrium D endowment initial supply q c a →
      IsEquilibrium D endowment initial supply r d b → q=r)
```

### 260. `formal/OwnershipCertificates.lean:383` — `certificate_unique_of_unique`

- Verdict: unique
- Economy: OwnershipCertificates [IsEq, Equilibrium]
- Assumptions: named hypotheses: hex

```lean
theorem certificate_unique_of_unique (D : H → Data J S) (N : Denomination J)
    (e : H → ℝ) (a0 : H → J → ℝ) (supply : J → ℝ)
    (hex : ∃! z : (J → ℝ) × (H → ℝ) × (H → J → ℝ),
      IsEquilibrium D e a0 supply z.1 z.2.1 z.2.2) :
    ∃! z : (J → ℝ) × (H → ℝ) × (H → J → ℝ),
      IsEquilibrium (fun i => certificateData (D i) N) e
        (fun i => encode N (a0 i)) (encode N supply) z.1 z.2.1 z.2.2
```

### 261. `formal/OwnershipCertificates.lean:402` — `nearby_certificate_boundary_exists_unique`

- Verdict: unique
- Economy: OwnershipCertificates [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hs, hsupport

```lean
theorem nearby_certificate_boundary_exists_unique (D : H → Data J S)
    (N : Denomination J) (e : H → ℝ) (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (hsupport : SupportsInitial D e a0 qstar) :
    ∀ᶠ v in 𝓝 0, ∀ hv : Admissible D e a0 v,
      ∃! z : (J → ℝ) × (H → ℝ) × (H → J → ℝ),
        IsEquilibrium (fun i => certificateData (changedData D e a0 v hv i) N)
          (currentResources e v) (fun i => encode N (initialPortfolio a0 v i))
          (encode N (assetSupply supply v)) z.1 z.2.1 z.2.2
```

### 262. `formal/OwnershipCertificates.lean:426` — `actual_certificate_boundary_response`

- Verdict: unique
- Economy: OwnershipCertificates [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hs, hsupport, hv, h, hEq, ht, hzero, hd

```lean
theorem actual_certificate_boundary_response {A : Type*} (l : Filter A)
    (D : H → Data J S) (N : Denomination J) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0 < supply j)
    (hsupport : SupportsInitial D e a0 qstar)
    (t : A → ℝ) (v : A → PrimitiveShock H J S) (hv : ∀ n, Admissible D e a0 (v n))
    (r : A → J → ℝ) (c : A → H → ℝ) (h : A → H → J → ℝ)
    (hEq : ∀ n, IsEquilibrium (fun i => certificateData (changedData D e a0 (v n) (hv n) i) N)
      (currentResources e (v n)) (fun i => encode N (initialPortfolio a0 (v n) i))
      (encode N (assetSupply supply (v n))) (r n) (c n) (h n))
    (ht : ∀ᶠ n in l, 0 < t n) (hzero : Tendsto v l (𝓝 0))
    (d : PrimitiveShock H J S) (hd : Tendsto (fun n => (t n)⁻¹ • v n) l (𝓝 d)) :
    ∃! zstar : MarketState H J,
      CertificateResponse D N e a0 qstar
        (PhysicalBoundaryResponse.parameterForce D e a0 supply qstar d)
        (PhysicalBoundaryResponse.supplyDerivative d) zstar ∧
      Tendsto (fun n => (t n)⁻¹ • ((r n,h n)-quoteMarket N (qstar,a0)))
        l (𝓝 zstar)
```

### 263. `formal/OwnershipDynamics.lean:368` — `fixed_unique`

- Verdict: unique
- Economy: OwnershipDynamics [fixed]
- Assumptions: named hypotheses: hg, hc0, hc, hs, hy, hy1, hfix, hz, hz1, hfixz

```lean
theorem fixed_unique [Nonempty H] (g σ c : ℝ) (s y z : H → ℝ) (hg : 0 < g) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hc0 : 0 < c) (hc : (Fintype.card H : ℝ) * c = 1) (hs : ∀ h, 0 < s h)
    (hy : ∀ h, 0 < y h) (hy1 : ∑ h, y h = 1) (hfix : ∀ h, T g σ c s y h = y h)
    (hz : ∀ h, 0 < z h) (hz1 : ∑ h, z h = 1) (hfixz : ∀ h, T g σ c s z h = z h) : z = y
```

### 264. `formal/OwnershipDynamics.lean:443` — `log_equilibrium_unique`

- Verdict: unique
- Economy: OwnershipDynamics [IsEq, Equilibrium, equilibrium]
- Assumptions: named hypotheses: hb0, hb1, hE

```lean
theorem log_equilibrium_unique (g σ c : ℝ) (b x0 : H → ℝ) (hb0 : ∀ h, 0 < b h)
    (hb1 : ∀ h, b h < 1) (x : ℕ → H → ℝ) (R : ℕ → ℝ)
    (hE : IsEquilibrium g σ c 1 b x0 x R) (n : ℕ) : x n = orbit g σ c b x0 n
```

### 265. `formal/PathIdentification1650.lean:42` — `path_identification1650_PARTIAL`

- Verdict: unique
- Economy: PathIdentification1650 [Equilibrium]
- Assumptions: named hypotheses: hl, hne

```lean
theorem path_identification1650_PARTIAL {I : Type*}
    [Fintype I] (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) (hμ : ∀ i, 0 < e.μ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (hne : e.K0 ≠ Ks)
    {β : ℝ} (hβ : 0 < β) (_hβ1 : β < 1)
    (θ : ℕ → I → ℝ) (hθ : ∀ t i, 0 ≤ θ t i) :
    InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
        (IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.Lp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.rp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.γp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.ℓp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.xp e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
          e.K0 e.x0) ∧
      ¬ (∀ t, IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t
          = e.K0) ∧
      (∀ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ' x' : ℕ → I → ℝ,
        InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ
            e.lam K' L' w' r' γ' ℓ' x' →
        K' 0 = e.K0 → x' 0 = e.x0 →
        K' = IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0) ∧
      (∀ t, OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
            (t + 1)
          = (e.α * β - (1 - β) * (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t
              / OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                  (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                    t))
            * OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t)
            + (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                  t) ∧
      (∀ t, ∃! L : ℝ, 0 < L ∧
        DividendHours.supply
          (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t)
          e.μ e.φ (θ t) L = L) ∧
      (∀ K1 Y1 r1 K2 Y2 r2 : ℝ, 0 < Y1 → 0 < Y2 →
        r1 * K1 = e.α * Y1 → r2 * K2 = e.α * Y2 →
        K1 / Y1 ≠ K2 / Y2 →
        ¬ (e.s * Y1 + (1 - e.δ) * K1 = β * (1 - e.δ + r1) * K1 ∧
          e.s * Y2 + (1 - e.δ) * K2
            = β * (1 - e.δ + r2) * K2))
```

### 266. `formal/PathIdentification1650.lean:117` — `witness_concrete`

- Verdict: unique (witness)
- Economy: PathIdentification1650
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_concrete :
    ∃! L : ℝ, 0 < L ∧
      DividendHours.supply ((fun _ : ℕ => (2 : ℝ)) 0)
        (1 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
        ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) 0) L = L
```

### 267. `formal/PathIdentification1650.lean:218` — `headline_witness`

- Verdict: unique (witness, bundle/unsure)
- Economy: PathIdentification1650
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_witness :
    ¬ (∀ t, IntegratedFinite.Kp witnessEconomy.μ witnessEconomy.m
        witnessEconomy.φ witnessEconomy.A witnessEconomy.α
        witnessEconomy.s witnessEconomy.δ witnessEconomy.K0 t
      = witnessEconomy.K0) ∧
    (∀ t, ∃! L : ℝ, 0 < L ∧
      DividendHours.supply
        (IntegratedFinite.wp witnessEconomy.μ witnessEconomy.m
          witnessEconomy.φ witnessEconomy.A witnessEconomy.α
          witnessEconomy.s witnessEconomy.δ witnessEconomy.K0 t)
        witnessEconomy.μ witnessEconomy.φ
        ((fun _ _ => (0 : ℝ)) t) L = L)
```

### 268. `formal/PathIdentificationCanonical.lean:334` — `labour_at_canonical_wage`

- Verdict: unique
- Economy: PathIdentificationCanonical [JointEquilibrium, Equilibrium]
- Assumptions: named hypotheses: hA, hLbar, hz

```lean
theorem labour_at_canonical_wage (par : Primitives I κ J)
    (hA : 0 < par.A) (hα1 : par.α < 1) (hLbar : 0 < par.Lbar)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    {μ φ : I → ℝ} {θ : ℕ → I → ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ t i, 0 ≤ θ t i) :
    (∀ t, 0 < (z t).w) ∧
    ∀ t, ∃! L : ℝ, 0 < L
      ∧ DividendHours.supply ((z t).w) μ φ (θ t) L = L
```

### 269. `formal/PathIdentificationCanonical.lean:388` — `witness_concrete`

- Verdict: unique (witness)
- Economy: PathIdentificationCanonical
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_concrete :
    StateLegs (I := Fin 1) (κ := Fin 1) (J := Fin 1)
        { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
          δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
          x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
          cap := fun _ => 1 / 4, retainedRate := 1 / 4,
          floorRate := 1 / 8 }
        (stateOf (I := Fin 1) (κ := Fin 1) (J := Fin 1)
          { β := fun _ => 1 / 2, A := 2, α := 1 / 2,
            γ := 1 / 2, δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
            x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
            cap := fun _ => 1 / 4, retainedRate := 1 / 4,
            floorRate := 1 / 8 } (1, fun _ => 1))
      ∧ (stateOf (I := Fin 1) (κ := Fin 1) (J := Fin 1)
          { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
            δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
            x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
            cap := fun _ => 1 / 4, retainedRate := 1 / 4,
            floorRate := 1 / 8 } (1, fun _ => 1)).s = 1 / 8
      ∧ ∃! L : ℝ, 0 < L ∧ DividendHours.supply
          ((fun _ : ℕ => (2 : ℝ)) 0) (1 : Fin 1 → ℝ)
          (1 : Fin 1 → ℝ)
          ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) 0) L = L
```

### 270. `formal/PathUniqueness.lean:281` — `date_unique_path`

- Verdict: unique
- Economy: PathUniqueness [IsEq]
- Assumptions: named hypotheses: hb, hE, hE', hQ, hQ', ht, hxt, hxn, hG

```lean
theorem date_unique_path (g σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (hγ : 0 < γ)
    (hb : ∀ h, 0 < b h) (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (hE : IsEqN g σ c γ b x0 N x Q) (hE' : IsEqN g σ c γ b x0 N x' Q')
    (hQ : ∀ t, 0 < Q t) (hQ' : ∀ t, 0 < Q' t) (t : ℕ) (ht : t < N)
    (hxt : x t = x' t) (hxn : ∀ h, 0 ≤ x t h)
    (hG : ∀ h, F (b h) (rr γ Q) (N - (t + 1)) (t + 1) = F (b h) (rr γ Q') (N - (t + 1)) (t + 1)) :
    Q t = Q' t
```

### 271. `formal/PatienceConverge.lean:54` — `joint_converges`

- Verdict: unique
- Economy: PatienceConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem joint_converges (γ lam : ℝ) (β : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ i, 0 < β i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam β ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath γ lam β s0 t i) atTop (𝓝 (ss i))
```

### 272. `formal/PatienceConverge.lean:94` — `joint_converges_witness`

- Verdict: unique (witness)
- Economy: PatienceConverge [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joint_converges_witness :
    ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 0 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 0 ![2, 1] s0 t i) atTop (𝓝 (ss i))
```

### 273. `formal/PatienceConverge.lean:106` — `joint_converges_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: PatienceConverge [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joint_converges_NEGATIVE :
    ¬ ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 1 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 1 ![2, 1] s0 t i) atTop (𝓝 (ss i))
```

### 274. `formal/PooledLoop.lean:166` — `ppath_exists_unique`

- Verdict: unique
- Economy: PooledLoop
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem ppath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, PStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 275. `formal/PooledLoop.lean:228` — `ppath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: PooledLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ppath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, PStep (fun _ => unitSetup) (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, PStep (fun _ => unitSetup) (fun _ => 1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 276. `formal/PooledLoop.lean:246` — `ppath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: PooledLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ppath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, PStep (fun _ => unitSetup) (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, PStep (fun _ => unitSetup) (fun _ => 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 277. `formal/PostWageEconomicIdentification.lean:69` — `share_unique`

- Verdict: unique
- Economy: PostWageEconomicIdentification
- Assumptions: named hypotheses: hY

```lean
theorem share_unique {s₁ s₂ Y d : ℝ} (hY : Y ≠ 0)
    (h₁ : dividendOf s₁ Y = d) (h₂ : dividendOf s₂ Y = d) :
    s₁ = s₂
```

### 278. `formal/PriceDiscoveryFixedPoint.lean:65` — `clearing_is_unique_fixed_point`

- Verdict: unique
- Economy: PriceDiscoveryFixedPoint [clearing, fixed]
- Assumptions: named hypotheses: hb, hd, hk

```lean
theorem clearing_is_unique_fixed_point (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk : m.adjustmentSpeed ≠ 0) :
    (∀ p : ℝ, nextPrice m p = p ↔ p = clearingPrice m) ∧
    excess m (clearingPrice m) = 0 ∧
    (∀ p : ℝ, excess m p = 0 → p = clearingPrice m)
```

### 279. `formal/PriceOfTimeAndRiba.lean:216` — `no_unique_implied_riskfree_rate`

- Verdict: unique
- Economy: PriceOfTimeAndRiba
- Assumptions: named hypotheses: hprice, hno_bond

```lean
theorem no_unique_implied_riskfree_rate {S J : Type*} [Fintype S] [Fintype J] [Nonempty S]
    (R : S → J → ℝ) (p : J → ℝ) (π₀ : S → ℝ)
    (hπ₀ : ∀ s, 0 < π₀ s) (hprice : ∀ j, ∑ s, π₀ s * R s j = p j)
    (hno_bond : ¬ ∃ w : J → ℝ, ∀ s : S, ∑ j, w j * R s j = 1) :
    let D₀ : ℝ := ∑ s, π₀ s
    ∃ δ : ℝ, 0 < δ ∧ δ < D₀ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∃ π : S → ℝ,
        (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = p j) ∧ ∑ s, π s = D₀ + t) ∧
      (1 / (D₀ + δ) - 1 < 1 / (D₀ - δ) - 1 ∧
        ∀ r ∈ Set.Ioo (1 / (D₀ + δ) - 1) (1 / (D₀ - δ) - 1),
          ∃ π : S → ℝ, (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = p j) ∧
            r = 1 / (∑ s, π s) - 1)
```

### 280. `formal/PriceUnique.lean:129` — `prices_unique`

- Verdict: unique
- Economy: PriceUnique
- Assumptions: named hypotheses: hhom, hconc, hsq, hB, hD, he, he'

```lean
theorem prices_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hsq : StrictQC M) (hB : ∀ k, 0 < B k)
    {D : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (D k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : q = q'
```

### 281. `formal/PriceUnique.lean:161` — `prices_unique_witness`

- Verdict: unique (witness)
- Economy: PriceUnique
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem prices_unique_witness :
    (∃ x q, Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ))
      (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q) ∧
    ∀ x x' q q', Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ))
        (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q →
      Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ)) (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x' q' →
      x = x' ∧ q = q'
```

### 282. `formal/PrimaryCRRAFormation.lean:91` — `clearing_price_unique`

- Verdict: unique
- Economy: PrimaryCRRAFormation [clearing]
- Assumptions: named hypotheses: hp, hq, hpc, hqc

```lean
theorem clearing_price_unique (P : Plan) (E : Economy I S) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpc : aggregate E p = supply P)
    (hqc : aggregate E q = supply P) : p = q
```

### 283. `formal/PrimaryCRRAFormation.lean:142` — `actual_formation_unique`

- Verdict: unique
- Economy: PrimaryCRRAFormation [Equilibrium]
- Assumptions: named hypotheses: ha, hb

```lean
theorem actual_formation_unique (P : Plan) (E : Economy I S) {p q : ℝ}
    {a b : I → ℝ} (ha : Equilibrium P E p a) (hb : Equilibrium P E q b) : p = q ∧ a = b
```

### 284. `formal/ProductiveNetwork.lean:91` — `network_output`

- Verdict: unique
- Economy: ProductiveNetwork
- Assumptions: named hypotheses: hA, hP, hc

```lean
theorem network_output {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    ∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g
```

### 285. `formal/ProductiveNetwork.lean:112` — `leontief_876`

- Verdict: unique (alias)
- Economy: ProductiveNetwork
- Assumptions: named hypotheses: hA, hP, hc

```lean
alias leontief_876 := SelfReproduction.leontief_solution
alias prices_876 := SelfReproduction.ownership_prices
alias no_output_876 := SelfReproduction.no_reproduction

/-- Composition (fix-brief alias round, PARTIAL integration): `network_output`
composed with Stage 876's `leontief_solution` (`leontief_876`), applied in
the proof, not merely cited. `prices_876` and `no_output_876` remain aliases
not used in proofs. -/
theorem network_output_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g
```

### 286. `formal/ProductiveNetwork.lean:113` — `prices_876`

- Verdict: unique (alias)
- Economy: ProductiveNetwork
- Assumptions: named hypotheses: hA, hP, hc

```lean
alias prices_876 := SelfReproduction.ownership_prices
alias no_output_876 := SelfReproduction.no_reproduction

/-- Composition (fix-brief alias round, PARTIAL integration): `network_output`
composed with Stage 876's `leontief_solution` (`leontief_876`), applied in
the proof, not merely cited. `prices_876` and `no_output_876` remain aliases
not used in proofs. -/
theorem network_output_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g
```

### 287. `formal/ProductiveNetwork.lean:114` — `no_output_876`

- Verdict: unique (alias)
- Economy: ProductiveNetwork
- Assumptions: named hypotheses: hA, hP, hc

```lean
alias no_output_876 := SelfReproduction.no_reproduction

/-- Composition (fix-brief alias round, PARTIAL integration): `network_output`
composed with Stage 876's `leontief_solution` (`leontief_876`), applied in
the proof, not merely cited. `prices_876` and `no_output_876` remain aliases
not used in proofs. -/
theorem network_output_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g
```

### 288. `formal/ProductiveNetwork.lean:120` — `network_output_composition`

- Verdict: unique (bundle/unsure)
- Economy: ProductiveNetwork
- Assumptions: named hypotheses: hA, hP, hc

```lean
theorem network_output_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g
```

### 289. `formal/ProductiveOwnershipEconomy.lean:197` — `manySaver_fixed`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid [Simplex, fixed]
- Assumptions: named hypotheses: hl

```lean
theorem manySaver_fixed (V : e.Valid) (hl : e.lam < 1) :
    ∃! y : I → ℝ, Simplex y ∧ stepK (e.δ / (1 - e.δ)) e.lam e.κ y = y
```

### 290. `formal/ProductiveOwnershipEconomy.lean:239` — `finite_exists_unique`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem finite_exists_unique (V : e.Valid) (T : ℕ) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ, e.Finite T K L w r γ ℓ x ∧ K 0 = e.K0 ∧
      x 0 = e.x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Finite T K L w r γ ℓ x → K 0 = e.K0 →
      x 0 = e.x0 → ∀ t ≤ T, K t = e.capital t ∧ L t = e.labour t ∧ x t = e.sharesPath t
```

### 291. `formal/ProductiveOwnershipEconomy.lean:248` — `stationary_exists_unique`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid [stationary]
- Assumptions: named hypotheses: hl

```lean
theorem stationary_exists_unique (V : e.Valid) (hl : e.lam < 1) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 292. `formal/ProductiveOwnershipEconomy.lean:264` — `exists_unique`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 293. `formal/ProductiveOwnershipEconomy.lean:275` — `unique`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid [Equilibrium]
- Assumptions: named hypotheses: hK, hx

```lean
theorem unique (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) (hK : K 0 = e.K0) (hx : x 0 = e.x0) :
    K = e.capital ∧ L = e.labour ∧ w = e.wagePath ∧ r = e.rentPath ∧ γ = e.issuePath ∧
      ℓ = e.hoursPath ∧ x = e.sharesPath
```

### 294. `formal/ProductiveOwnershipEconomy.lean:295` — `growth_unique`

- Verdict: unique
- Economy: ProductiveOwnershipEconomy.Valid [Equilibrium]
- Assumptions: named hypotheses: hK, hx

```lean
theorem growth_unique (V : e.Valid) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (G : e.GrowthEquilibrium K L w r γ ℓ x) (hK : K 0 = e.K0) (hx : x 0 = e.x0) :
    K = (fun t => tech e.g t * Kp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 t) ∧
      L = Lp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      w = (fun t => tech e.g t * wp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 t) ∧
      r = rp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      γ = γp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      ℓ = ℓp e.μ e.m e.φ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.K0 ∧
      x = xp e.μ e.m e.φ e.κ e.A e.α (sg e.s e.g) (dg e.δ e.g) e.lam e.K0 e.x0
```

### 295. `formal/ProductiveOwnershipEconomy.lean:356` — `exists_unique_witness`

- Verdict: unique (witness)
- Economy: ProductiveOwnershipEconomy [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_witness :
    canonicalWitness.Valid ∧ canonicalWitness.lam = 1 / 2 ∧
      (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → Fin 1 → ℝ,
        canonicalWitness.Equilibrium K L w r γ ℓ x ∧ K 0 = canonicalWitness.K0 ∧
          x 0 = canonicalWitness.x0) ∧
      ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → Fin 1 → ℝ,
        canonicalWitness.Equilibrium K L w r γ ℓ x → K 0 = canonicalWitness.K0 →
        x 0 = canonicalWitness.x0 →
        canonicalWitness.Equilibrium K' L' w' r' γ' ℓ' x' →
        K' 0 = canonicalWitness.K0 → x' 0 = canonicalWitness.x0 →
          K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'
```

### 296. `formal/ProductiveOwnershipEconomy.lean:372` — `exists_unique_NEGATIVE_hK0`

- Verdict: unique (NEGATIVE)
- Economy: ProductiveOwnershipEconomy [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_unique_NEGATIVE_hK0 :
    ∃ e : ProductiveOwnershipEconomy (Fin 1),
      (∀ i, 0 ≤ e.μ i) ∧ (∀ i, 0 ≤ e.m i) ∧ (∀ i, 0 < e.φ i) ∧
      (∀ i, 0 < e.κ i) ∧ 0 < e.α ∧ e.α < 1 ∧ 0 < e.A ∧ e.m e.i0 = 0 ∧
      0 < e.μ e.i0 ∧ 0 < e.δ ∧ e.δ < 1 ∧ 0 < e.s ∧ e.s < 1 ∧
      0 ≤ e.lam ∧ e.lam ≤ 1 ∧ 0 < 1 + e.g ∧ 0 < e.δ + e.g ∧
      Simplex e.x0 ∧ e.K0 = 0 ∧
      ¬ ∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → Fin 1 → ℝ,
        e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0
```

### 297. `formal/RadiiPolynomialCertifiedGE.lean:285` — `radiiPolynomial_existsUnique_fixedPoint`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [Complete, fixed]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hZ2, hPoly, hKappa

```lean
theorem radiiPolynomial_existsUnique_fixedPoint [CompleteSpace E] {T : E → E}
    {DT : E → (E →L[ℝ] E)} {xBar : E} {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖T xBar - xBar‖ ≤ Y) (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1) :
    ∃! x ∈ Metric.closedBall xBar r, T x = x
```

### 298. `formal/RadiiPolynomialCertifiedGE.lean:308` — `radiiPolynomial_existsUnique_fixedPoint_of_secondDeriv`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [Complete, fixed]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hD2T, hBound, hPoly, hKappa

```lean
theorem radiiPolynomial_existsUnique_fixedPoint_of_secondDeriv [CompleteSpace E]
    {T : E → E} {DT : E → (E →L[ℝ] E)} {D2T : E → (E →L[ℝ] E →L[ℝ] E)} {xBar : E}
    {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂) (hY : ‖T xBar - xBar‖ ≤ Y)
    (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hD2T : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt DT (D2T z) (Metric.closedBall xBar r) z)
    (hBound : ∀ z ∈ Metric.closedBall xBar r, ‖D2T z‖ ≤ Z₂)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1) :
    ∃! x ∈ Metric.closedBall xBar r, T x = x
```

### 299. `formal/RadiiPolynomialCertifiedGE.lean:469` — `radiiPolynomial_existsUnique_zero`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [Complete]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hZ2, hPoly, hKappa, hA

```lean
theorem radiiPolynomial_existsUnique_zero [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {A : E →L[ℝ] E} {xBar : E} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r,
      ‖A.comp (DF z - DF xBar)‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0
```

### 300. `formal/RadiiPolynomialCertifiedGE.lean:509` — `radiiPolynomial_existsUnique_zero_of_block_proj`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [Complete]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hZ2, hPoly, hKappa, hP, hQ, hInvP, hInvQ, hInjQ

```lean
theorem radiiPolynomial_existsUnique_zero_of_block_proj [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {A P Q : E →L[ℝ] E} {xBar : E} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r,
      ‖A.comp (DF z - DF xBar)‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hP : P.comp P = P) (hQ : Q = ContinuousLinearMap.id ℝ E - P)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    (hInvP : ∀ x, P (A (P x)) = A (P x))
    (hInvQ : ∀ x, Q (A (Q x)) = A (Q x))
    (hInjQ : ∀ x, Q x = x → A x = 0 → x = 0) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0
```

### 301. `formal/RadiiPolynomialCertifiedGE.lean:534` — `radiiPolynomial_existsUnique_zero_of_secondDeriv`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [Complete]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hD2F, hBound, hPoly, hKappa, hA

```lean
theorem radiiPolynomial_existsUnique_zero_of_secondDeriv [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {D2F : E → (E →L[ℝ] E →L[ℝ] E)} {A : E →L[ℝ] E} {xBar : E}
    {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hD2F : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt DF (D2F z) (Metric.closedBall xBar r) z)
    (hBound : ∀ z ∈ Metric.closedBall xBar r, ‖A‖ * ‖D2F z‖ ≤ Z₂)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0
```

### 302. `formal/RadiiPolynomialCertifiedGE.lean:661` — `existsUnique_zero_sq_sub_two_closedBall`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem existsUnique_zero_sq_sub_two_closedBall :
    ∃! x ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4), x ^ 2 - 2 = 0
```

### 303. `formal/RadiiPolynomialCertifiedGE.lean:718` — `exists_equivariant_unique_zero_not_fixed_of_center_not_fixed`

- Verdict: several or mixed (unsure)
- Economy: RadiiPolynomialCertifiedGE [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem exists_equivariant_unique_zero_not_fixed_of_center_not_fixed :
    ∃ (F : ℝ → ℝ) (S : ℝ →L[ℝ] ℝ) (xBar xTilde r : ℝ),
      ‖S‖ ≤ 1 ∧ (∀ x, F (S x) = S (F x)) ∧
        xTilde ∈ Metric.closedBall xBar r ∧ F xTilde = 0 ∧
        (∀ y ∈ Metric.closedBall xBar r, F y = 0 → y = xTilde) ∧
        S xBar ≠ xBar ∧ S xTilde ≠ xTilde
```

### 304. `formal/RadiiPolynomialCertifiedGE.lean:762` — `certified_equilibrium_ball_of_radiiPoly`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [equilibrium]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hZ2, hPoly, hKappa, hA, hpos

```lean
theorem certified_equilibrium_ball_of_radiiPoly {n : ℕ}
    {Z : (Fin n → ℝ) → (Fin n → ℝ)}
    {DZ : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {pBar : Fin n → ℝ} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (Z pBar)‖ ≤ Y)
    (hZ1 : ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) - A.comp (DZ pBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall pBar r,
      HasFDerivWithinAt Z (DZ z) (Metric.closedBall pBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall pBar r,
      ‖A.comp (DZ z - DZ pBar)‖ ≤ Z₂ * ‖z - pBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A)
    (hpos : ∀ k, r < pBar k) :
    ∃! pStar : Fin n → ℝ, pStar ∈ Metric.closedBall pBar r ∧ Z pStar = 0 ∧
      (∀ k, |pStar k - pBar k| ≤ r) ∧ (∀ k, 0 < pStar k)
```

### 305. `formal/RadiiPolynomialCertifiedGE.lean:796` — `certified_symmetric_equilibrium`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [equilibrium]
- Assumptions: named hypotheses: hr, hZ2_nonneg, hY, hZ1, hDeriv, hZ2, hPoly, hKappa, hA, hComm, hNorm, hFix

```lean
theorem certified_symmetric_equilibrium {n : ℕ}
    {Z : (Fin n → ℝ) → (Fin n → ℝ)}
    {DZ : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    {A S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {pBar : Fin n → ℝ} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (Z pBar)‖ ≤ Y)
    (hZ1 : ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) - A.comp (DZ pBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall pBar r,
      HasFDerivWithinAt Z (DZ z) (Metric.closedBall pBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall pBar r,
      ‖A.comp (DZ z - DZ pBar)‖ ≤ Z₂ * ‖z - pBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A)
    (hComm : ∀ x, Z (S x) = S (Z x)) (hNorm : ‖S‖ ≤ 1) (hFix : S pBar = pBar) :
    ∃! pStar : Fin n → ℝ, pStar ∈ Metric.closedBall pBar r ∧ Z pStar = 0 ∧ S pStar = pStar
```

### 306. `formal/RadiiPolynomialCertifiedGE.lean:829` — `certified_two_state_log_crra_equilibrium`

- Verdict: unique
- Economy: RadiiPolynomialCertifiedGE [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem certified_two_state_log_crra_equilibrium :
    ∃! q : ℝ, q ∈ Metric.closedBall (13 / 10 : ℝ) (1 / 100) ∧
      q ^ 2 + q - 3 = 0 ∧ 0 < q ∧ |q - 13 / 10| ≤ 1 / 100
```

### 307. `formal/ReproducibleFundedEconomy.lean:139` — `joined_economy`

- Verdict: unique
- Economy: ReproducibleFundedEconomy
- Assumptions: named hypotheses: hss, hsurv, hA

```lean
theorem joined_economy (E : PFClosedEconomy I J G T) (F : Fund I)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c'))
    (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g)
    (hA : HawkinsSimon.Productive (E.A : Matrix G G ℝ)) :
    (∃ pv hh y, IsClosedEq (withFundC E F) pv hh y ∧
      (∀ i t, (withFundC E F).wealth i pv (hh, y) t =
        (1 - F.τ i) * E.wealth i pv (hh, y) t + F.σ i * ∑ k, F.τ k * E.wealth k pv (hh, y) t) ∧
      (∀ t, ∑ i, (withFundC E F).wealth i pv (hh, y) t = ∑ i, E.wealth i pv (hh, y) t)) ∧
    (IsUnit (@HSub.hSub (Matrix G G ℝ) (Matrix G G ℝ) (Matrix G G ℝ) _ 1 E.A) ∧ ∀ g j, 0 ≤ (@HSub.hSub (Matrix G G ℝ) (Matrix G G ℝ) (Matrix G G ℝ) _ 1 E.A)⁻¹ g j) ∧
    (∀ c : G → ℝ, (∀ g, 0 ≤ c g) →
      ∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ x = (E.A : Matrix G G ℝ) *ᵥ x + c) ∧
    (∀ v : G → ℝ, (∀ g, 0 ≤ v g) →
      ∃! p : G → ℝ, (∀ g, 0 ≤ p g) ∧ p = p ᵥ* (E.A : Matrix G G ℝ) + v) ∧
    (∀ c : G → ℝ, (∀ g, 0 ≤ c g) →
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = SelfReproduction.mulVec E.A x g + c g)
```

### 308. `formal/ReproducibleFundedEconomy.lean:212` — `joined_economy_witness`

- Verdict: unique (witness)
- Economy: ReproducibleFundedEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joined_economy_witness :
    (∃ pv hh y, IsClosedEq (withFundC joinedWitnessEconomy joinedWitnessFund) pv hh y ∧
      (∀ i t, (withFundC joinedWitnessEconomy joinedWitnessFund).wealth i pv (hh, y) t =
        (1 - joinedWitnessFund.τ i) * joinedWitnessEconomy.wealth i pv (hh, y) t +
          joinedWitnessFund.σ i *
            ∑ k, joinedWitnessFund.τ k * joinedWitnessEconomy.wealth k pv (hh, y) t) ∧
      (∀ t, ∑ i, (withFundC joinedWitnessEconomy joinedWitnessFund).wealth i pv (hh, y) t =
        ∑ i, joinedWitnessEconomy.wealth i pv (hh, y) t)) ∧
    (IsUnit (@HSub.hSub (Matrix (Fin 1) (Fin 1) ℝ) (Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix (Fin 1) (Fin 1) ℝ) _ 1 joinedWitnessEconomy.A) ∧
      ∀ g j, 0 ≤ (@HSub.hSub (Matrix (Fin 1) (Fin 1) ℝ) (Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix (Fin 1) (Fin 1) ℝ) _ 1 joinedWitnessEconomy.A)⁻¹ g j) ∧
    (∀ c : Fin 1 → ℝ, (∀ g, 0 ≤ c g) →
      ∃! x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        x = (joinedWitnessEconomy.A : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x + c) ∧
    (∀ v : Fin 1 → ℝ, (∀ g, 0 ≤ v g) →
      ∃! p : Fin 1 → ℝ, (∀ g, 0 ≤ p g) ∧
        p = p ᵥ* (joinedWitnessEconomy.A : Matrix (Fin 1) (Fin 1) ℝ) + v) ∧
    (∀ c : Fin 1 → ℝ, (∀ g, 0 ≤ c g) →
      ∃ x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec joinedWitnessEconomy.A x g + c g)
```

### 309. `formal/ReproducibleFundedEconomy.lean:268` — `joined_economy_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: ReproducibleFundedEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joined_economy_NEGATIVE :
    ¬ ((∃ pv hh y, IsClosedEq (withFundC closedWitnessEconomy joinedWitnessFund) pv hh y ∧
      (∀ i t, (withFundC closedWitnessEconomy joinedWitnessFund).wealth i pv (hh, y) t =
        (1 - joinedWitnessFund.τ i) * closedWitnessEconomy.wealth i pv (hh, y) t +
          joinedWitnessFund.σ i *
            ∑ k, joinedWitnessFund.τ k * closedWitnessEconomy.wealth k pv (hh, y) t) ∧
      (∀ t, ∑ i, (withFundC closedWitnessEconomy joinedWitnessFund).wealth i pv (hh, y) t =
        ∑ i, closedWitnessEconomy.wealth i pv (hh, y) t)) ∧
    (IsUnit (@HSub.hSub (Matrix (Fin 1) (Fin 1) ℝ) (Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix (Fin 1) (Fin 1) ℝ) _ 1 closedWitnessEconomy.A) ∧
      ∀ g j, 0 ≤ (@HSub.hSub (Matrix (Fin 1) (Fin 1) ℝ) (Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix (Fin 1) (Fin 1) ℝ) _ 1 closedWitnessEconomy.A)⁻¹ g j) ∧
    (∀ c : Fin 1 → ℝ, (∀ g, 0 ≤ c g) →
      ∃! x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        x = (closedWitnessEconomy.A : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x + c) ∧
    (∀ v : Fin 1 → ℝ, (∀ g, 0 ≤ v g) →
      ∃! p : Fin 1 → ℝ, (∀ g, 0 ≤ p g) ∧
        p = p ᵥ* (closedWitnessEconomy.A : Matrix (Fin 1) (Fin 1) ℝ) + v) ∧
    (∀ c : Fin 1 → ℝ, (∀ g, 0 ≤ c g) →
      ∃ x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec closedWitnessEconomy.A x g + c g))
```

### 310. `formal/ReproductionBridge.lean:335` — `price_unique_one`

- Verdict: unique
- Economy: ReproductionBridge
- Assumptions: named hypotheses: hp

```lean
theorem price_unique_one (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {p : ℝ}
    (hp : p = (1 + (r - δ)) * (p * acoef A α δ K L) + w * lcoef A α δ K L) : p = 1
```

### 311. `formal/ResalePrice.lean:46` — `clearing_unique`

- Verdict: unique
- Economy: ResalePrice [clearing]
- Assumptions: named hypotheses: hanti, hp, hp', h, h'

```lean
theorem clearing_unique {E : ℝ → ℝ} {q : ℝ} (hanti : StrictAntiOn E (Icc 0 q)) {p p' : ℝ}
    (hp : p ∈ Icc 0 q) (hp' : p' ∈ Icc 0 q) (h : E p = 0) (h' : E p' = 0) : p = p'
```

### 312. `formal/ResalePrice.lean:54` — `clearing_witness_composition`

- Verdict: unique (witness, bundle/unsure)
- Economy: ResalePrice [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem clearing_witness_composition :
    (∃! p ∈ Set.Icc (0 : ℝ) 2, (fun p : ℝ => 1 - p) p = 0) ∧
      (2 : ℝ) = 2
```

### 313. `formal/ReserveMaster.lean:130` — `rpath_exists_unique`

- Verdict: unique
- Economy: ReserveMaster
- Assumptions: named hypotheses: hAv, hy, hd1, hr0, hr1, hp0; hypothesis bundles: ROk

```lean
theorem rpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (hβ : 0 < β) {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : RSt Hh J} (hp0 : ROk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → RSt Hh J, (Pa 0 = p0 ∧ ∀ t, RStep Av P y β F dS lr (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, ROk (Pa t)) ∧
      ∀ Qa : ℕ → RSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, RStep Av P y β F dS lr (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa
```

### 314. `formal/ReserveNetMaster.lean:110` — `nvpath_exists_unique`

- Verdict: unique
- Economy: ReserveNetMaster
- Assumptions: named hypotheses: hAv, hy, hL, hI, hd1, hr0, hr1, hp0; hypothesis bundles: ROk

```lean
theorem nvpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {Lam : RSt Hh J → Ξ → Sx → ℝ} (hL : ∀ p ξ s, 0 < Lam p ξ s)
    {Inc : RSt Hh J → Ξ → Sx → (Hh → ℝ) → (J → ℝ) → Hh → ℝ} (hI : ∀ p ξ s Wv V h, 0 ≤ Inc p ξ s Wv V h)
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) {lr : J → ℝ}
    (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : RSt Hh J} (hp0 : ROk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → RSt Hh J, (Pa 0 = p0 ∧ ∀ t, NVStep Av P y Lam Inc F dS lr (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, ROk (Pa t)) ∧
      ∀ Qa : ℕ → RSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NVStep Av P y Lam Inc F dS lr (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa
```

### 315. `formal/Reserves.lean:231` — `rpath_exists_unique`

- Verdict: unique
- Economy: Reserves
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem rpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, RStep P d lam (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, RStep P d lam (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 316. `formal/Reserves.lean:267` — `rpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: Reserves
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem rpath_exists_unique_witness :
    ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, RStep (fun _ => unitSetup) (fun _ => 1 / 2) (1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, RStep (fun _ => unitSetup) (fun _ => 1 / 2) (1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 317. `formal/Reserves.lean:288` — `rpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: Reserves
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem rpath_exists_unique_hd1_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    Ok (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)), 1) :
      St (Fin 1) (Fin 1)) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → St (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
        ∀ t, RStep (fun _ => unitSetup) (fun _ => 2) (1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1, 1) ∧
          ∀ t, RStep (fun _ => unitSetup) (fun _ => 2) (1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa
```

### 318. `formal/RobustLoop.lean:49` — `rpath_exists_unique`

- Verdict: unique
- Economy: RobustLoop
- Assumptions: named hypotheses: hd1, hp0

```lean
theorem rpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → Setup Sx (Av X) Hh}
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ξ : ℕ → Ξ) (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
      (Pa 0 = p0 ∧ ∀ t, RStep Av P F dS (Pa t) (ξ t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, RStep Av P F dS (Qa t) (ξ t) (ω t) (Qa (t + 1))) → Qa = Pa
```

### 319. `formal/RobustLoop.lean:122` — `rpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: RobustLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem rpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, RStep (fun _ => Finset.univ) (fun _ _ => menuUnitSetup) (fun _ _ => False)
          (fun _ _ => 1 / 2) (Pa t) 0 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, RStep (fun _ => Finset.univ) (fun _ _ => menuUnitSetup) (fun _ _ => False)
            (fun _ _ => 1 / 2) (Qa t) 0 0 (Qa (t + 1))) →
        Qa = Pa
```

### 320. `formal/RobustLoop.lean:144` — `rpath_exists_unique_hd1_drop_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: RobustLoop
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem rpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _s _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, RStep (fun _ => Finset.univ) (fun _ _ => menuUnitSetup) (fun _ _ => False)
          (fun _ _ => 2) (Pa t) 0 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, RStep (fun _ => Finset.univ) (fun _ _ => menuUnitSetup) (fun _ _ => False)
            (fun _ _ => 2) (Qa t) 0 0 (Qa (t + 1))) →
        Qa = Pa
```

### 321. `formal/SavingChoice.lean:90` — `joint_unique`

- Verdict: unique
- Economy: SavingChoice
- Assumptions: named hypotheses: hy, hk, hc, hv, hWv, hb, hge

```lean
theorem joint_unique {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : U γ π R (y / (1 + γ)) u ≤ U γ π R c v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s
```

### 322. `formal/ScaleLaw.lean:69` — `kpath_exists_unique`

- Verdict: unique
- Economy: ScaleLaw
- Assumptions: named hypotheses: hdep, hx0

```lean
theorem kpath_exists_unique [Nonempty Hh] (hdep : dep ≤ 1) (hι : 0 < ι) {x0 : (Hh → ℝ) × ℝ}
    (hx0 : Good x0) (ω : ℕ → Sx) :
    ∃ x : ℕ → (Hh → ℝ) × ℝ, (x 0 = x0 ∧ ∀ t, KStep E dep ι (x t) (ω t) (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Hh → ℝ) × ℝ, (y 0 = x0 ∧ ∀ t, KStep E dep ι (y t) (ω t) (y (t + 1))) → y = x
```

### 323. `formal/ScaleLaw.lean:325` — `kpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: ScaleLaw
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem kpath_exists_unique_witness :
    ∃ x : ℕ → (Fin 1 → ℝ) × ℝ,
      (x 0 = ((![4] : Fin 1 → ℝ), 1) ∧
        ∀ t, KStep InvestmentGrowth.growthWitnessEconomy 0 1 (x t) ((fun _ => 0) t)
          (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Fin 1 → ℝ) × ℝ,
        (y 0 = ((![4] : Fin 1 → ℝ), 1) ∧
          ∀ t, KStep InvestmentGrowth.growthWitnessEconomy 0 1 (y t) ((fun _ => 0) t)
            (y (t + 1))) →
        y = x
```

### 324. `formal/ScrapIdle.lean:153` — `spath_exists_unique`

- Verdict: unique
- Economy: ScrapIdle
- Assumptions: named hypotheses: hd1, hl0, hl1, hp0

```lean
theorem spath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ρ d : J → ℝ} {lam : ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, SStep P oc ρ d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, SStep P oc ρ d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa
```

### 325. `formal/SeveralFundSharpness.lean:205` — `stage845_bound_not_necessary_witness`

- Verdict: unique (witness)
- Economy: SeveralFundSharpness
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage845_bound_not_necessary_witness :
    let δ : Unit → Bool → ℝ := fun _ _ => 1
    let y : Unit → Bool → ℝ := fun _ _ => 1
    let w : Unit → ℝ := fun _ => 10
    let n : Bool → ℝ := fun _ => 100
    (∀ f : Bool, m δ y w f ^ 2 < n f * L δ y f) ∧
    (∃! R : Bool → ℝ, (∀ f, 1 ≤ R f) ∧ ∀ f, (R f - 1) * Sf δ y w R f = n f)
```

### 326. `formal/SingleIssueUnique.lean:83` — `path_unique`

- Verdict: unique
- Economy: SingleIssueUnique [IsEq]
- Assumptions: named hypotheses: hR, hpay, hy, h0, hp, hp'

```lean
theorem path_unique [Nonempty Hh] [Unique J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (σ : ℕ → Sx) {S S' : ℕ → Hh → ℝ} {x x' : ℕ → (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (h0 : S 0 = S' 0)
    (hp : ∀ t, (∀ h, 0 < S t h) ∧ IsEq θ K c π R y (S t) (x t) ∧
      ∀ h, S (t + 1) h = β * (W R ((x t).2.2 h) (σ t) + y h))
    (hp' : ∀ t, (∀ h, 0 < S' t h) ∧ IsEq θ K c π R y (S' t) (x' t) ∧
      ∀ h, S' (t + 1) h = β * (W R ((x' t).2.2 h) (σ t) + y h)) :
    ∀ t, S t = S' t ∧ x t = x' t
```

### 327. `formal/StateContingentCRRA.lean:182` — `crra_exists_unique`

- Verdict: unique
- Economy: StateContingentCRRA [MultiJoint]
- Assumptions: named hypotheses: hK, hS, hpb, hx

```lean
theorem crra_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {γ S : ℝ} (hγ : 0 < γ) (hS : 0 < S) {pb x : J → ℝ} (hpb : ∀ j, 0 < pb j)
    (hx : ∀ j, 0 < x j) :
    ∃ q, MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q ∧
      ∀ q', MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q' → q' = q
```

### 328. `formal/StateContingentCRRA.lean:198` — `crra_exists_unique_witness`

- Verdict: unique (witness)
- Economy: StateContingentCRRA [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_exists_unique_witness :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 / 2 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      ∃ q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (cesDemand 3 (1 / (2 : ℝ))
            (weights 2 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)))) q ∧
        ∀ q', MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (cesDemand 3 (1 / (2 : ℝ))
              (weights 2 (fun _ : Fin 2 => (1 / 2 : ℝ))
                (fun _ : Fin 2 => (1 : ℝ)))) q' → q' = q
```

### 329. `formal/StateContingentCRRA.lean:219` — `crra_exists_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: StateContingentCRRA [MultiJoint]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crra_exists_unique_NEGATIVE :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧ (0 : ℝ) < 2 ∧ ¬ (0 : ℝ) < 0 ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 / 2 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      ¬ ∃ q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (cesDemand 0 (1 / (2 : ℝ))
            (weights 2 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)))) q ∧
        ∀ q', MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (cesDemand 0 (1 / (2 : ℝ))
              (weights 2 (fun _ : Fin 2 => (1 / 2 : ℝ))
                (fun _ : Fin 2 => (1 : ℝ)))) q' → q' = q
```

### 330. `formal/StateContingentComputeClaims.lean:501` — `state_prices_not_unique_incomplete`

- Verdict: several / not unique
- Economy: StateContingentComputeClaims
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem state_prices_not_unique_incomplete :
    (∀ (d : J → Claim S) (ψ η : S → ℝ),
      (∀ j, priceOf η (d j) = 0) →
      ∀ j, priceOf (fun s => ψ s + η s) (d j) = priceOf ψ (d j)) ∧
    (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0) ∉
      Span (fun _ _ => (1 : ℝ) : Fin 1 → Claim (Fin 2)) ∧
    (∀ s, 0 < (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun _ => (1 : ℝ) : Claim (Fin 2)) = 1 ∧
    priceOf (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun _ => (1 : ℝ) : Claim (Fin 2)) = 1 ∧
    priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 : Claim (Fin 2))
      = 1 / 2 ∧
    priceOf (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 : Claim (Fin 2))
      = 1 / 4
```

### 331. `formal/StateContingentContractFormation.lean:690` — `negative_unspanned_price_not_unique`

- Verdict: several / not unique (NEGATIVE)
- Economy: StateContingentContractFormation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_unspanned_price_not_unique : (fun s : Fin 2 => if s = (0 : Fin 2) then (1 :
    ℝ) else 0) ∉ StateContingentComputeClaims.Span (fun _j : Fin 1 => fun _s : Fin 2 => (1 :
    ℝ)) ∧ (∀ s : Fin 2, 0 < (fun _s : Fin 2 => (1 / 2 : ℝ)) s) ∧ (∀ s : Fin 2, 0 < (fun s :
    Fin 2 => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    StateContingentComputeClaims.priceOf (fun _s : Fin 2 => (1 / 2 : ℝ)) (fun _s : Fin 2 =>
    (1 : ℝ)) = 1 ∧ StateContingentComputeClaims.priceOf (fun s : Fin 2 => if s = (0 : Fin 2)
    then (1 / 4 : ℝ) else 3 / 4) (fun _s : Fin 2 => (1 : ℝ)) = 1 ∧
    StateContingentComputeClaims.priceOf (fun _s : Fin 2 => (1 / 2 : ℝ)) (fun s : Fin 2 =>
    if s = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 2 ∧ StateContingentComputeClaims.priceOf
    (fun s : Fin 2 => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) (fun s : Fin 2 => if s
    = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 4
```

### 332. `formal/StateContingentIssues.lean:65` — `contingent_exists_unique`

- Verdict: unique
- Economy: StateContingentIssues [MultiJoint]
- Assumptions: named hypotheses: hK, hS

```lean
theorem contingent_exists_unique (θ K π : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hπ0 : ∀ j, 0 < π j) {S : ℝ} (hS : 0 < S) :
    ∃ q, MultiJoint θ K (demand π S) q ∧ ∀ q', MultiJoint θ K (demand π S) q' → q' = q
```

### 333. `formal/StationaryDistributionComputeGE.lean:451` — `stationary_not_unique_not_convergent`

- Verdict: several / not unique
- Economy: StationaryDistributionComputeGE [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_not_unique_not_convergent :
    (InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
        ![1 / (1 + 1), 1 / (1 + 1)] ∧
      ∀ x : ℝ, x ≠ 1 / 2 → ¬ ∃ L : ℝ,
        Tendsto (fun n => (MarkovShocks.step 1 1)^[n] x) atTop (𝓝 L)) ∧
    ∃ (P : Fin 2 → Fin 2 → ℝ) (μ ν f : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
        MarkovStationary.Law ν ∧ InvariantLaws.Stationary P ν ∧
        StationaryAggregates μ f = 0 ∧ StationaryAggregates ν f = 1 ∧
        ¬ ErgodicRegime P
```

### 334. `formal/StationaryDividendEquilibrium.lean:122` — `equilibrium_exists_unique`

- Verdict: unique
- Economy: StationaryDividendEquilibrium [equilibrium]
- Assumptions: named hypotheses: hA, hl0, hl1

```lean
theorem equilibrium_exists_unique [Nonempty I] {μ φ κ : I → ℝ} {A α δ lam β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hκ : ∀ i, 0 < κ i) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : I → ℝ,
      (IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x ∧
        (∀ i, m i = (r - δ) * (x i * K) / μ i) ∧ (∀ i, ℓ i = lopt w (m i) (φ i)) ∧
        β * (1 - δ + r) = 1) ∧
      ∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' m' : I → ℝ,
        IsStationary μ m' φ κ A α (LabourConverge.sstar α β δ) δ lam K' L' w' r' γ' ℓ' x' →
        (∀ i, m' i = (r' - δ) * (x' i * K') / μ i) →
        (∀ i, ℓ' i = lopt w' (m' i) (φ i)) →
        β * (1 - δ + r') = 1 →
        K' = K ∧ L' = L ∧ w' = w ∧ r' = r ∧ γ' = γ ∧ ℓ' = ℓ ∧ x' = x ∧ m' = m
```

### 335. `formal/StationaryDividendEquilibrium.lean:281` — `saving_share_unique`

- Verdict: unique
- Economy: StationaryDividendEquilibrium
- Assumptions: named hypotheses: hs, hEuler

```lean
theorem saving_share_unique {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hs : 0 < s) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hEuler : β * (1 - δ + r) = 1) :
    s = LabourConverge.sstar α β δ
```

### 336. `formal/StationaryDividendEquilibrium.lean:292` — `equilibrium_exists_unique_witness`

- Verdict: unique (witness)
- Economy: StationaryDividendEquilibrium [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_exists_unique_witness :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : Fin 2 → ℝ,
      0 < K ∧ 0 < L ∧
      (IsStationary ![1, 1] m ![1, 2] ![1, 2] 2 (1 / 2)
          (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 4)) (1 / 4) (1 / 2)
          K L w r γ ℓ x ∧
        (∀ i, m i = (r - 1 / 4) * (x i * K) / ![1, 1] i) ∧
        (∀ i, ℓ i = lopt w (m i) (![1, 2] i)) ∧
        (1 / 2 : ℝ) * (1 - 1 / 4 + r) = 1) ∧
      ∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' m' : Fin 2 → ℝ,
        IsStationary ![1, 1] m' ![1, 2] ![1, 2] 2 (1 / 2)
            (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 4)) (1 / 4) (1 / 2)
            K' L' w' r' γ' ℓ' x' →
        (∀ i, m' i = (r' - 1 / 4) * (x' i * K') / ![1, 1] i) →
        (∀ i, ℓ' i = lopt w' (m' i) (![1, 2] i)) →
        (1 / 2 : ℝ) * (1 - 1 / 4 + r') = 1 →
        K' = K ∧ L' = L ∧ w' = w ∧ r' = r ∧ γ' = γ ∧ ℓ' = ℓ ∧ x' = x ∧ m' = m
```

### 337. `formal/StationaryDividendEquilibrium.lean:326` — `equilibrium_exists_unique_NEGATIVE_h`

- Verdict: unique (NEGATIVE)
- Economy: StationaryDividendEquilibrium [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equilibrium_exists_unique_NEGATIVE_hβ1 :
    (∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i) ∧ (∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧
      (∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ¬ (2 : ℝ) < 1 ∧
      ¬ ∃ K L w r γ : ℝ, ∃ ℓ x m : Fin 2 → ℝ,
        IsStationary ![1, 1] m ![1, 2] ![1, 2] 2 (1 / 2)
            (LabourConverge.sstar (1 / 2) 2 (1 / 4)) (1 / 4) (1 / 2)
            K L w r γ ℓ x ∧
          (∀ i, m i = (r - 1 / 4) * (x i * K) / ![1, 1] i) ∧
          (∀ i, ℓ i = lopt w (m i) (![1, 2] i)) ∧
          (2 : ℝ) * (1 - 1 / 4 + r) = 1
```

### 338. `formal/StationaryIntegratedPath.lean:325` — `stationary_unique_aggregates`

- Verdict: unique
- Economy: StationaryIntegratedPath [stationary]
- Assumptions: named hypotheses: hA, huc, hK, hC, hK', hC', hbill, hKeq, hbill', hKeq'

```lean
theorem stationary_unique_aggregates
    (A α γ uc β δ K C K' C' : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc)
    (hK : 0 < K) (hC : 0 < C) (hK' : 0 < K') (hC' : 0 < C')
    (hbill : uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C)
    (hKeq : K = StationaryPartialDepreciationComputeGE.kappa α β δ
      * ComputeAugmentedProduction.Y A α γ K 1 C)
    (hbill' : uc * C'
      = γ * ComputeAugmentedProduction.Y A α γ K' 1 C')
    (hKeq' : K' = StationaryPartialDepreciationComputeGE.kappa α β δ
      * ComputeAugmentedProduction.Y A α γ K' 1 C') :
    K = K' ∧ C = C' ∧
    K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧
    C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ
```

### 339. `formal/StationaryPartialDepreciationComputeGE.lean:365` — `stationary_unique_aggregates`

- Verdict: unique
- Economy: StationaryPartialDepreciationComputeGE [stationary]
- Assumptions: named hypotheses: hA, huc, hK, hC, hbill, hKeq

```lean
theorem stationary_unique_aggregates (A α γ uc β δ K C : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (_hδ1 : δ < 1) (huc : 0 < uc)
    (hK : 0 < K) (hC : 0 < C)
    (hbill : uc * C = γ * Y A α γ K 1 C)
    (hKeq : K = kappa α β δ * Y A α γ K 1 C) :
    K = Kstar A α γ uc β δ ∧ C = Cstar A α γ uc β δ
```

### 340. `formal/StationaryProductiveComputePath.lean:262` — `stationary_unique`

- Verdict: unique
- Economy: StationaryProductiveComputePath [stationary]
- Assumptions: named hypotheses: hA, huc, _hK, hC, hbill, hKeq

```lean
theorem stationary_unique (A α β γ uc K C : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1)
    (huc : 0 < uc) (_hK : 0 < K) (hC : 0 < C)
    (hbill : uc * C = γ * Y A α γ K 1 C)
    (hKeq : K = α * β * (1 - γ) * Y A α γ K 1 C) :
    K = KsC A α β γ uc ∧ C = Cs A α β γ uc
```

### 341. `formal/StationaryUnique.lean:184` — `unique_witness`

- Verdict: unique (witness)
- Economy: StationaryUnique
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem unique_witness :
    Measure.dirac StationaryLaw.witnessX0
      = (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG StationaryLaw.witnessE StationaryLaw.witnessX0)
```

### 342. `formal/StationaryUnique.lean:201` — `unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: StationaryUnique
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem unique_NEGATIVE :
    (Measure.dirac StationaryLaw.witnessY
      = ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac StationaryLaw.witnessY)).map
          (Φ StationaryLaw.witnessG (fun _ _ => 0))) ∧
    (∀ᵐ y ∂Measure.dirac StationaryLaw.witnessY, (∀ h, (1 : ℝ) / 4 ≤ y h) ∧ ∑ k, y k = 1) ∧
    Measure.dirac StationaryLaw.witnessY
      ≠ (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0)
```

### 343. `formal/StationaryUniqueN.lean:108` — `stationary_unique`

- Verdict: unique
- Economy: StationaryUniqueN [Simplex, stationary]
- Assumptions: named hypotheses: hl0, hl1, hs, hs', hfix, hfix'

```lean
theorem stationary_unique [Nonempty I] (γ lam : ℝ) (β s s' : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) (hs' : Simplex s')
    (hfix : jointStep γ lam β s = s) (hfix' : jointStep γ lam β s' = s') : s = s'
```

### 344. `formal/StationaryUniqueN.lean:155` — `stationary_unique_witness`

- Verdict: unique (witness)
- Economy: StationaryUniqueN [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_unique_witness :
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) = fun _ : Fin 2 => (1 / 2 : ℝ)
```

### 345. `formal/StationaryUniqueN.lean:179` — `stationary_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: StationaryUniqueN [Simplex, stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_unique_NEGATIVE :
    Simplex (![1, 0] : Fin 2 → ℝ) ∧ Simplex (![0, 1] : Fin 2 → ℝ) ∧
    jointStep 1 1 ![1, 1 / 2] ![1, 0] = ![1, 0] ∧
    jointStep 1 1 ![1, 1 / 2] ![0, 1] = ![0, 1] ∧
    ¬ (![1, 0] : Fin 2 → ℝ) = ![0, 1]
```

### 346. `formal/StepSlope.lean:111` — `fixed_unique`

- Verdict: unique
- Economy: StepSlope [fixed]
- Assumptions: named hypotheses: hF, hA, hB

```lean
theorem fixed_unique {F : ℝ → ℝ} (hF : ∀ A B, A < B → F B - F A < B - A) {A B : ℝ}
    (hA : F A = A) (hB : F B = B) : A = B
```

### 347. `formal/StepUnique.lean:80` — `fixed_unique`

- Verdict: unique
- Economy: StepUnique [fixed]
- Assumptions: named hypotheses: hA, hB

```lean
theorem fixed_unique {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} (hσ : ∀ h, Antitone (σ h)) {A B : ℝ}
    (hA : ∑ h, σ h A = A) (hB : ∑ h, σ h B = B) : A = B
```

### 348. `formal/StepUnique.lean:99` — `fixed_unique_witness`

- Verdict: unique (witness)
- Economy: StepUnique [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fixed_unique_witness :
    (∀ h : Fin 1, Antitone ((fun (_ : Fin 1) (_ : ℝ) => (1 / 2 : ℝ)) h)) ∧
    (∑ h : Fin 1, (fun (_ : Fin 1) (_ : ℝ) => (1 / 2 : ℝ)) h (1 / 2) = 1 / 2) ∧
    (1 / 2 : ℝ) = 1 / 2
```

### 349. `formal/StepUnique.lean:110` — `fixed_unique_h`

- Verdict: unique
- Economy: StepUnique [fixed]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem fixed_unique_hσ_drop_NEGATIVE :
    ¬ (∀ h : Fin 1, Antitone ((fun (_ : Fin 1) (A : ℝ) => A) h)) ∧
    (∑ h : Fin 1, (fun (_ : Fin 1) (A : ℝ) => A) h (0 : ℝ) = 0) ∧
    (∑ h : Fin 1, (fun (_ : Fin 1) (A : ℝ) => A) h (1 : ℝ) = 1) ∧
    (0 : ℝ) ≠ 1
```

### 350. `formal/StochasticCapstone.lean:216` — `stochastic_crra_capstone`

- Verdict: unique (bundle/unsure)
- Economy: StochasticCapstone [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stochastic_crra_capstone (A : Assumptions S I κ J P SG G) :
    (∀ t : ℕ, StochasticEconomy.Stochastic (A.E t).P
        ∧ (∀ i : I, 0 < (A.E t).σ i ∧ 0 < (A.E t).θ i
            ∧ (A.E t).θ i < 1)
        ∧ 0 < (A.E t).qmin)
      ∧ ((∃ q : ↥(MaximumTheorem.simplex S),
            ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                (A.E 0) q,
              (∀ s : S, x s ≤ 0)
                ∧ ((∀ s : S, (A.E 0).qmin < q.1 s)
                  ∨ (∃ s : S, q.1 s ≤ (A.E 0).qmin)))
          ∧ StochasticContextFromChoices.PathwiseConsistent
              A.par A.b A.sd
          ∧ ∀ s : S,
              ComputeMarketClearingMap.ClearingSelection A.par
                (InvariantDomainAndTruncation.truncationOf A.par A.b)
                (StochasticContextFromChoices.ctxOfStochastic
                  A.par A.sd s)
                (A.sd.state s).toDynamicState
                (JointComputeFactorChoice.unitCost A.par.q A.par.a))
      ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium A.E,
          (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
            ∧ ∀ (t : ℕ) (s : S),
              |eq.x t s| ≤ 2 * (Fintype.card I : ℝ) * A.B)
      ∧ (∃ μ : SG × G → ℝ, MarkovStationary.Law μ
          ∧ InvariantLaws.Stationary
              (ComputeCapitalInvariantLaw.gridKernel A.tech A.policy
                A.grid) μ
          ∧ ∀ B' : ℝ, (∀ g : G, |A.grid.point g| ≤ B') →
              |∑ a : SG × G, μ a * A.grid.point a.2| ≤ B')
      ∧ (CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
          ∧ ∀ s : Fin 2,
            CaptureConcentration.herf
                (StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns s)
                  StochasticOwnershipLimit.luckStart) = 5 / 9
              ∧ 1 / 2 < CaptureConcentration.herf
                  (StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart)
              ∧ ∃ i : Fin 2,
                StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart i = 2 / 3)
      ∧ (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
          ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
          ∧ CRRAMultiplicity.exhibitExcess p₂ = 0)
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ ((∀ t : ℕ, ∀ q : ↥(MaximumTheorem.simplex S),
            ∀ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                (A.E t) q,
              ∀ s : S, q.1 s ≤ (A.E t).qmin → 0 < x s)
          → ∀ t : ℕ, ∃ q : ↥(MaximumTheorem.simplex S),
              ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                  (A.E t) q,
                (∀ s : S, x s ≤ 0)
                  ∧ ∀ s : S, (A.E t).qmin < q.1 s)
```

### 351. `formal/StochasticCapstone.lean:739` — `no_complete_stochastic_claim`

- Verdict: unique
- Economy: StochasticCapstone [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem no_complete_stochastic_claim :
    (∀ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (sd : StochasticContextFromChoices.StochasticDerivedSelection
          (Fin 2) (Fin 1) Unit (Fin 1)) (s : Fin 2),
        (sd.sel s).L = 0 →
        ¬ StochasticContextFromChoices.PathwiseConsistent par b sd)
      ∧ (MarkovStationary.Law ComputeCapitalInvariantLaw.witnessLaw ∧
      InvariantLaws.Stationary
        (ComputeCapitalInvariantLaw.gridKernel
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid)
        ComputeCapitalInvariantLaw.witnessLaw ∧
      (∑ a, ComputeCapitalInvariantLaw.witnessLaw a
          * ComputeCapitalInvariantLaw.witnessPolicy a.1
            (ComputeCapitalInvariantLaw.witnessGrid.point a.2))
        = (∑ a, ComputeCapitalInvariantLaw.witnessLaw a
            * (ComputeTechnologyMarkovShocks.δcS
                ComputeCapitalInvariantLaw.witnessTech a.1
              * ComputeCapitalInvariantLaw.witnessGrid.point a.2))
          - ∑ a, ComputeCapitalInvariantLaw.witnessLaw a
              * ComputeCapitalInvariantLaw.roundingError
                ComputeCapitalInvariantLaw.witnessTech
                ComputeCapitalInvariantLaw.witnessPolicy
                ComputeCapitalInvariantLaw.witnessGrid a ∧
      ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1)
        < ComputeTechnologyMarkovShocks.δcS
            ComputeCapitalInvariantLaw.witnessTech 0
          * ComputeCapitalInvariantLaw.witnessGrid.point 1 ∧
      StochasticComputeCapitalPolicy.stepKc
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1) = 3 / 4 ∧
      StochasticComputeCapitalPolicy.stepKc
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1)
        < ComputeCapitalInvariantLaw.witnessGrid.point 1 ∧
      ComputeCapitalInvariantLaw.roundingError
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid (0, 0) = -1 / 4 ∧
      ComputeCapitalInvariantLaw.roundingError
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid (0, 1) = 1 / 4 ∧
      ¬ ∀ a : Fin 2 × Fin 2,
        StochasticComputeCapitalPolicy.stepKc
            ComputeCapitalInvariantLaw.witnessTech
            ComputeCapitalInvariantLaw.witnessPolicy a.1
            (ComputeCapitalInvariantLaw.witnessGrid.point a.2)
          = ComputeCapitalInvariantLaw.witnessGrid.point a.2)
      ∧ (∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
        (μ : ℕ → Fin 2 × Fin 1 → ℝ),
        (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
          InvariantLaws.Stationary
            (ComputeCapitalInvariantLaw.gridKernel
              ComputeCapitalInvariantLaw.witnessTech
              ComputeCapitalInvariantLaw.witnessPolicy (grid n))
            (μ n)) ∧
        (∀ n : ℕ, (∑ a, μ n a * (grid n).point a.2) = n) ∧
        ¬ ∃ L : ℝ, Filter.Tendsto
            (fun n => ∑ a, μ n a * (grid n).point a.2)
            Filter.atTop (nhds L))
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ (CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
          ∧ ∀ s : Fin 2,
            CaptureConcentration.herf
                (StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns s)
                  StochasticOwnershipLimit.luckStart) = 5 / 9
              ∧ 1 / 2 < CaptureConcentration.herf
                  (StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart)
              ∧ ∃ i : Fin 2,
                StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart i = 2 / 3)
      ∧ (∃ (g : ESCBookBudgetDynamics.GateParams)
          (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1))
          (st : ESCBookBudgetDynamics.DatedStocks (Fin 1)),
          ESCBookBudgetDynamics.GateValid g
            ∧ ESCBookBudgetDynamics.recognitionFraction g = 1 / 4
            ∧ st.cash = 0 ∧ st.escrow = 10
            ∧ ∀ D : ℝ, 0 ≤ D →
                (ESCBookBudgetDynamics.stepStocks
                  (ESCBookBudgetDynamics.recognitionFraction g)
                  { q with distributions := D } st).cash < 0)
```

### 352. `formal/StochasticEndogenousEquilibrium.lean:484` — `negative_zeros_not_equilibria`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: StochasticEndogenousEquilibrium
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_zeros_not_equilibria :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
      ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
      ∧ CRRAMultiplicity.exhibitExcess p₂ = 0
      ∧ CRRAMultiplicity.goodsExcess p₁ = p₁ / 2
      ∧ 0 < CRRAMultiplicity.goodsExcess p₁
      ∧ CRRAMultiplicity.goodsExcess p₂ = p₂ / 2
      ∧ 0 < CRRAMultiplicity.goodsExcess p₂
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
```

### 353. `formal/StochasticGovernedEconomy.lean:473` — `stationary_value_unique_joint`

- Verdict: unique
- Economy: StochasticGovernedEconomy [stationary]
- Assumptions: named hypotheses: hp

```lean
theorem stationary_value_unique_joint (d : Data S G I)
    (hβ : 0 ≤ d.beta) (hβ1 : d.beta < 1) (p : G → ℝ)
    (hp : ∀ (c : G), p c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : G → I → ℝ,
      V = MarkovGovernance.valueOp d.prop d.pay d.beta p V ∧
        (∀ W : G → I → ℝ,
          W = MarkovGovernance.valueOp d.prop d.pay d.beta p W →
            W = V) ∧
        ∀ V0 : G → I → ℝ,
          Filter.Tendsto
            (fun (n : ℕ) =>
              (MarkovGovernance.valueOp d.prop d.pay d.beta p)^[n] V0)
            Filter.atTop (nhds V)
```

### 354. `formal/StoneGearyComplements.lean:399` — `les_exists_unique`

- Verdict: unique
- Economy: StoneGearyComplements
- Assumptions: named hypotheses: hK, hW, hsub

```lean
theorem les_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W : ℝ} (hW : 0 < W) {β γ : J → ℝ} (hβ : ∀ j, 0 ≤ β j) (hβ1 : ∑ j, β j = 1)
    (hγ : ∀ j, 0 < γ j) (hγK : ∀ j, γ j < K j) (hsub : ∑ j, γ j ^ 2 / θ j ≤ W) :
    ∃! q, LESEq θ K W β γ q
```

### 355. `formal/StoneGearyComplements.lean:409` — `les_two_equilibria`

- Verdict: several / not unique
- Economy: StoneGearyComplements
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem les_two_equilibria :
    LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![1, 2] ∧
      LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![2, 1] ∧
      (![1, 2] : Fin 2 → ℝ) ≠ ![2, 1]
```

### 356. `formal/StorageCycle.lean:82` — `storage_path_exists_unique`

- Verdict: unique
- Economy: StorageCycle
- Assumptions: named hypotheses: hK, hc, hR, hpay, hKs, hcs, hS0

```lean
theorem storage_path_exists_unique [Nonempty Sx] [Nonempty Hh] {θ K c : J → ℝ} {R : Sx → J → ℝ}
    {π : Hh → Sx → ℝ} {ς β : Hh → ℝ} {τ b θs Ks cs : ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hc : ∀ j, 0 ≤ c j) (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) (hθs : 0 < θs) (hKs : 0 < Ks)
    (hcs : 0 ≤ cs) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hς : ∀ h, 0 ≤ ς h)
    (hς1 : ∑ h, ς h = 1) (hβ : ∀ h, 0 < β h) (hβb : ∀ h, β h ≤ b) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    let E := withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, Step E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, Step E (T t) (ω t) (T (t + 1))) → T = S
```

### 357. `formal/StorageCycle.lean:139` — `storage_path_exists_unique_witness`

- Verdict: unique (witness)
- Economy: StorageCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem storage_path_exists_unique_witness :
    ∃ E : Economy (Fin 2) (Option (Fin 1)) (Fin 1),
      (∀ s, E.R s none = 1) ∧
      (∀ s (j : Fin 1), E.R s (some j) = ![(0 : ℝ), 2] s) ∧
      E.R 0 none = 1 ∧ (∀ j : Fin 1, E.R 0 (some j) = 0) ∧
      (∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ => 1) ∧ ∀ t, Step E (S t) 0 (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ => 1) ∧ ∀ t, Step E (T t) 0 (T (t + 1))) → T = S) ∧
      ∀ x : Option (Fin 1) → ℝ, (∑ o, x o * E.R 0 o) = x none
```

### 358. `formal/StrategicIssuance.lean:223` — `fair_unique_one`

- Verdict: unique
- Economy: StrategicIssuance
- Assumptions: named hypotheses: hB, hBpos, h0, hh0

```lean
theorem fair_unique_one (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 < γ) (hB : ∑ j, b j = γ * p)
    (hBpos : 0 < ∑ j, b j) (h0 : I) (hh0 : b h0 / ∑ j, b j ≠ s h0) :
    (∀ h, PricedVote.transfer γ 1 V0 s b h = 0) ↔ p = V0
```

### 359. `formal/SubsystemSolutionsNeedNotCompose.lean:149` — `household_solvable`

- Verdict: unique
- Economy: SubsystemSolutionsNeedNotCompose
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem household_solvable (p : Bool) :
    ∃! a : Bool, a = householdAction p
```

### 360. `formal/SubsystemSolutionsNeedNotCompose.lean:157` — `firm_solvable`

- Verdict: unique
- Economy: SubsystemSolutionsNeedNotCompose
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem firm_solvable (q : Bool) :
    ∃! p : Bool, p = firmPrice q
```

### 361. `formal/SubsystemSolutionsNeedNotCompose.lean:165` — `issuance_solvable`

- Verdict: unique
- Economy: SubsystemSolutionsNeedNotCompose
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem issuance_solvable (a : Bool) :
    ∃! q : Bool, q = issuanceUnits a
```

### 362. `formal/SubsystemSolutionsNeedNotCompose.lean:229` — `subsystem_solutions_need_not_compose_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: SubsystemSolutionsNeedNotCompose
- Assumptions: named hypotheses: holdings

```lean
theorem subsystem_solutions_need_not_compose_NEGATIVE :
    (∀ p : Bool, ∃! a : Bool, a = householdAction p) ∧
    (∀ q : Bool, ∃! p : Bool, p = firmPrice q) ∧
    (∀ a : Bool, ∃! q : Bool, q = issuanceUnits a) ∧
    ((true = householdAction false ∧ false = firmPrice false) ∧
      (true = householdAction false
        ∧ true = issuanceUnits true) ∧
      (true = firmPrice true ∧ true = issuanceUnits true)) ∧
    (¬ ∃ a p q : Bool, CommonFixedPoint a p q) ∧
    ∀ (prices : Fin 1 → ℝ) (holdings : Unit → Fin 1 → ℝ),
      ¬ OverlapHeteroExistence.SelEq zeroProject zeroProject
          zeroProject zeroBelief zeroPayoff zeroSaving prices
          holdings
```

### 363. `formal/SubsystemSolutionsNeedNotCompose.lean:272` — `witness_concrete`

- Verdict: unique (witness)
- Economy: SubsystemSolutionsNeedNotCompose
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_concrete :
    householdAction false = true ∧ householdAction true = false ∧
    firmPrice true = true ∧ issuanceUnits true = true ∧
    (∃! a : Bool, a = householdAction false) ∧
    (∃! p : Bool, p = firmPrice true) ∧
    (∃! q : Bool, q = issuanceUnits true) ∧
    ((true = householdAction false ∧ false = firmPrice false) ∧
      (true = householdAction false
        ∧ true = issuanceUnits true) ∧
      (true = firmPrice true ∧ true = issuanceUnits true)) ∧
    ¬ ∃ a p q : Bool, CommonFixedPoint a p q
```

### 364. `formal/SupermodularFundCompetition.lean:920` — `existsUnique_isNashEquilibrium_prisonersDilemma`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem existsUnique_isNashEquilibrium_prisonersDilemma :
    ∃! x : Fin 2 → Fin 2, IsNashEquilibrium prisonersDilemmaPayoff x
```

### 365. `formal/SupermodularFundCompetition.lean:2233` — `IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: named hypotheses: hab, hgame, hcont, hbr, huniq

```lean
theorem IsSupermodularGameOn.tendsto_simultaneousBR_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (simultaneousBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br a) Filter.atTop (𝓝 xStar)
```

### 366. `formal/SupermodularFundCompetition.lean:2258` — `IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: named hypotheses: hab, hgame, hcont, hbr, huniq

```lean
theorem IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (simultaneousBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br b) Filter.atTop (𝓝 xStar)
```

### 367. `formal/SupermodularFundCompetition.lean:2349` — `IsSupermodularGameOn.tendsto_alternatingBR_of_unique`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: named hypotheses: hab, hgame, hcont, hbr, huniq

```lean
theorem IsSupermodularGameOn.tendsto_alternatingBR_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (alternatingBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br a) Filter.atTop (𝓝 xStar)
```

### 368. `formal/SupermodularFundCompetition.lean:2375` — `IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: named hypotheses: hab, hgame, hcont, hbr, huniq

```lean
theorem IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (alternatingBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br b) Filter.atTop (𝓝 xStar)
```

### 369. `formal/SupermodularFundCompetition.lean:3494` — `competing_funds_unique_br_convergence`

- Verdict: unique
- Economy: SupermodularFundCompetition [Equilibrium]
- Assumptions: named hypotheses: hab, hgame, hcont, hbr, huniq_br, huniq_ne

```lean
theorem competing_funds_unique_br_convergence {ι : Type*} [Finite ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i => Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j => Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j => Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j => Set.Icc (a j) (b j)) u i x (br x i))
    (huniq_br : ∀ x ∈ (Set.univ : Set ι).pi (fun j => Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j => Set.Icc (a j) (b j)) u i x z → z = br x i)
    (huniq_ne : ∀ x y, IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u x →
      IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u y → x = y) :
    ∃! xStar, IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u xStar ∧
      Tendsto (simultaneousBRSeq br a) atTop (𝓝 xStar) ∧
      Tendsto (simultaneousBRSeq br b) atTop (𝓝 xStar)
```

### 370. `formal/SuppliedConsistencyAudit.lean:645` — `crossing_price_unique`

- Verdict: unique
- Economy: SuppliedConsistencyAudit
- Assumptions: named hypotheses: hA, hK, hL

```lean
theorem crossing_price_unique (A α γ K L θe : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hθe : 0 < θe) :
    ∃! p : ℝ, 0 < p ∧
      θe = p * FirmOptimalComputeDemand.Cstar A α γ K L p
```

### 371. `formal/SuppliedConsistencyAudit.lean:829` — `crossing_price_unique_witness`

- Verdict: unique (witness)
- Economy: SuppliedConsistencyAudit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crossing_price_unique_witness :
    ∃! p : ℝ, 0 < p ∧
      (1 : ℝ) = p * FirmOptimalComputeDemand.Cstar 8 (1 / 4)
        (1 / 4) 1 (1 / 4) p
```

### 372. `formal/SupportedOwnershipUniqueness.lean:49` — `allocation_unique`

- Verdict: unique
- Economy: OwnershipSupported [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hstock, hsupport, hEq

```lean
theorem allocation_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar q : J → ℝ)
    (c : H → ℝ) (a : H → J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j)
    (hsupport : SupportsInitial D e a0 qstar)
    (hEq : IsEquilibrium D e a0 supply q c a) : c=e ∧ a=a0
```

### 373. `formal/SupportedOwnershipUniqueness.lean:101` — `price_and_allocation_unique`

- Verdict: unique
- Economy: OwnershipSupported [IsEq, Equilibrium]
- Assumptions: named hypotheses: he, ha0, hs, hstock, hsupport, hEq

```lean
theorem price_and_allocation_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar q : J → ℝ)
    (c : H → ℝ) (a : H → J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hs : ∀ j, 0 < supply j) (hstock : ∀ j, ∑ i, a0 i j=supply j)
    (hsupport : SupportsInitial D e a0 qstar)
    (hEq : IsEquilibrium D e a0 supply q c a) : q=qstar ∧ c=e ∧ a=a0
```

### 374. `formal/SupportedOwnershipUniqueness.lean:121` — `unique_supported_equilibrium`

- Verdict: unique
- Economy: OwnershipSupported [IsEq, Equilibrium, equilibrium]
- Assumptions: named hypotheses: he, ha0, hs, hstock, hq, hsupport

```lean
theorem unique_supported_equilibrium (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hs : ∀ j, 0 < supply j) (hstock : ∀ j, ∑ i, a0 i j=supply j)
    (hq : ∀ j, 0 < qstar j) (hsupport : SupportsInitial D e a0 qstar) :
    IsEquilibrium D e a0 supply qstar e a0 ∧
    ∀ q c a, IsEquilibrium D e a0 supply q c a → q=qstar ∧ c=e ∧ a=a0
```

### 375. `formal/SupportedOwnershipUniqueness.lean:176` — `unique_actual_market`

- Verdict: unique
- Economy: OwnershipSupported.CornerControl [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem unique_actual_market :
    IsEquilibrium D endowment initial supply qstar endowment initial ∧
    ∀ q c a, IsEquilibrium D endowment initial supply q c a →
      q=qstar ∧ c=endowment ∧ a=initial
```

### 376. `formal/SupportedOwnershipUniqueness.lean:237` — `unique_actual_market`

- Verdict: unique
- Economy: OwnershipSupported.InteriorControl [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem unique_actual_market :
    IsEquilibrium D endowment initial CornerControl.supply
      CornerControl.qstar endowment initial ∧
    ∀ q c a, IsEquilibrium D endowment initial CornerControl.supply q c a →
      q=CornerControl.qstar ∧ c=endowment ∧ a=initial
```

### 377. `formal/TangentMarketExistence.lean:131` — `response_exists_unique`

- Verdict: unique
- Economy: TangentMarketExistence
- Assumptions: named hypotheses: hlambda, hA, hsym, howner

```lean
theorem response_exists_unique
    (A : H → ((J → ℝ) →ₗ[ℝ] (J → ℝ))) (lambda : H → ℝ)
    (a0 gap force : H → J → ℝ) (total : J → ℝ)
    (hlambda : ∀ i, 0<lambda i)
    (hA : ∀ i v, v≠0 → 0<pair v (A i v))
    (hsym : ∀ i u v, pair u (A i v)=pair v (A i u))
    (howner : ∀ j, ∃ i, 0<a0 i j) :
    ∃! z, IsResponse A lambda a0 gap force total z
```

### 378. `formal/TangentMarketExistence.lean:182` — `physical_tangent_exists_unique`

- Verdict: unique
- Economy: TangentMarketExistence
- Assumptions: named hypotheses: he, ha0, hstock, hs

```lean
theorem physical_tangent_exists_unique (D : H → Data J S) (e : H → ℝ)
    (a0 : H → J → ℝ) (supply qstar : J → ℝ)
    (he : ∀ i, 0<e i) (ha0 : ∀ i j, 0≤a0 i j)
    (hstock : ∀ j, ∑ i, a0 i j=supply j) (hs : ∀ j, 0<supply j)
    (force : H → J → ℝ) (total : J → ℝ) :
    ∃! z, PhysicalResponse D e a0 qstar force total z
```

### 379. `formal/TiedSavers.lean:199` — `tie_fixed_unique`

- Verdict: unique
- Economy: TiedSavers [fixed]
- Assumptions: named hypotheses: hP, hl0, hl1, hk, hS, hf

```lean
theorem tie_fixed_unique (P : Finset I) (γ lam k : ℝ) (s : I → ℝ) (hP : P.Nonempty)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hk : 0 < k) (hS : 0 < ∑ j ∈ P, s j)
    (hf : stepK γ lam (tie P k) s = s) (i : I) :
    s i = if i ∈ P then eqs P γ lam else fl I γ lam
```

### 380. `formal/TransitionDividendLabour.lean:142` — `labour_transition_exists`

- Verdict: unique
- Economy: TransitionDividendLabour
- Assumptions: named hypotheses: hw

```lean
theorem labour_transition_exists [Nonempty I] {μ φ : I → ℝ}
    {w : ℕ → ℝ} {θ : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ t i, 0 ≤ θ t i) (t : ℕ) :
    ∃! L : ℝ, 0 < L ∧ DividendHours.supply (w t) μ φ (θ t) L = L
```

### 381. `formal/TransitionDividendLabour.lean:290` — `labour_transition_exists_witness`

- Verdict: unique (witness)
- Economy: TransitionDividendLabour
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem labour_transition_exists_witness :
    ∃! L : ℝ, 0 < L ∧ DividendHours.supply 1 (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 0) L = L
```

### 382. `formal/TransitionDividendLabour.lean:303` — `labour_transition_exists_negative_zero_mass`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: TransitionDividendLabour
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem labour_transition_exists_negative_zero_mass :
    ¬ ∃! L : ℝ, 0 < L ∧ DividendHours.supply 1 (fun _ : Fin 1 => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 0) L = L
```

### 383. `formal/TransitionJointEquilibriumPath.lean:117` — `transition_joint_equilibrium_path_PARTIAL`

- Verdict: unique
- Economy: TransitionJointEquilibriumPath [Equilibrium, equilibrium]
- Assumptions: named hypotheses: hl, hne

```lean
theorem transition_joint_equilibrium_path_PARTIAL {I : Type*}
    [Fintype I] (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) (hμ : ∀ i, 0 < e.μ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (hne : e.K0 ≠ Ks)
    {β : ℝ} (hβ : 0 < β) (_hβ1 : β < 1)
    (θ : ℕ → I → ℝ) (hθ : ∀ t i, 0 ≤ θ t i) :
    InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
        (IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.Lp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.rp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.γp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.ℓp e.μ e.m e.φ e.A e.α e.s e.δ e.K0)
        (IntegratedFinite.xp e.μ e.m e.φ e.κ e.A e.α e.s e.δ e.lam
          e.K0 e.x0) ∧
      ¬ (∀ t, IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t
          = e.K0) ∧
      (∀ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ' x' : ℕ → I → ℝ,
        InfiniteEquilibrium.InfEq e.μ e.m e.φ e.κ e.A e.α e.s e.δ
            e.lam K' L' w' r' γ' ℓ' x' →
        K' 0 = e.K0 → x' 0 = e.x0 →
        K' = IntegratedFinite.Kp e.μ e.m e.φ e.A e.α e.s e.δ e.K0) ∧
      (∀ t, OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
            (t + 1)
          = (e.α * β - (1 - β) * (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t
              / OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                  (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                    t))
            * OwnerSavingPath.Yk e.μ e.m e.φ e.A e.α
                (OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0 t)
            + (1 - e.δ)
              * OwnerSavingPath.Ko e.μ e.m e.φ e.A e.α β e.δ e.K0
                  t) ∧
      ∀ t, ∃! L : ℝ, 0 < L ∧
        DividendHours.supply
          (IntegratedFinite.wp e.μ e.m e.φ e.A e.α e.s e.δ e.K0 t)
          e.μ e.φ (θ t) L = L
```

### 384. `formal/TransitionJointEquilibriumPath.lean:192` — `witness_concrete`

- Verdict: unique (witness)
- Economy: TransitionJointEquilibriumPath
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_concrete :
    ∃! L : ℝ, 0 < L ∧
      DividendHours.supply ((fun _ : ℕ => (2 : ℝ)) 0)
        (1 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
        ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) 0) L = L
```

### 385. `formal/TwoHouseholdJoint.lean:137` — `fixed_unique`

- Verdict: unique
- Economy: TwoHouseholdJoint [fixed]
- Assumptions: named hypotheses: hl1, hb1, hb2, hx0, hx1, hy0, hy1, hFx, hFy

```lean
theorem fixed_unique {γ lam b1 b2 x y : ℝ} (hγ : 0 < γ) (hl1 : lam < 1) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hFx : F γ lam b1 b2 x = x) (hFy : F γ lam b1 b2 y = y) : x = y
```

### 386. `formal/TwoHouseholdJoint.lean:208` — `path_converges_unique`

- Verdict: unique
- Economy: TwoHouseholdJoint
- Assumptions: named hypotheses: hl0, hl1, hb1, hb2

```lean
theorem path_converges_unique {γ lam b1 b2 : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F γ lam b1 b2 L = L ∧
      ∀ x0, 0 ≤ x0 → x0 ≤ 1 → Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L)
```

### 387. `formal/TwoHouseholdJoint.lean:221` — `path_converges_unique_witness`

- Verdict: unique (witness)
- Economy: TwoHouseholdJoint
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem path_converges_unique_witness :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F 1 (1 / 2) (1 / 4) (1 / 2) L = L ∧
      ∀ x0, 0 ≤ x0 → x0 ≤ 1 →
        Tendsto (path 1 (1 / 2) (1 / 4) (1 / 2) x0) atTop (𝓝 L)
```

### 388. `formal/TwoHouseholdJoint.lean:235` — `path_converges_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: TwoHouseholdJoint
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem path_converges_unique_NEGATIVE :
    ¬ ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F 1 1 (1 / 4) (1 / 2) L = L ∧
      ∀ x0, 0 ≤ x0 → x0 ≤ 1 →
        Tendsto (path 1 1 (1 / 4) (1 / 2) x0) atTop (𝓝 L)
```

### 389. `formal/UnequalPatienceLimit.lean:269` — `limit_no_grant_unique_max`

- Verdict: unique
- Economy: UnequalPatienceLimit [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem limit_no_grant_unique_max
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t j) atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) atTop (𝓝 1) ∧
    ∀ j t, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i =
      (par.βi j / par.βi i) ^ t * (x0 j / x0 i)
```

### 390. `formal/UniquenessBoundaries.lean:257` — `fixed_unique_anti_multi`

- Verdict: unique
- Economy: UniquenessBoundaries [fixed]
- Assumptions: named hypotheses: hanti, hsub, hV, hW, hVf, hWf

```lean
theorem fixed_unique_anti_multi {S : Type*} [Fintype S] [Nonempty S]
    {Φ : (S → ℝ) → (S → ℝ)}
    (hanti : ∀ V W : S → ℝ, V ≤ W → Φ W ≤ Φ V)
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∀ s, μ * Φ (μ • V) s < Φ V s)
    {V W : S → ℝ} (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s)
    (hVf : Φ V = V) (hWf : Φ W = W) : V = W
```

### 391. `formal/UniquenessConditionsJoint.lean:59` — `joint_uniqueness_conditions_PARTIAL`

- Verdict: unique
- Economy: UniquenessConditionsJoint
- Assumptions: named hypotheses: hA, hk, hk', hR, hR', hL, hL'

```lean
theorem joint_uniqueness_conditions_PARTIAL
    (α A β δ φ Lw k L k' L' : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hφ : 0 < φ) (hk : 0 < k) (hk' : 0 < k')
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hR' : β * DepreciationGolden.rgross α A δ k' = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (hL' : L' = Lw + LabourChoice.lstar (WageGrant.wage α A k')
      ((DepreciationGolden.rgross α A δ k' - 1) * k' * L') φ) :
    k = k' ∧ L = L'
```

### 392. `formal/UniquenessConditionsJoint.lean:78` — `equal_fractions_full_sale_not_unique_NEGATIVE`

- Verdict: several / not unique (NEGATIVE)
- Economy: UniquenessConditionsJoint [Simplex]
- Assumptions: named hypotheses: hc, hy, hz, hyz

```lean
theorem equal_fractions_full_sale_not_unique_NEGATIVE {I : Type*}
    [Fintype I] (γ' c : ℝ) (hγ' : 0 ≤ γ') (hc : 0 < c)
    (y z : I → ℝ) (hy : VotedOwnership.Simplex y)
    (hz : VotedOwnership.Simplex z) (hyz : y ≠ z) :
    ConstrainedShares.stepK γ' 1 (fun _ => c) y = y ∧
    ConstrainedShares.stepK γ' 1 (fun _ => c) z = z ∧ y ≠ z
```

### 393. `formal/UniquenessMultiplicity.lean:45` — `uniqueness_multiplicity_PARTIAL`

- Verdict: several or mixed (unsure)
- Economy: UniquenessMultiplicity [Equilibrium]
- Assumptions: named hypotheses: hl

```lean
theorem uniqueness_multiplicity_PARTIAL {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    EndToEnd.UniqueEquilibrium e ∧ EndToEnd.StationaryUnique e
```

### 394. `formal/UniquenessMultiplicityDichotomy.lean:118` — `conditional_economic_uniqueness`

- Verdict: unique
- Economy: UniquenessMultiplicityDichotomy [Equilibrium]
- Assumptions: named hypotheses: hl, hA, hk, hk', hR, hR', hL, hL'

```lean
theorem conditional_economic_uniqueness {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1)
    (α A β δ φ Lw k L k' L' : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hφ : 0 < φ) (hk : 0 < k) (hk' : 0 < k')
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hR' : β * DepreciationGolden.rgross α A δ k' = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (hL' : L' = Lw + LabourChoice.lstar (WageGrant.wage α A k')
      ((DepreciationGolden.rgross α A δ k' - 1) * k' * L') φ) :
    EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.StationaryUnique e ∧ k = k' ∧ L = L'
```

### 395. `formal/UniquenessMultiplicityDichotomy.lean:144` — `multiplicity_two_equilibria_ranked`

- Verdict: several / not unique
- Economy: UniquenessMultiplicityDichotomy [Equilibrium]
- Assumptions: named hypotheses: hcost, hlone, hfull

```lean
theorem multiplicity_two_equilibria_ranked {I : Type*} [Fintype I]
    [Nonempty I] [DecidableEq I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => true) ∧
      (fun _ : I => false) ≠ (fun _ : I => true) ∧
      WelfareComparison.ParetoDominates (ι := I)
        (CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => true))
        (CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => false)) ∧
      (∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => false) i)
        < ∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB
            (fun _ => true) i
```

### 396. `formal/UniquenessMultiplicityDichotomy.lean:239` — `canonical_tuple_multiplicity`

- Verdict: several / not unique
- Economy: UniquenessMultiplicityDichotomy [JointEquilibrium, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem canonical_tuple_multiplicity :
    ∃ z z' : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z ∧
        CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z' ∧ z ≠ z' ∧
        ∀ t, (z t).ballot = (z t).x ∧ (z' t).ballot = (z' t).x ∧
          ∑ i, (z t).kappaS i
            = (1 / 3 : ℝ) ∧
          ∑ i, (z' t).kappaS i
            = (1 / 3 : ℝ)
```

### 397. `formal/VerificationAtlas.lean:94` — `g01_unique_output`

- Verdict: unique (alias)
- Economy: VerificationAtlas
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
alias g01_unique_output := ProductiveNetwork.leontief_unique
alias g04_error_bound := ErrorBounds.a_posteriori
alias g05_interval := IntervalParameters.steady_capacity_mem
alias g06_refinement := SoftwareRefinement.wfImpl_eq

/-- Witness (Stage 1099): the indexed boundary `n22_no_dominance` applied by
name with pooled shares `μ1 = 1 / 4` and `μ2 = 1 / 2`, payout `T = 10` and
`N = 2` holders; every hypothesis is checked. -/
theorem witness_n22_no_dominance :
    (1 / 4 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) < 2 ∧
    ((1 / 4 : ℝ) * 10 / 2 < (1 / 2) * 10 / 2 ∧
      (1 - (1 / 2 : ℝ)) * 10 < (1 - 1 / 4) * 10)
```

### 398. `formal/VoluntaryPrimaryMarket.lean:138` — `clearing_price_unique`

- Verdict: unique
- Economy: VoluntaryPrimaryMarket [clearing]
- Assumptions: named hypotheses: hp, hq, hpc, hqc

```lean
theorem clearing_price_unique (P : Plan) (H : I → Household) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpc : aggregate H p = supply P)
    (hqc : aggregate H q = supply P) : p = q
```

### 399. `formal/VoluntaryPrimaryMarket.lean:195` — `actual_formation_unique`

- Verdict: unique
- Economy: VoluntaryPrimaryMarket [Equilibrium]
- Assumptions: named hypotheses: ha, hb

```lean
theorem actual_formation_unique (P : Plan) (H : I → Household) {p q : ℝ}
    {a b : I → ℝ} (ha : Equilibrium P H p a) (hb : Equilibrium P H q b) :
    p = q ∧ a = b
```

### 400. `formal/VotedCycle.lean:154` — `vpath_exists_unique`

- Verdict: unique
- Economy: VotedCycle
- Assumptions: named hypotheses: hz, hS0

```lean
theorem vpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, VStep E z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, VStep E z γ (T t) (ω t) (T (t + 1))) → T = S
```

### 401. `formal/VotedCycle.lean:226` — `vpath_exists_unique_witness`

- Verdict: unique (witness)
- Economy: VotedCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem vpath_exists_unique_witness :
    (∀ h s, 0 < (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ)) h s) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (4 : ℝ)) h) ∧
      ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
          ∀ t, VStep witnessEconomy
            (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
            (fun _ : Fin 1 => (1 : ℝ)) (S t)
            ((fun _ : ℕ => (0 : Fin 2)) t) (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
            ∀ t, VStep witnessEconomy
              (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
              (fun _ : Fin 1 => (1 : ℝ)) (T t)
              ((fun _ : ℕ => (0 : Fin 2)) t) (T (t + 1))) → T = S
```

### 402. `formal/VotedCycle.lean:256` — `vpath_exists_unique_NEGATIVE`

- Verdict: unique (NEGATIVE)
- Economy: VotedCycle
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem vpath_exists_unique_NEGATIVE :
    (∀ h s, 0 < (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ)) h s) ∧
      ¬ (∀ h, 0 < (fun _ : Fin 1 => (-1 : ℝ)) h) ∧
      (∀ h, 0 < (fun _ : Fin 1 => (4 : ℝ)) h) ∧
      ¬ ∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
          ∀ t, VStep witnessEconomy
            (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
            (fun _ : Fin 1 => (-1 : ℝ)) (S t)
            ((fun _ : ℕ => (0 : Fin 2)) t) (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ : Fin 1 => (4 : ℝ)) ∧
            ∀ t, VStep witnessEconomy
              (fun _ : Fin 1 => fun _ : Fin 2 => (1 / 2 : ℝ))
              (fun _ : Fin 1 => (-1 : ℝ)) (T t)
              ((fun _ : ℕ => (0 : Fin 2)) t) (T (t + 1))) → T = S
```

### 403. `formal/VotedPricedIssuance.lean:67` — `price_unique`

- Verdict: unique
- Economy: PricedVote
- Assumptions: named hypotheses: hl, hp

```lean
theorem price_unique (γ lam p : ℝ) (b : I → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hp : p * (lam * γ) = ∑ j, b j) : p = clearPrice γ lam b
```

### 404. `formal/WelfareSelectionMultiplicityRanking.lean:75` — `pareto_ranked_multiplicity`

- Verdict: several / not unique
- Economy: WelfareSelectionMultiplicityRanking [Equilibrium]
- Assumptions: named hypotheses: hcost, hlone, hfull

```lean
theorem pareto_ranked_multiplicity {I : Type*} [Fintype I]
    [Nonempty I] [DecidableEq I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB (fun _ => false) ∧
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB (fun _ => true) ∧
    WelfareComparison.ParetoDominates (ι := I)
      (CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => true))
      (CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => false)) ∧
    (∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => false) i)
      < ∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => true) i
```

### 405. `formal/WelfareSelectionMultiplicityRanking.lean:111` — `selection_not_canonical_NEGATIVE`

- Verdict: several or mixed (unsure) (NEGATIVE)
- Economy: WelfareSelectionMultiplicityRanking
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem selection_not_canonical_NEGATIVE :
    ¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0
```


## Table B. Ownership shares in the long run


### 1. `formal/AIAgentMisalignmentEquilibrium.lean:82` — `collusion_raises_concentration`

- Verdict: concentration / vanishing share
- Economy: AIAgentMisalignmentEquilibrium
- Assumptions: named hypotheses: ha, hb

```lean
theorem collusion_raises_concentration {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b ∧
    a ^ 2 + b ^ 2 < (a + b) ^ 2
```

### 2. `formal/ArrowDebreuCapstone.lean:356` — `budget_lhc`

- Verdict: long-run share (unsure)
- Economy: MaximumTheorem
- Assumptions: named hypotheses: hy, hq

```lean
theorem budget_lhc (M : ℝ) (ω : S → ℝ) (hω : ∀ s, 0 < ω s) (p : ↥(simplex S))
    (y : S → ℝ) (hy : y ∈ budget M ω p.1) (q : ℕ → ↥(simplex S))
    (hq : Tendsto q atTop (𝓝 p)) :
    ∃ w : ℕ → (S → ℝ), (∀ n, w n ∈ budget M ω (q n).1) ∧ Tendsto w atTop (𝓝 y)
```

### 3. `formal/AutomationOwnership.lean:120` — `universal_issuance_converges`

- Verdict: share limit / convergence
- Economy: AutomationOwnership
- Assumptions: named hypotheses: hg

```lean
theorem universal_issuance_converges (g σ c x0 : ℝ) (hg : 0 < g) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) : Tendsto (shareAt g σ c x0) atTop (𝓝 c)
```

### 4. `formal/AutomationOwnership.lean:136` — `witness_universal_issuance_and_income_total`

- Verdict: secondary / bundle (unsure direct)
- Economy: AutomationOwnership
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_universal_issuance_and_income_total :
    Tendsto (shareAt 1 (1 / 2) (1 / 2) 0) atTop (𝓝 (1 / 2)) ∧
    (∑ h, income ![1 / 2, 1 / 2] ![1 / 4, 3 / 4] 100 (1 / 4) h) = 100
```

### 5. `formal/AutomationOwnership.lean:148` — `universal_issuance_converges_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: AutomationOwnership
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem universal_issuance_converges_NEGATIVE :
    ¬ Tendsto (shareAt 1 0 (1 / 2) 0) atTop (𝓝 (1 / 2))
```

### 6. `formal/AutonomousCapitalOwnershipDynamics.lean:45` — `headline_bridge`

- Verdict: secondary / bundle (unsure direct)
- Economy: AutonomousCapitalOwnershipDynamics
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge :
    ∀ (g σ c x0 : ℝ),
  0 < g → 0 < σ → σ ≤ 1 → Filter.Tendsto (AutomationOwnership.shareAt g σ c x0) Filter.atTop (nhds c)
```

### 7. `formal/AutonomousCapitalOwnershipDynamics.lean:86` — `pro_rata_frozen_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: AutonomousCapitalOwnershipDynamics
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem pro_rata_frozen_NEGATIVE :
    (0 : ℝ) < 1 ∧ ¬ (0 : ℝ) < 0 ∧ (0 : ℝ) ≤ 1 ∧
      (∀ t : ℕ, AutomationOwnership.shareAt 1 0 (1 / 4) 0 t = 0) ∧
      ¬ Filter.Tendsto (AutomationOwnership.shareAt 1 0 (1 / 4) 0)
          Filter.atTop (nhds (1 / 4))
```

### 8. `formal/AutonomousCapitalOwnershipDynamics.lean:111` — `headline_bridge_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: AutonomousCapitalOwnershipDynamics
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      Filter.Tendsto (AutomationOwnership.shareAt 1 (1 / 2) (1 / 4) 0)
        Filter.atTop (nhds (1 / 4))
```

### 9. `formal/BirkhoffBounded.lean:275` — `shares_ergodic`

- Verdict: ergodic / almost-sure share
- Economy: BirkhoffBounded
- Assumptions: named hypotheses: hT, herg, hG, hgmin, hGb, hE, hx0, hek, hgap

```lean
theorem shares_ergodic [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) {G : Ω → H → ℝ}
    (hG : ∀ h, Measurable fun ω => G ω h) {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t h, 0 ≤ E ω t h)
    {x0 : H → ℝ} (hx0 : ∀ h, 0 < x0 h) {h k : H} (hek : ∀ ω t, E ω t k = 0)
    (hgap : ∫ ω, Real.log (G ω k) ∂μ < ∫ ω, Real.log (G ω h) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0)
```

### 10. `formal/BirkhoffBounded.lean:317` — `shares_ergodic_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: BirkhoffBounded
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_ergodic_witness :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
          ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
          / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
              (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0)
        atTop (𝓝 0)
```

### 11. `formal/BirkhoffBounded.lean:359` — `shares_ergodic_hgap_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: BirkhoffBounded
- Assumptions: named hypotheses: h

```lean
theorem shares_ergodic_hgap_drop_NEGATIVE :
    MeasurePreserving id (Measure.dirac ()) (Measure.dirac ()) ∧
      Ergodic id (Measure.dirac ()) ∧
      (∀ h : Fin 2, Measurable fun ω : Unit =>
        (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h) ∧
      0 < (1 : ℝ) ∧
      (∀ (ω : Unit) (h : Fin 2),
        (1 : ℝ) ≤ (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h
          ∧ (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h ≤ 2) ∧
      (∀ (ω : Unit) (t : ℕ) (h : Fin 2),
        0 ≤ (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t h) ∧
      (∀ h : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) h) ∧
      (∀ (ω : Unit) (t : ℕ),
        (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t 1 = (0 : ℝ)) ∧
      ¬ (∫ ω : Unit, Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
            ∂(Measure.dirac ())
          < ∫ ω : Unit, Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)
              ∂(Measure.dirac ())) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()),
          Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
              (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
              / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
                  (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
                  ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0)
            atTop (𝓝 0)
```

### 12. `formal/BirkhoffNonErgodic.lean:271` — `shares_nonergodic`

- Verdict: ergodic / almost-sure share
- Economy: BirkhoffNonErgodic
- Assumptions: named hypotheses: hT, hG, hgmin, hGb, hE, hx0, hek, hgap

```lean
theorem shares_nonergodic (hT : MeasurePreserving T μ μ) {G : Ω → H → ℝ}
    (hG : ∀ h, Measurable fun ω => G ω h) {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t h, 0 ≤ E ω t h)
    {x0 : H → ℝ} (hx0 : ∀ h, 0 < x0 h) {h k : H} (hek : ∀ ω t, E ω t k = 0)
    (hgap : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A =ᵐ[μ] A → 0 < μ A →
      ∫ ω in A, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0)
```

### 13. `formal/BirkhoffNonErgodic.lean:342` — `shares_nonergodic_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: BirkhoffNonErgodic
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_nonergodic_witness :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
          ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
          / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0)
```

### 14. `formal/BirkhoffNonErgodic.lean:376` — `shares_nonergodic_hgap_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: BirkhoffNonErgodic
- Assumptions: named hypotheses: h

```lean
theorem shares_nonergodic_hgap_drop_NEGATIVE :
    MeasurePreserving id (Measure.dirac ()) (Measure.dirac ()) ∧
      (∀ h : Fin 2, Measurable fun ω : Unit => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h) ∧
      0 < (1 : ℝ) ∧
      (∀ (ω : Unit) (h : Fin 2), (1 : ℝ) ≤ (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h
        ∧ (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω h ≤ 2) ∧
      (∀ (ω : Unit) (t : ℕ) (h : Fin 2), 0 ≤ (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t h) ∧
      (∀ h : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) h) ∧
      (∀ (ω : Unit) (t : ℕ), (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t 1 = (0 : ℝ)) ∧
      ¬ (∀ A : Set Unit, MeasurableSet A
          → id ⁻¹' A =ᵐ[Measure.dirac ()] A → 0 < Measure.dirac () A
          → ∫ ω in A, (Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
              - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) ∂(Measure.dirac ()) < 0) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()),
          Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
              (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
              / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
                  ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0)
```

### 15. `formal/BoundedMixedLimit.lean:359` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: BoundedMixedLimit
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_tendsto [Nonempty H] (hg : Bounded g lam L gmin gmax) {u : H → ℝ}
    (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 16. `formal/BoundedMixedLimit.lean:469` — `risk_share_tendsto`

- Verdict: share limit / convergence
- Economy: BoundedMixedLimit
- Assumptions: named hypotheses: hv, hl0, hl1, hpos

```lean
theorem risk_share_tendsto [Nonempty H] {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => θ * k / (κ + v * k ^ 2)) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 17. `formal/BoundedMixedLimit.lean:475` — `power_share_tendsto`

- Verdict: share limit / convergence
- Economy: BoundedMixedLimit
- Assumptions: named hypotheses: hb, hr, hl0, hl1, hcond, hpos

```lean
theorem power_share_tendsto [Nonempty H] {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hcond : lam * ((1 / lam) ^ r - 1) < 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 18. `formal/BoundedMixedLimit.lean:488` — `share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: BoundedMixedLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_witness :
    Bounded (fun k => 1 * k / (1 + 2 * k ^ 2)) (1 / 2) 1
        (1 * (1 / 2) / (1 + 2)) (1 / 1) ∧
      (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧
      Tendsto (fun t => x ((gstep (fun k => 1 * k / (1 + 2 * k ^ 2)) (1 / 2))^[t]
          (![1, 3] : Fin 2 → ℝ)) 0) atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 19. `formal/BoundedMixedLimit.lean:507` — `share_tendsto_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: BoundedMixedLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_NEGATIVE :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧
      ¬ (∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → 1 / 2 ≤ (fun _ : ℝ => (0 : ℝ)) a) ∧
      (∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → (fun _ : ℝ => (0 : ℝ)) a ≤ 1) ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) * (1 - 1 / 2) < 1 ∧
      (∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 →
        (fun _ : ℝ => (0 : ℝ)) b * a ≤
          (fun _ : ℝ => (0 : ℝ)) a * (a + 1 * (b - a))) ∧
      (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun _ : ℝ => (0 : ℝ)) (1 / 2))^[t]
          (![1, 3] : Fin 2 → ℝ)) 0) atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 20. `formal/BridgeCapstone.lean:176` — `bridge_predictions`

- Verdict: long-run share (unsure)
- Economy: BridgeCapstone
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem bridge_predictions :
    (∀ own land sought output : ℝ, 0 < land → 0 < output →
      (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
        ComparativeStaticsCollateral.investmentAtRequirement
            own req₂ land sought
          ≤ ComparativeStaticsCollateral.investmentAtRequirement
            own req₁ land sought) ∧
      (∀ χ₁ χ₂ : ℝ, χ₁ < χ₂ →
        own + χ₂ * land ≤ sought → 0 ≤ own + χ₁ * land →
        CollateralConstraint.investmentR1At own χ₁ land sought
          < CollateralConstraint.investmentR1At own χ₂ land
            sought) ∧
      (∀ χ₁ χ₂ : ℝ, 0 ≤ sought →
        sought ≤ own + χ₁ * land → sought ≤ own + χ₂ * land →
        CollateralConstraint.investmentR1At own χ₁ land sought
          = CollateralConstraint.investmentR1At own χ₂ land
            sought) ∧
      (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
        (ObservableMap.observableMap
            (ComparativeStaticsCollateral.quantitiesAt
              own req₂ land sought output)).investmentRate
          ≤ (ObservableMap.observableMap
              (ComparativeStaticsCollateral.quantitiesAt
                own req₁ land sought output)).investmentRate)) ∧
    (∀ a Rg : ℝ, 1 / 2 ≤ a → a ≤ 1 → 0 < Rg →
      MonotoneOn (fun g =>
          ObservableMap.topShare
            (ComparativeStaticsConcentration.successorShares
              a Rg g))
          (Set.Ici 0) ∧
      (a < 1 → ∀ g : ℝ, 0 < g →
        ObservableMap.topShare
            (ComparativeStaticsConcentration.successorShares
              a Rg 0)
          < ObservableMap.topShare
              (ComparativeStaticsConcentration.successorShares
                a Rg g)) ∧
      (∀ g : ℝ, 0 < g →
        Filter.Tendsto
          (ComparativeStaticsConcentration.lenderSharePath
            a Rg g)
          Filter.atTop (nhds 1))) ∧
    (∀ own χ sought output : ℝ, 0 < χ → 0 < output →
      (∀ land land' : ℝ, land ≤ land' →
        CollateralConstraint.investmentR1At own χ land sought
          ≤ CollateralConstraint.investmentR1At own χ land'
            sought) ∧
      (∀ land land' : ℝ, own + χ * land' ≤ sought →
        0 ≤ own + χ * land → land < land' →
        ComparativeStaticsRevaluation.response
            own χ land land' sought
          = χ * (land' - land)) ∧
      (∀ land land' : ℝ, 0 ≤ sought →
        sought ≤ own + χ * land → land ≤ land' →
        ComparativeStaticsRevaluation.response
            own χ land land' sought = 0) ∧
      (∀ land land' : ℝ, own + χ * land' ≤ sought →
        0 ≤ own + χ * land → land < land' →
        (ObservableMap.observableMap
            (ComparativeStaticsRevaluation.quantitiesAtLand
              own χ land sought output)).investmentRate
          < (ObservableMap.observableMap
              (ComparativeStaticsRevaluation.quantitiesAtLand
                own χ land' sought output)).investmentRate)) ∧
    (∀ desired land rho₁ rho₂ : ℝ, 0 < land → 0 < rho₁ →
      rho₁ < rho₂ → land / rho₁ ≤ desired →
      ParameterBounds.collateralInvestment desired land rho₂
        < ParameterBounds.collateralInvestment desired land
          rho₁) ∧
    (∀ s Rg Rd₁ Rd₂ : ℝ, 0 < s → s < 1 → 0 < Rg → 0 < Rd₁ →
      Rd₁ < Rd₂ →
      ParameterBounds.lenderShare s Rd₁ Rg
        < ParameterBounds.lenderShare s Rd₂ Rg) ∧
    (∀ desired chi land₁ land₂ : ℝ, 0 < chi → land₁ < land₂ →
      chi * land₂ ≤ desired →
      ParameterBounds.revaluationInvestment desired chi land₁
        < ParameterBounds.revaluationInvestment desired chi
          land₂) ∧
    (∀ gamma : ℝ, gamma < 1 →
      ParameterBounds.elasticity gamma < 0) ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy ∧
    IdentificationLimits.r0Economy.regime
        = IdentificationLimits.Regime.R0 ∧
    IdentificationLimits.r1Economy.regime
        = IdentificationLimits.Regime.R1 ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r0Economy
      = IdentificationLimits.regimeObservables
          IdentificationLimits.r1Economy
```

### 21. `formal/BudgetLHCGeneral.lean:6` — `needed`

- Verdict: long-run share (unsure)
- Economy: BudgetLHCGeneral [Simplex]
- Assumptions: named hypotheses: hWcont, hWnn, hpn, hWpos, hcbox, hcbudget

```lean
lemma needed to let household demand respond to profit income `W(p) = p·ω + θ·π(p)`.
A faithful generalization of `GEOverlap.budget_lower_hemicontinuous` (same proof, `W` for
`∑ p·ω`).
-/

noncomputable section
open scoped BigOperators
open GEOverlap

namespace ProfitCapstone

theorem budget_lhc_general {S : Type*} [Fintype S]
    (M : ℝ) (W : priceSimplex S → ℝ) (hWcont : Continuous W) (hWnn : ∀ q, 0 ≤ W q)
    (p : priceSimplex S) (pn : ℕ → priceSimplex S)
    (hpn : Filter.Tendsto pn Filter.atTop (nhds p))
    (hWpos : 0 < W p)
    (c : S → ℝ) (hcbox : ∀ s, c s ∈ Set.Icc (0:ℝ) M)
    (hcbudget : ∑ s, (p : S → ℝ) s * c s ≤ W p) :
    ∃ cn : ℕ → (S → ℝ),
      (∀ n, (∀ s, cn n s ∈ Set.Icc (0:ℝ) M) ∧
        ∑ s, ((pn n : S → ℝ)) s * cn n s ≤ W (pn n)) ∧
      Filter.Tendsto cn Filter.atTop (nhds c)
```

### 22. `formal/BudgetLHCGeneral.lean:17` — `budget_lhc_general`

- Verdict: long-run share (unsure)
- Economy: ProfitCapstone [Simplex]
- Assumptions: named hypotheses: hWcont, hWnn, hpn, hWpos, hcbox, hcbudget

```lean
theorem budget_lhc_general {S : Type*} [Fintype S]
    (M : ℝ) (W : priceSimplex S → ℝ) (hWcont : Continuous W) (hWnn : ∀ q, 0 ≤ W q)
    (p : priceSimplex S) (pn : ℕ → priceSimplex S)
    (hpn : Filter.Tendsto pn Filter.atTop (nhds p))
    (hWpos : 0 < W p)
    (c : S → ℝ) (hcbox : ∀ s, c s ∈ Set.Icc (0:ℝ) M)
    (hcbudget : ∑ s, (p : S → ℝ) s * c s ≤ W p) :
    ∃ cn : ℕ → (S → ℝ),
      (∀ n, (∀ s, cn n s ∈ Set.Icc (0:ℝ) M) ∧
        ∑ s, ((pn n : S → ℝ)) s * cn n s ≤ W (pn n)) ∧
      Filter.Tendsto cn Filter.atTop (nhds c)
```

### 23. `formal/ClosedLoop.lean:49` — `closed_loop`

- Verdict: long-run share (unsure)
- Economy: ClosedLoop [Simplex]
- Assumptions: named hypotheses: hA, htop, hl0, hl1, hs0, hi0

```lean
theorem closed_loop {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ γ lam : ℝ)
    (β s0 : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ0 : 0 ≤ δ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y : I → ℝ := fun _ => wage α A K / (Fintype.card I : ℝ)
    -- households: optimal plans that hold the capital
    (((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- ownership from those choices
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) ∧
    (∀ i, i ≠ i0 → issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ))) ∧
    -- goods: consumption is output less replacement
    (∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K) ∧
    -- reinvestment: the stock is rebuilt
    (1 - δ) * K + (A * K ^ α - ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i)) = K
```

### 24. `formal/ClosedLoopLabour.lean:51` — `closed_loop_labour`

- Verdict: long-run share (unsure)
- Economy: ClosedLoopLabour [Simplex]
- Assumptions: named hypotheses: hA, htop, hsum, hl0, hl1, hs0, hi0

```lean
theorem closed_loop_labour {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (α A δ γ lam : ℝ) (β ℓ s0 : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hδ0 : 0 ≤ δ) (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0)
    (hℓ : ∀ i, 0 < ℓ i) (hsum : ∑ i, ℓ i = 1)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y : I → ℝ := fun i => ℓ i * wage α A K
    -- households: optimal plans that hold the capital
    ((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- ownership from those choices, equal issuance
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    -- ownership from those choices, labour-weighted issuance
    (∀ t, pathL γ lam ℓ (kappa R K y i0) s0 (t + 1) =
      issueL γ lam ℓ (fun i => if i = i0 then 1 else 0)) ∧
    (∀ i, i ≠ i0 → issueL γ lam ℓ (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ * ℓ i / (1 + γ)) ∧
    -- goods: consumption is output less replacement
    (∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K) ∧
    -- reinvestment: the stock is rebuilt
    (1 - δ) * K + (A * K ^ α - ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i)) = K
```

### 25. `formal/ComparativeConstitutionalEconomics.lean:443` — `concentration_comparison`

- Verdict: concentration / vanishing share
- Economy: ComparativeConstitutionalEconomics
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_comparison (s : ConstitutionSystem) :
    (s.concentratedConcentration - s.broadConcentration =
      differenceOf s.concentratedConcentration s.broadConcentration) ∧
    (0 < s.concentratedConcentration - s.broadConcentration ↔
      s.broadConcentration < s.concentratedConcentration) ∧
    (0 < s.concentratedConcentration →
      (ratioOf s.broadConcentration s.concentratedConcentration < 1 ↔
        s.broadConcentration < s.concentratedConcentration)) ∧
    (s.broadConcentration = s.concentratedConcentration -
      (s.concentratedConcentration - s.broadConcentration)) ∧
    (s.concentratedConcentration ≤ 1 → s.broadConcentration ≤
      s.concentratedConcentration → s.broadConcentration ≤ 1) ∧
    (∀ (extra : ℝ), (s.concentratedConcentration + extra) -
        s.broadConcentration =
        (s.concentratedConcentration - s.broadConcentration) + extra)
```

### 26. `formal/ComparativeStaticsConcentration.lean:248` — `lenderSharePath_tendsto_one`

- Verdict: share limit / convergence
- Economy: ComparativeStaticsConcentration
- Assumptions: named hypotheses: ha0, ha1, hRg, hg

```lean
theorem lenderSharePath_tendsto_one {a Rg g : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hRg : 0 < Rg) (hg : 0 < g) :
    Tendsto (lenderSharePath a Rg g) atTop (𝓝 1)
```

### 27. `formal/ComparativeStaticsConcentration.lean:337` — `concentration_prediction`

- Verdict: concentration / vanishing share
- Economy: ComparativeStaticsConcentration
- Assumptions: named hypotheses: ha, ha1, hRg

```lean
theorem concentration_prediction {a Rg : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg) :
    MonotoneOn (fun g =>
        ObservableMap.topShare (successorShares a Rg g))
        (Set.Ici 0) ∧
    (a < 1 → ∀ g : ℝ, 0 < g →
      ObservableMap.topShare (successorShares a Rg 0) <
        ObservableMap.topShare (successorShares a Rg g)) ∧
    (∀ g : ℝ, 0 < g →
      Tendsto (lenderSharePath a Rg g) atTop (𝓝 1))
```

### 28. `formal/ComparativeStaticsConcentration.lean:368` — `concentration_not_debt_signature`

- Verdict: concentration / vanishing share
- Economy: ComparativeStaticsConcentration [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem concentration_not_debt_signature
    {I κ J : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) atTop (𝓝 1) ∧
    Tendsto (fun t => CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t)) atTop (𝓝 1)
```

### 29. `formal/ComparativeStaticsConcentration.lean:397` — `concentration_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ComparativeStaticsConcentration
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_witness :
    lenderShare (1 / 2) (3 / 2) 0 = 1 / 2 ∧
    lenderShare (1 / 2) (3 / 2) (1 / 2) = 4 / 7 ∧
    lenderShare (1 / 2) (3 / 2) 1 = 5 / 8 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) 0) = 1 / 2 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) (1 / 2)) = 4 / 7 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) 1) = 5 / 8 ∧
    (1 : ℝ) / 2 < 4 / 7 ∧ (4 : ℝ) / 7 < 5 / 8 ∧
    Tendsto (lenderSharePath (1 / 2) (3 / 2) (1 / 2))
      atTop (𝓝 1) ∧
    (∀ t : ℕ, lenderSharePath (1 / 2) (3 / 2) 0 t = 1 / 2)
```

### 30. `formal/CompleteLoopRepairInfinite.lean:292` — `infinite_of`

- Verdict: long-run share (unsure)
- Economy: CompleteLoopRepairInfinite [Equilibrium]
- Assumptions: named hypotheses: hx0, hP, hu, hlev, hlo, hpl, hc, hbest, hv, hb

```lean
theorem infinite_of (H : Plain E lbar) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) {u : ℝ} (hu : 0 ≤ u) (hlev : ∀ h, levyAt e x0 f h * u ≤ lbar)
    {lo : IHist St → ℝ} {M : ℝ} (hlo : ∀ n, 0 < lo n) {S : IHist St → ℝ} {a : I → IHist St → ℝ}
    (hpl : Plans (instInf e x0 f P E (shareCost E u)) S a)
    (hc : ∀ j n, 0 < cnsA (instInf e x0 f P E (shareCost E u)) S j (a j) n)
    (hbest : ∀ j b, Feasible (instInf e x0 f P E (shareCost E u)) S j b →
      (∀ n, 0 < cnsA (instInf e x0 f P E (shareCost E u)) S j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (instInf e x0 f P E (shareCost E u)) S j b N
          ≤ valN (instInf e x0 f P E (shareCost E u)) S j (a j) N + ε)
    (hv : ∀ j, ∃ v, Tendsto (fun N => valN (instInf e x0 f P E (shareCost E u)) S j (a j) N)
      atTop (𝓝 v))
    (hb : ∀ n, Kof (instInf e x0 f P E (shareCost E u)) S n ∈ Set.Icc (lo n) M) :
    InfiniteEquilibrium e x0 f P E (shareCost E u) lo M S a
```

### 31. `formal/ComputeConstitutionalAmendments.lean:345` — `amendment_under_concentration`

- Verdict: concentration / vanishing share
- Economy: ComputeConstitutionalAmendments [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem amendment_under_concentration [Nonempty ι]
    {γ : ℝ} {β x0 : ι → ℝ} {i : ι}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ (c : Constitution) (a : Amendment),
      a.entrenched = true → c.amendQuota < 1 →
      ∀ᶠ t in atTop, Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i}) ∧
    (∀ (c : Constitution) (a : Amendment),
      a.entrenched = false → c.quota < 1 →
      ∀ᶠ t in atTop, Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i}) ∧
    (∀ (c : Constitution) (a : Amendment) (t : ℕ) (S : Finset ι),
      c.amendQuota = 1 → a.entrenched = true →
      ¬ Amends (UnequalPatienceComputeGE.sharePath γ 1 β x0 t)
        c a S) ∧
    (∀ (lam : ℝ), 0 ≤ lam → lam < 1 → 0 < γ →
      ∀ (t : ℕ) (j : ι) (c : Constitution) (a : Amendment),
        a.entrenched = true →
        1 - ((Fintype.card ι : ℝ) - 1) *
            ((1 - lam) * γ / (Fintype.card ι : ℝ) / (1 + γ))
          ≤ c.amendQuota →
        ¬ Amends
          (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
          c a {j}) ∧
    (∀ (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ j, 0 < p.β j) →
      VotedOwnership.Simplex p.x0 → 0 < p.x0 i →
      (∀ j, j ≠ i → p.β j < p.β i) →
      ∀ (T : ℕ), 1 / 2 <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) T i →
        ∀ (c : Constitution) (a : Amendment),
          a.entrenched = true → c.amendQuota < 1 →
          ∀ᶠ t in atTop, Amends
            (RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t)
            c a {i})
```

### 32. `formal/ComputeControllerPrivateBenefits.lean:376` — `controller_selection_dynamics`

- Verdict: long-run share (unsure)
- Economy: ComputeControllerPrivateBenefits [Simplex]
- Assumptions: named hypotheses: hlo0, hlo1, hx0, hi0, hmax

```lean
theorem controller_selection_dynamics {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (p : UnequalPatienceComputeVoting.PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i) :
    (∀ T, 1 / 2 < RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) T i →
      ∀ q : ℝ, q < 1 → ∀ᶠ t in Filter.atTop,
        VotingPower.Decisive
          (RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t) q {i}) ∧
    (∀ (κ q : ℝ) (x : I → ℝ),
      DynamicOwnershipVoteCaps.CapHolds κ q x →
      ∀ j, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights κ x) q {j}) ∧
    (∀ (κ q : ℝ) (x : I → ℝ),
      (∀ j, 0 ≤ DynamicOwnershipVoteCaps.cappedWeights κ x j) →
      0 ≤ q → DynamicOwnershipVoteCaps.CapHolds κ q x →
      VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights κ x) q Finset.univ →
      ∃ T : Finset I, T ⊆ Finset.univ ∧
        ComputeGovernanceCoalitions.MinimalWinning
          (DynamicOwnershipVoteCaps.cappedWeights κ x) q T ∧
        ∃ a b : I, a ∈ T ∧ b ∈ T ∧ a ≠ b) ∧
    (∀ (v : RepeatedComputeIssuanceVoting.RepeatedVote I)
        (κ q L f0 : ℝ) (i0 : I),
      v.wt = (fun s : I → ℝ =>
        DynamicOwnershipVoteCaps.cappedWeights κ s) →
      0 < v.γ → 0 ≤ v.lo → v.lo ≤ 1 →
      (∀ t j, 0 ≤ v.saveW t j) → (∀ t, 0 < v.saveW t i0) →
      VotedOwnership.Simplex v.x0 → 0 < v.x0 i0 →
      (∀ j, f0 ≤ v.x0 j) →
      (∀ t, RepeatedComputeIssuanceVoting.lamAt v t ≤ L) →
      L < 1 → 0 ≤ q →
      κ ≤ q * ((Fintype.card I : ℝ) *
        min (min f0 ((1 - L) * v.γ / (Fintype.card I : ℝ)
          / (1 + v.γ))) κ) →
      ∀ t j, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights κ
          (RepeatedComputeIssuanceVoting.votePath v t)) q {j}) ∧
    (VotingPower.Decisive ![3 / 5, 2 / 5] (1 / 2) {0} ∧
      ¬ VotingPower.Decisive ![2 / 5, 3 / 5] (1 / 2) {0} ∧
      VotingPower.Decisive ![2 / 5, 3 / 5] (1 / 2) {1})
```

### 33. `formal/ComputeEquilibriumViability.lean:699` — `recovery_reenters_kernel`

- Verdict: long-run share (unsure)
- Economy: ComputeEquilibriumViability [Simplex]
- Assumptions: named hypotheses: h, hIlo, hIhi, hI, hK0, hbelow, hB, hK, hres

```lean
theorem recovery_reenters_kernel {S I : Type*} [Fintype S]
    [Fintype I]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S)
    (Kc0 Ilo Ihi δlo δhi B K R : ℝ) (f : ℕ → ℝ) (T : ℕ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
      ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi)
    (hK0 : 0 ≤ Kc0) (hbelow : Kc0 ≤ Ilo / δhi)
    (hB : B < Ilo / δhi) (hK : 0 ≤ K)
    (hres : ∀ u ≤ T, 0 ≤ R + ∑ s ∈ Finset.range u, f s) :
    (∃ t : ℕ, B ≤ StochasticComputeCapitalPolicy.pathKc
          tech π h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
          ≤ Ihi / δlo ∧
        (⟨StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t,
            K, R, PUnit.unit⟩ :
          ComputeSystemViability.SystemState PUnit)
          ∈ ComputeSystemViability.ViabilityKernel
            (S := PUnit) f B T ∧
        ∀ s < t, StochasticComputeCapitalPolicy.pathKc
          tech π h Kc0 s < B) ∧
    (∀ (Kc : ℕ → ℝ) (Kstar ε : ℝ),
      (∃ t, |Kc t - Kstar| ≤ ε) →
      |Kc (PostShockComputeRecovery.recoveryTime Kc Kstar ε)
          - Kstar| ≤ ε ∧
        ∀ t, |Kc t - Kstar| ≤ ε →
          PostShockComputeRecovery.recoveryTime Kc Kstar ε
            ≤ t) ∧
    (∀ {S' : Type*} [Fintype S'] (μ L : S' → ℝ),
      MarkovStationary.Law μ → ∀ {kap Bnd : ℝ},
      0 ≤ kap → kap ≤ 1 → (∀ s, 0 ≤ L s) →
      (∀ s, L s ≤ Bnd) → 0 ≤ Bnd →
      ∀ (b : ComputeFirmBudgetPath.Budget) (t : ℕ) (r : ℝ),
      r ≤ b.reserve (t + 1) - b.reserve t →
      b.cash t ≤ b.cash (t + 1) →
      (∃ Rstar, 0 ≤ Rstar ∧ Rstar ≤ Bnd ∧
          ∀ R, ComputeReserveOptimization.reserveCost μ L kap
              Rstar
            ≤ ComputeReserveOptimization.reserveCost μ L kap
              R) ∧
        b.distributions t + b.capex t
            + (b.reserve (t + 1) - b.reserve t)
          = b.receipts t + b.resaleProceeds t + b.financeIn t
            - b.inputCost t - b.wages t - b.maintenance t
            - (b.cash (t + 1) - b.cash t) + b.reserveIn t
            - b.reserveDraw t ∧
        b.distributions t + b.capex t
          ≤ b.receipts t + b.resaleProceeds t + b.financeIn t
            - b.inputCost t - b.wages t - b.maintenance t
            - r + b.reserveIn t - b.reserveDraw t) ∧
    (∀ {I' : Type*} [Fintype I'] [Nonempty I'] {γ : ℝ}
        {β x0 : I' → ℝ} {i : I'},
      0 ≤ γ → (∀ j, 0 < β j) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ j, j ≠ i → β j < β i) →
      ∀ (Kc : ℕ → ℝ) (Kstar : ℝ),
      Filter.Tendsto Kc Filter.atTop (nhds Kstar) →
      Filter.Tendsto Kc Filter.atTop (nhds Kstar) ∧
        Monotone (fun t =>
          UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
        Filter.Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
          Filter.atTop (nhds 1) ∧
        ∀ j, j ≠ i →
          Filter.Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
            Filter.atTop (nhds 0) ∧
            (0 < x0 j → ∃ t,
              UnequalPatienceComputeGE.sharePath γ 1 β x0 t j
                < x0 j)) ∧
    (∀ {S' I' : Type*} [Fintype S'] [Fintype I']
        [Nonempty I'] {γ : ℝ} {β x0 : I' → ℝ} {i j : I'},
      0 ≤ γ → (∀ k, 0 < β k) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ k, k ≠ i → β k < β i) → j ≠ i →
      0 < x0 j →
      ∀ (_tech : ComputeTechnologyMarkovShocks.TechShock S')
        (c : S' → ℝ) (_q u δh ρ : ℝ),
      0 < δh + ρ → ∀ (μ : S' → ℝ), MarkovStationary.Law μ →
      ∀ (s : S'), c s < u → 0 < μ s →
      ¬ Filter.Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
          Filter.atTop (nhds (x0 j)) ∧
        0 < ComputeTechnologyMarkovShocks.scrapMass μ c u ∧
        max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0
          = 0) ∧
    ∀ {S' : Type*} [Fintype S']
        (tech : ComputeTechnologyMarkovShocks.TechShock S')
        (π : StochasticComputeCapitalPolicy.Policy S')
        (h : ℕ → S') (Kc0 Iu δbad Kstar : ℝ),
      0 < δbad → δbad ≤ 1 →
      (∀ t, δbad
          ≤ ComputeTechnologyMarkovShocks.δcS tech (h t) ∧
        ComputeTechnologyMarkovShocks.δcS tech (h t) ≤ 1) →
      (∀ s Kc, 0 ≤ π s Kc ∧ π s Kc ≤ Iu) →
      0 ≤ Kc0 → Iu / δbad < Kstar →
      (∀ t, 0 ≤ StochasticComputeCapitalPolicy.pathKc tech π
            h Kc0 t ∧
          StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
            ≤ Iu / δbad
              + (1 - δbad) ^ t * (Kc0 - Iu / δbad)) ∧
        ∃ t, StochasticComputeCapitalPolicy.pathKc tech π h
            Kc0 t < Kstar
```

### 34. `formal/ComputeGovernanceCoalitions.lean:263` — `coalition_dynamics`

- Verdict: long-run share (unsure)
- Economy: ComputeGovernanceCoalitions [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem coalition_dynamics [Nonempty ι] {γ : ℝ} {β x0 : ι → ℝ} {i : ι}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : VotedOwnership.Simplex x0)
    (hi0 : 0 < x0 i) (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ q : ℝ, q < 1 →
      ∀ᶠ t in Filter.atTop, decisiveAt γ 1 β x0 q t {i}) ∧
    (∀ (S : Finset ι), i ∉ S → ∀ q : ℝ, q < 1 →
      ∀ᶠ t in Filter.atTop,
        ¬ Blocking (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S) ∧
    (∀ (lam : ℝ), 0 ≤ lam → lam < 1 → 0 < γ → ∀ (t : ℕ) (j : ι),
      ¬ Decisive (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
        (1 - ((Fintype.card ι : ℝ) - 1) *
          ((1 - lam) * γ / (Fintype.card ι : ℝ) / (1 + γ))) {j}) ∧
    (∀ (g σ cS s0 : ℝ), 0 < g → 0 < σ → σ ≤ 1 → cS < 1 / 2 →
      (∀ᶠ n in Filter.atTop, ControlInheritance.iter g σ cS s0 n < 1 / 2) ∧
      (∀ n, ControlInheritance.iter g 0 cS s0 n = s0)) ∧
    (∀ (H : Type*) (S : Finset H) (g σ c : ℝ) (x : H → ℝ),
      ∑ h ∈ S, ControlInheritance.next g σ c (x h) =
        ControlInheritance.next g σ ((S.card : ℝ) * c) (∑ h ∈ S, x h))
```

### 35. `formal/ComputeGovernanceCoalitions.lean:443` — `concentration_power_link`

- Verdict: concentration / vanishing share
- Economy: ComputeGovernanceCoalitions
- Assumptions: named hypotheses: hs0, hs

```lean
theorem concentration_power_link {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hs : ∑ i, s i = 1) :
    (∀ (q : ℝ) (k : ι), Decisive s q {k} ↔ q < s k) ∧
    (∀ k : ι, 1 / 2 < s k →
      Decisive s (1 / 2) {k} ∧ 1 / 4 < CaptureConcentration.herf s) ∧
    (∀ q : ℝ, (∀ i, ¬ Decisive s q {i}) →
      (∀ i, s i ≤ q) ∧ CaptureConcentration.herf s ≤ q)
```

### 36. `formal/ComputeGovernanceCoalitions.lean:550` — `coalition_not_stable_aux.`

- Verdict: long-run share (unsure)
- Economy: ComputeGovernanceCoalitions [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax, hiS, hq1, hq2

```lean
theorem coalition_not_stable_aux.{u} {κ : Type u} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (β x0 : κ → ℝ) (i : κ) (S : Finset κ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : VotedOwnership.Simplex x0)
    (hi0 : 0 < x0 i) (hmax : ∀ j, j ≠ i → β j < β i) (hiS : i ∉ S)
    (q : ℝ) (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    ∀ᶠ t in Filter.atTop,
      ¬ Decisive (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S
```

### 37. `formal/ComputeGovernanceCoalitions.lean:573` — `coalition_not_stable`

- Verdict: long-run share (unsure)
- Economy: ComputeGovernanceCoalitions [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem coalition_not_stable :
    (∀ (γ : ℝ) (β x0 : ι → ℝ) (i : ι) (S : Finset ι),
      0 ≤ γ → (∀ j, 0 < β j) → VotedOwnership.Simplex x0 → 0 < x0 i →
      (∀ j, j ≠ i → β j < β i) → i ∉ S →
      ∀ q : ℝ, 1 / 2 ≤ q → q < 1 →
      ∀ᶠ t in Filter.atTop,
        ¬ Decisive (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S) ∧
    (MinimalWinning ![3 / 5, 2 / 5] (1 / 2) {0} ∧
     ∃ t, ¬ Decisive
       (UnequalPatienceComputeGE.sharePath 0 1 ![1, 2] ![3 / 5, 2 / 5] t)
       (1 / 2) {0})
```

### 38. `formal/ComputeGovernanceCoalitions.lean:623` — `retaken_vote_coalition_capture`

- Verdict: long-run share (unsure)
- Economy: ComputeGovernanceCoalitions [Simplex]
- Assumptions: named hypotheses: hlo0, hlo1, hx0, hi0, hmax, hcross

```lean
theorem retaken_vote_coalition_capture [Nonempty ι]
    (p : UnequalPatienceComputeVoting.PatienceVote ι) {i : ι}
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ j, 0 < p.β j) (hx0 : VotedOwnership.Simplex p.x0)
    (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (T : ℕ) (hcross : 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) T i) :
    (∀ t, T ≤ t →
      RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1 ∧
        Decisive (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} ∧
        MinimalWinning (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} ∧
        Blocking (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i}) ∧
    (∀ q : ℝ, q < 1 → ∀ᶠ t in Filter.atTop,
      Decisive (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t) q {i}) ∧
    (∀ t, VotedOwnership.Simplex
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) ∧
      (RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo ∨
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1))
```

### 39. `formal/ComputeParticipationAccessGovernance.lean:353` — `access_trap_governed`

- Verdict: long-run share (unsure)
- Economy: ComputeParticipationAccessGovernance
- Assumptions: named hypotheses: h

```lean
theorem access_trap_governed :
    (∀ (g σ c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo κ : ℝ), 0 < lo → 0 < κ → 0 < g → 0 ≤ σ →
        σ ≤ 1 → 0 ≤ c → (Fintype.card ι : ℝ) * c = 1 →
        (∀ t k, lo ≤ s t k) → (∀ t, s t h ≤ κ * lo) →
        (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        κ * θ + g * σ * c ≤ (1 + g) * θ → ∀ (n0 : ℕ),
        LongRunOwnership.pathA g σ c (LongRunOwnership.above θ) s x0
            n0 h < θ → ∀ m : ℕ,
        LongRunOwnership.pathA g σ c (LongRunOwnership.above θ) s x0
            (n0 + m) h < θ ∧
        h ∉ LongRunOwnership.above θ
          (LongRunOwnership.pathA g σ c (LongRunOwnership.above θ)
            s x0 (n0 + m))) ∧
    (∀ (g c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo κ : ℝ), 0 < lo → 0 < κ → 0 < g → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t, s t h ≤ κ * lo) → (∀ k, 0 < x0 k) →
        ∑ k, x0 k = 1 → κ * θ ≤ (1 + g) * θ → ∀ (n0 : ℕ),
        LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ) s x0
            n0 h < θ → ∀ m : ℕ,
        LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ) s x0
            (n0 + m) h ≤ (κ / (1 + g)) ^ m *
          LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ)
            s x0 n0 h) ∧
    (∀ (g σ c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo hi : ℝ), 0 < lo → 0 < g → 0 ≤ σ → σ ≤ 1 →
        0 ≤ c → (Fintype.card ι : ℝ) * c = 1 →
        (∀ t k, lo ≤ s t k) → (∀ t k, s t k ≤ hi) →
        (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        θ < g * σ * c / (1 + g - lo / hi) →
        ∀ᶠ n in atTop, θ <
          LongRunOwnership.pathA g σ c (LongRunOwnership.above θ)
            s x0 n h) ∧
    (∀ (w : ι → ℝ) (r : AccessRegime ι) (B : Finset ι),
      ComputeGovernanceCoalitions.Blocking w r.quota B →
        ¬ AdmitsVote w r Bᶜ) ∧
    (∀ (F : ι → ℝ) (T : ℕ) (j : ι) (r : ℕ → ℝ) (Sub R : ℝ)
        (xs : List ℝ),
      (F j < ComputeOperatorEntryExit.cumRent r T ∧
          FormationLedgerCore.CashSafe (Sub - (F j + R)) xs) ↔
        F j < ComputeOperatorEntryExit.cumRent r T ∧
          F j + R + FormationLedgerCore.bufferNeeded xs ≤ Sub) ∧
    (∀ (F S : ι → ℝ) (T : ℕ) (j : ι), S j < F j → 0 < T →
      ∃ rent : ℝ, S j / T < rent ∧ rent < F j / T ∧
        ¬ F j / T < rent ∧ ¬ rent < S j / T)
```

### 40. `formal/ComputeResilienceWelfareBoundary.lean:377` — `boundaries_wave6`

- Verdict: secondary / bundle (unsure direct)
- Economy: ComputeResilienceWelfareBoundary [Simplex]
- Assumptions: named hypotheses: h

```lean
theorem boundaries_wave6 :
    (∀ (β : J → ℝ) (Y w : S → ℝ) (F : ℝ) (s₁ s₂ : S),
      Y s₁ = Y s₂ → w s₁ < F → F ≤ w s₂ → ∀ _μ : S → ℝ,
      StateContingentComputeClaims.wageClaim w F ∉
        StateContingentComputeClaims.Span (fun j s => β j * Y s)) ∧
    (∀ (μ : S → ℝ) (a b : ℝ), (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → a < b →
      ¬ VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
          ((a + b) / 2) (fun _ => a) ∧
      VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
          ((a + b) / 2) (fun _ => b)) ∧
    (∀ (μ L : S → ℝ) (κ Rstar : ℝ), MarkovStationary.Law μ →
      0 < κ → 0 < Rstar →
      (∀ R, ComputeReserveOptimization.reserveCost μ L κ Rstar
        ≤ ComputeReserveOptimization.reserveCost μ L κ R) →
      0 < LossReserve.tailp μ L Rstar →
      0 < StochasticComputeSolvency.insolventMass μ
          (fun s => Rstar - L s) ∧
      ¬ StochasticComputeSolvency.LawSolvent μ
          (fun s => Rstar - L s)) ∧
    (∀ (L : S → ℝ) (inc : ComputeLossIncidence.Incidence S ι),
      ComputeLossIncidence.Exhausts L inc →
      ∀ (_y : ComputeIncomeRiskSharing.Income S ι)
        (τ : ComputeIncomeRiskSharing.Transfer S ι),
      ComputeIncomeRiskSharing.Balanced τ →
      ∀ s, ¬ ∑ k, inc k s < L s) ∧
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ σ2 : ℝ,
      CorrelatedPool.share n σ2 1 = CorrelatedPool.share m σ2 1) ∧
    ((∀ B : ℝ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        SelfReproduction.Productive (fun _ _ : Unit => r) ∧
        ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
          ComputeNetworkShockPropagation.Serves
            (fun _ _ : Unit => r) (fun _ => 1) x ∧ B < x Unit.unit) ∧
      ¬ ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
        ComputeNetworkShockPropagation.Serves
          (fun _ _ : Unit => 1) (fun _ => 1) x) ∧
    (∃ μ cashS : Fin 2 → ℝ,
      StochasticComputeSolvency.ExpectedSolvent μ cashS ∧
      StochasticComputeSolvency.insolventMass μ cashS = 1 / 2 ∧
      ¬ StochasticComputeSolvency.LawSolvent μ cashS ∧
      ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (b : Unit → ComputeFirmBudgetPath.Budget)
        (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable b (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < ε) ∧
    (∀ (γ : ℝ) (β x0 : ι → ℝ) (i j : ι), Nonempty ι →
      0 ≤ γ → (∀ k, 0 < β k) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ k, k ≠ i → β k < β i) → j ≠ i → 0 < x0 j →
      ∀ (_tech : ComputeTechnologyMarkovShocks.TechShock S)
        (c : S → ℝ) (_q u δh ρ : ℝ), 0 < δh + ρ →
      ∀ (μ : S → ℝ), MarkovStationary.Law μ →
      ∀ s : S, c s < u → 0 < μ s →
      ¬ Filter.Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
          Filter.atTop (nhds (x0 j)) ∧
      0 < ComputeTechnologyMarkovShocks.scrapMass μ c u)
```

### 41. `formal/ComputeSecondaryOwnershipMarket.lean:255` — `patient_accumulation`

- Verdict: long-run share (unsure)
- Economy: ComputeSecondaryOwnershipMarket [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem patient_accumulation [Nonempty ι] {γ : ℝ} {β x0 : ι → ℝ}
    {i : ι} (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    Monotone (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Filter.Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
        Filter.atTop (nhds 1)
```

### 42. `formal/ComputeTransitionStability.lean:250` — `convergence`

- Verdict: share limit / convergence
- Economy: ComputeTransitionStability [Simplex]
- Assumptions: named hypotheses: h, hA, hK0, hph, hx0, hi0, hmax

```lean
theorem convergence [Nonempty ι] (θ lam ph Kc0 δstar : ℝ)
    (δw δr δo : ℕ → ℝ) (h : JointHouseholdSaving.Households ι K0)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (hph : ph ≠ 0)
    (hδlim : Tendsto (ComputeCapitalTransition.δc δw δr δo) atTop (𝓝 δstar))
    (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, ComputeCapitalTransition.δc δw δr δo t ≤ 1)
    {γg : ℝ} {βs x0 : ι → ℝ} {i : ι}
    (hγg : 0 ≤ γg) (hβs : ∀ j, 0 < βs j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → βs j < βs i) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β))
      ∧ Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam ph Kc0 δw δr δo h)
          atTop (𝓝 (lam * (θ * (1 - α * β)
            * (A * EndogenousStationaryGE.Ks A α β ^ α)) / ph / δstar))
      ∧ Tendsto (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t i)
          atTop (𝓝 1)
      ∧ ∀ j, j ≠ i → Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t j)
          atTop (𝓝 0)
```

### 43. `formal/ConcentratedPrivateOwnershipRegime.lean:78` — `concentration_hurts_nonowners`

- Verdict: concentration / vanishing share
- Economy: ConcentratedPrivateOwnershipRegime
- Assumptions: named hypotheses: hc, hY

```lean
theorem concentration_hurts_nonowners {c₁ c₂ Y : ℝ} (hc : c₁ ≤ c₂)
    (hY : 0 ≤ Y) : nonOwnerIncome c₂ Y ≤ nonOwnerIncome c₁ Y
```

### 44. `formal/ConcentratedPrivateOwnershipRegime.lean:85` — `two_group_concentration`

- Verdict: concentration / vanishing share
- Economy: ConcentratedPrivateOwnershipRegime
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem two_group_concentration (c : ℝ) :
    twoGroupConcentration c = 1 - 2 * c * (1 - c) ∧
    1 / 2 ≤ twoGroupConcentration c
```

### 45. `formal/ConcentrationBounds.lean:264` — `herf_tendsto_one`

- Verdict: concentration / vanishing share
- Economy: ConcentrationBounds [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem herf_tendsto_one
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Tendsto (fun t => CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t)) atTop (𝓝 1)
```

### 46. `formal/ConcentrationBounds.lean:352` — `cap_breaks_joined`

- Verdict: long-run share (unsure)
- Economy: ConcentrationBounds [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax, hq

```lean
theorem cap_breaks_joined [Nonempty I]
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i)
    {q : ℝ} (hq : q < 1) :
    ∀ᶠ t in atTop,
      VotingPower.Decisive
        (UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t) q {i} ∧
      q < CaptureConcentration.herf
        (UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t)
```

### 47. `formal/ConcentrationBounds.lean:433` — `concentration_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ConcentrationBounds
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_witness :
    DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧
    (∀ i, ¬ VotingPower.Decisive
      (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
        ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] = 11 / 25 ∧
    (∀ i, ![9 / 10, 1 / 10] i ≤
      1 - ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 10)) ∧
    CaptureConcentration.herf ![9 / 10, 1 / 10] ≤
      1 - ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 10) ∧
    CaptureConcentration.herf ![9 / 10, 1 / 10] = 41 / 50
```

### 48. `formal/ConcentrationBounds.lean:460` — `herf_tendsto_one_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ConcentrationBounds
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem herf_tendsto_one_witness :
    Tendsto (fun t => CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) t)) atTop (𝓝 1)
```

### 49. `formal/ConcreteIntegrated.lean:60` — `equal_holders_stay`

- Verdict: shares frozen / persist
- Economy: ConcreteIntegrated
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_holders_stay (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) :
    ∀ t, ShareConvergence.path γ lam 2 (1 / 2) t = 1 / 2
  | 0 => rfl
  | t + 1 => by
    show ShareConvergence.step (γ t) lam 2 (ShareConvergence.path γ lam 2 (1 / 2) t) = 1 / 2
    rw [equal_holders_stay γ hγ lam t]
    have : (1 + γ t) ≠ 0
```

### 50. `formal/ConstrainedJointState.lean:46` — `constrained_joint_state`

- Verdict: long-run share (unsure)
- Economy: ConstrainedJointState [Simplex]
- Assumptions: named hypotheses: h0, hle, hy, hK, hc, hl0, hl1, hs0, hi0

```lean
theorem constrained_joint_state {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (β : I → ℝ) (R : ℝ) (y : I → ℝ) (i0 : I) (K γ lam : ℝ) (s0 : I → ℝ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (h0 : β i0 * R = 1) (hle : ∀ i, β i * R ≤ 1)
    (hy : ∀ i, 0 < y i) (hK : 0 < K) (hc : 0 < (R - 1) * K + y i0)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    -- optimality of every household's plan and capital held
    ((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- the share path from these choices
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) ∧
    (∀ i, i ≠ i0 → issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ))
```

### 51. `formal/ConstrainedWelfare.lean:87` — `holder_value_stationary_composition`

- Verdict: secondary / bundle (unsure direct)
- Economy: ConstrainedWelfare [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem holder_value_stationary_composition (β R K y : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t *
        Real.log (ConstrainedEuler.cons R (R * K + y) (fun _ => y) (fun _ => K) t))
      (Real.log ((R - 1) * K + y) / (1 - β))
```

### 52. `formal/ContinuumLimitIdentification.lean:141` — `finite_agent_concentration_leg`

- Verdict: concentration / vanishing share
- Economy: ContinuumLimitIdentification
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem finite_agent_concentration_leg :
    Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
        atTop (𝓝 1) ∧
      Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
        atTop (𝓝 0)
```

### 53. `formal/CountervailingPowerCapstone2032.lean:64` — `countervailing_reduces_concentration_preserving_coordination`

- Verdict: concentration / vanishing share
- Economy: CountervailingPower
- Assumptions: named hypotheses: hcap, hwealth, hcoord

```lean
theorem countervailing_reduces_concentration_preserving_coordination
    (cap : Nat) (hcap : cap < 10)
    (hwealth : min 10 cap ≤ bankResources.wealth)
    (hcoord : CoordinationPreserved) :
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap cap) <
      intervenedWeight bankResources 10 L8Intervention.none ∧
      CoordinationPreserved
```

### 54. `formal/CrossDomainPowerConcentration2014.lean:102` — `crossDomainPowerConcentration2014_PARTIAL`

- Verdict: concentration / vanishing share
- Economy: PowerNetwork
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem crossDomainPowerConcentration2014_PARTIAL :
    bankShares.financial =
        domainShare PowerDomain.financial bank
          canonicalHoldings ∧
      bankShares.constitutional =
        domainShare PowerDomain.constitutionalRulemaking
          bank canonicalHoldings ∧
      ruleAuthorityShares.constitutional =
        domainShare PowerDomain.constitutionalRulemaking
          ruleAuthority canonicalHoldings ∧
      ¬ SharesDominate bankShares ruleAuthorityShares ∧
      ¬ SharesDominate ruleAuthorityShares bankShares ∧
      ¬ SharesDominate bankShares verifierShares ∧
      ¬ SharesDominate verifierShares bankShares ∧
      ¬ Dominates bankProfile ruleAuthorityProfile ∧
      ¬ Dominates ruleAuthorityProfile bankProfile
```

### 55. `formal/DemographyAndMigration.lean:777` — `capital_and_ownership_dilution`

- Verdict: long-run share (unsure)
- Economy: DemographyAndMigration
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem capital_and_ownership_dilution :
    (∀ capital : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < capital → 0 < p₁ → p₁ < p₂ →
      capitalPerCapita capital p₂ < capitalPerCapita capital p₁) ∧
    (∀ totalShares : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < totalShares → 0 < p₁ → p₁ < p₂ →
      ownershipPerCapita totalShares p₂ < ownershipPerCapita totalShares p₁) ∧
    (∀ capital : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < p₁ → 0 < p₂ →
      capitalPerCapita (capital * (p₂ / p₁)) p₂ = capitalPerCapita capital p₁) ∧
    (∀ capital₁ : ℝ, ∀ capital₂ : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < p₁ → 0 < p₂ →
      capitalPerCapita capital₂ p₂ = capitalPerCapita capital₁ p₁ →
      capital₂ * p₁ = capital₁ * p₂) ∧
    (∀ capital : ℝ, ∀ population : ℝ, ∀ factor : ℝ, 0 < population → factor ≠ 0 →
      capitalPerCapita capital (factor * population)
        = capitalPerCapita capital population / factor)
```

### 56. `formal/DiminishingWelfare.lean:98` — `concentration_limit`

- Verdict: concentration / vanishing share
- Economy: DiminishingWelfare
- Assumptions: named hypotheses: hu, htop, hrest

```lean
theorem concentration_limit [DecidableEq H] (u : ℝ → ℝ) (hu : Continuous u) (C : ℝ)
    (x : ℕ → H → ℝ) (top : H) (htop : Tendsto (fun n => x n top) atTop (𝓝 1))
    (hrest : ∀ k, k ≠ top → Tendsto (fun n => x n k) atTop (𝓝 0)) :
    Tendsto (fun n => welfare u C (x n)) atTop
      (𝓝 (u C + ((Fintype.card H : ℝ) - 1) * u 0))
```

### 57. `formal/DiminishingWelfare.lean:123` — `concentration_eventually_worse`

- Verdict: concentration / vanishing share
- Economy: DiminishingWelfare
- Assumptions: named hypotheses: hu, hc, hC, hN, htop, hrest

```lean
theorem concentration_eventually_worse [DecidableEq H] (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ (Ici 0) u) (hc : Continuous u) (C : ℝ) (hC : 0 < C)
    (hN : 2 ≤ Fintype.card H) (x : ℕ → H → ℝ) (top : H)
    (htop : Tendsto (fun n => x n top) atTop (𝓝 1))
    (hrest : ∀ k, k ≠ top → Tendsto (fun n => x n k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, welfare u C (x n) <
      (Fintype.card H : ℝ) * u (C / Fintype.card H)
```

### 58. `formal/DistributionDemandStability.lean:162` — `concentration_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: DistributionDemandStability
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_NEGATIVE :
    aggregateConsumption ⟨100, 50, 50, 9 / 10, 1 / 2⟩ = 70 ∧
    aggregateConsumption ⟨100, 0, 100, 9 / 10, 1 / 2⟩ = 50
```

### 59. `formal/DistributionalIncidenceAndLossAllocation.lean:464` — `cited_fixed_claim_concentration`

- Verdict: concentration / vanishing share
- Economy: DistributionalIncidenceAndLossAllocation [fixed]
- Assumptions: named hypotheses: hE

```lean
theorem cited_fixed_claim_concentration {S : Type*} [Fintype S]
    (D E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    ComputeLossIncidence.Exhausts (fun s => max ((D + E) - R s) 0)
        (ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0)) ∧
    (∀ s, ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 1 s
      = ShockIncidence.shortfall D (R s)) ∧
    (∀ s, 0 < ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 1 s
      ↔ s ∈ ShockIncidence.defaults D R) ∧
    (∀ s, ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 0 s ≤ E) ∧
    (∀ y y' b : ℝ, 0 < b → b < y' → y' < y →
      y / y' < (y - b) / (y' - b)) ∧
    (∀ α r : ℝ, 0 < α → α ≤ 1 → 0 ≤ r → r ≤ D / α →
      α * r ≤ min D r) ∧
    (∀ α r : ℝ, 0 < α → D / α ≤ r → min D r ≤ α * r)
```

### 60. `formal/DomainAtlas.lean:344` — `lambda_one_no_floor`

- Verdict: long-run share (unsure)
- Economy: DomainAtlas [Equilibrium]
- Assumptions: named hypotheses: hlt

```lean
theorem lambda_one_no_floor (V : e.Valid) {h k : I} (hlt : e.κ k < e.κ h) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x →
      0 < x 0 h →
        Tendsto (fun t => x t k) atTop (𝓝 0) ∧ ∀ c : ℝ, 0 < c → ∃ t, x t k < c
```

### 61. `formal/DomainAtlas.lean:362` — `delta_zero`

- Verdict: long-run share (unsure)
- Economy: DomainAtlas [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem delta_zero (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x →
        Tendsto K atTop atTop) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Stationary Ks Ls ws rs γs ℓs xs
```

### 62. `formal/DomainAtlas.lean:386` — `no_balanced_growth`

- Verdict: long-run share (unsure)
- Economy: DomainAtlas [Equilibrium]
- Assumptions: named hypotheses: hg, hdg

```lean
theorem no_balanced_growth (V : e.Valid) {g' : ℝ} (hg : 0 < 1 + g') (hdg : e.δ + g' ≤ 0) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x →
        Tendsto (fun t => K t / tech g' t) atTop atTop) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x →
        ∀ k : ℝ, ¬ ∀ t, K t = k * tech g' t) ∧
    ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ ({ e with g := g' } : ProductiveOwnershipEconomy I).DetrendedStationary
        ks Ls ws rs γs ℓs xs
```

### 63. `formal/DomainSpecificPowerConcentration2013.lean:108` — `domainSpecificPowerConcentration2013_PARTIAL`

- Verdict: concentration / vanishing share
- Economy: PowerNetwork
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem domainSpecificPowerConcentration2013_PARTIAL :
    domainShare PowerDomain.financial bank
        canonicalHoldings = 3 / 5 ∧
      domainShare PowerDomain.verification bank
        canonicalHoldings = 1 / 5 ∧
      domainShare PowerDomain.constitutionalRulemaking bank
        canonicalHoldings = 1 / 5 ∧
      domainShare PowerDomain.verification verifierInst
        canonicalHoldings = 1 / 2 ∧
      domainShare PowerDomain.constitutionalRulemaking
        ruleAuthority canonicalHoldings = 4 / 5 ∧
      domainShare PowerDomain.financial bank
          canonicalHoldings >
        domainShare PowerDomain.verification bank
          canonicalHoldings ∧
      gateConcentration canonicalGateControl
          canonicalHolders = 2 / 7 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3
```

### 64. `formal/DynamicContribution.lean:47` — `share_limit`

- Verdict: share limit / convergence
- Economy: DynamicContribution
- Assumptions: named hypotheses: hN, hC

```lean
theorem share_limit {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (i : H) :
    Tendsto (fun t : ℕ => units u0 c t i / total u0 c t) atTop (𝓝 (c i / ∑ k, c k))
```

### 65. `formal/DynamicContribution.lean:87` — `share_limit_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: DynamicContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_witness :
    Filter.Tendsto (fun t : ℕ => units ![3, 1] ![1, 1] t 0 / total ![3, 1] ![1, 1] t)
        Filter.atTop (nhds (1 / 2)) ∧
      (1 : ℝ) / 2 < units ![3, 1] ![1, 1] 2 0 / total ![3, 1] ![1, 1] 2
```

### 66. `formal/DynamicContribution.lean:104` — `share_limit_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: DynamicContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_NEGATIVE :
    ¬ (0 : ℝ) < ∑ k, (![0, 0] : Fin 2 → ℝ) k ∧
    ¬ Filter.Tendsto (fun t : ℕ => units ![3, 1] ![0, 0] t 0 / total ![3, 1] ![0, 0] t)
        Filter.atTop (nhds ((![0, 0] : Fin 2 → ℝ) 0 / ∑ k, (![0, 0] : Fin 2 → ℝ) k))
```

### 67. `formal/DynamicOwnershipVoteCaps.lean:299` — `cap_breaks_under_concentration`

- Verdict: concentration / vanishing share
- Economy: DynamicOwnershipVoteCaps [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem cap_breaks_under_concentration [Nonempty I]
    {γ κ : ℝ} {β x0 : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun t => VotingPower.weight
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        Finset.univ) atTop (𝓝 κ) ∧
    (∃ t, κ < UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
    (∀ q : ℝ, q < 1 → ∃ T, ∀ t ≥ T,
      ¬ CapHolds κ q (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) ∧
      VotingPower.Decisive
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        q {i}) ∧
    (∃ T, ∀ t ≥ T,
      CapHolds κ 1 (UnequalPatienceComputeGE.sharePath γ 1 β x0 t)) ∧
    (∃ T, ∀ t ≥ T,
      ∑ j ∈ Finset.univ.erase i,
          cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) j
        < cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) i)
```

### 68. `formal/DynamicOwnershipVoteCaps.lean:896` — `patience_capture_breaks_cap`

- Verdict: long-run share (unsure)
- Economy: DynamicOwnershipVoteCaps [Simplex]
- Assumptions: named hypotheses: hlo0, hlo1, hx0, hi0, hmax, hcross

```lean
theorem patience_capture_breaks_cap [Nonempty I]
    (p : UnequalPatienceComputeVoting.PatienceVote I) {i : I}
    {κ : ℝ}
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ j, 0 < p.β j) (hx0 : VotedOwnership.Simplex p.x0)
    (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (hcross : 1 / 2 < p.x0 i) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (∀ t, RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
    (∀ t, RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t
      = UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t) ∧
    Tendsto (fun t => VotingPower.weight
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t))
        Finset.univ) atTop (𝓝 κ) ∧
    (∀ q : ℝ, q < 1 → ∃ T, ∀ t ≥ T,
      ¬ CapHolds κ q (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) ∧
      VotingPower.Decisive
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t)) q {i}) ∧
    (∃ T, ∀ t ≥ T, CapHolds κ 1
      (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t))
```

### 69. `formal/EndToEndEconomicCaseStudy.lean:624` — `concentration_breaks_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndToEndEconomicCaseStudy
- Assumptions: named hypotheses: h

```lean
theorem concentration_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) :
    ¬ CaseReady { e with shareOne := 1, shareTwo := 0 }
```

### 70. `formal/EndogenousHumanCapital.lean:1036` — `cited_human_capital_legs_beside_headline`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousHumanCapital
- Assumptions: named hypotheses: h

```lean
theorem cited_human_capital_legs_beside_headline :
    (∀ g : ℝ, ∀ t : ℕ, 0 < 1 + g →
      BalancedGrowthPath.tech g (t + 1)
          = BalancedGrowthPath.tech g t * (1 + g) ∧
      0 < BalancedGrowthPath.tech g t ∧
      BalancedGrowthPath.tech g 0 = 1) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (h : H),
      Filter.Tendsto
        (fun lam : ℝ =>
          AutomationOwnership.income wsh θ R lam h)
        (nhds 0) (nhds (θ h * R))) ∧
    (∀ α : ℝ, ∀ A : ℝ, ∀ k : ℝ, ∀ L : ℝ,
      0 < k → 0 < L →
      LabourCapitalCRS.out α A (k * L) L
          = L * (A * k ^ α) ∧
      LabourCapitalCRS.out α A (k * L) L
        = ModifiedGoldenRule.mpk α A k * (k * L)
          + WageGrant.wage α A k * L) ∧
    (∀ α : ℝ, ∀ A : ℝ, ∀ K : ℝ, 0 < K →
      ModifiedGoldenRule.mpk α A K * K
          + WageGrant.wage α A K = A * K ^ α ∧
      (α < 1 → 0 < A → 0 < WageGrant.wage α A K))
```

### 71. `formal/EndogenousInnovationAndRND.lean:669` — `cited_technology_legs`

- Verdict: long-run share (unsure)
- Economy: EndogenousInnovationAndRND
- Assumptions: named hypotheses: h

```lean
theorem cited_technology_legs :
    (∀ g : ℝ, ∀ t : ℕ, 0 < 1 + g →
      BalancedGrowthPath.tech g (t + 1)
          = BalancedGrowthPath.tech g t * (1 + g) ∧
      0 < BalancedGrowthPath.tech g t ∧
      BalancedGrowthPath.tech g 0 = 1) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (h : H),
      Filter.Tendsto
        (fun lam : ℝ =>
          AutomationOwnership.income wsh θ R lam h)
        (nhds 0) (nhds (θ h * R))) ∧
    (∀ {q : ℝ} {u : ℝ} {δh : ℝ} {ρ : ℝ},
      0 < δh + ρ →
      (∀ c' : ℝ, HardwareObsolescenceShocks.V u δh ρ c'
        = q - ((u + q * (δh + ρ)) - c') / (δh + ρ)) ∧
      (∀ c' : ℝ, c' < u + q * (δh + ρ) →
        HardwareObsolescenceShocks.V u δh ρ c' < q) ∧
      (∀ c' : ℝ, c' < u →
        c' - u < 0 ∧
        HardwareObsolescenceShocks.V u δh ρ c' < 0 ∧
        max (HardwareObsolescenceShocks.V u δh ρ c') 0 = 0 ∧
        q - max (HardwareObsolescenceShocks.V u δh ρ c') 0
          = q)) ∧
    (∀ {J : Type*} [Fintype J] {A : J → J → ℝ}
        {π : ℝ} {w : ℝ} {w' : ℝ}
        {l : J → ℝ} {l' : J → ℝ} {p : J → ℝ} {p' : J → ℝ}
        {c : J → ℝ} {x : J → ℝ},
      (∀ g : J, ∀ j : J, 0 ≤ A g j) → 0 ≤ π →
      SelfReproduction.Productive
          (fun j : J => fun g : J => (1 + π) * A g j) →
      (∀ j : J, p j
        = (1 + π) * SelfReproduction.vecMul p A j + w * l j) →
      (∀ j : J, p' j
        = (1 + π) * SelfReproduction.vecMul p' A j
          + w' * l' j) →
      (∀ j : J, w * l j ≤ w' * l' j) →
      (∀ g : J, 0 ≤ c g) →
      ComputeNetworkShockPropagation.Serves A c x →
      (∀ j : J, p j ≤ p' j) ∧
      (∑ g : J, p g * c g ≤ ∑ g : J, p' g * c g) ∧
      (∑ g : J, p' g * c g - ∑ g : J, p g * c g
        = π * (∑ j : J,
              SelfReproduction.vecMul p' A j * x j
            - ∑ j : J,
              SelfReproduction.vecMul p A j * x j)
          + (w' * ∑ j : J, l' j * x j
            - w * ∑ j : J, l j * x j)))
```

### 72. `formal/EndogenousLoopClosure.lean:693` — `ownership_law_econ`

- Verdict: long-run share (unsure)
- Economy: EndogenousLoopClosure
- Assumptions: named hypotheses: hP; hypothesis bundles: CanonicalPrimitives

```lean
theorem ownership_law_econ (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    ((∀ i j, P.β i = P.β j) → ∀ t, (econPath P t).x = P.x0) ∧
    ∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
      Tendsto (fun t => (econPath P t).x i) atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => (econPath P t).x j) atTop (𝓝 0)
```

### 73. `formal/EndogenousOwnershipExpansion.lean:45` — `headline_bridge`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousOwnershipExpansion
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge :
    ∀ (g σ c : ℝ), 0 < g → 0 < σ → σ ≤ 1 →
    Filter.Tendsto (AutomationOwnership.shareAt g σ c 0) Filter.atTop (nhds c)
```

### 74. `formal/EndogenousOwnershipExpansion.lean:57` — `no_issuance_no_entry_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousOwnershipExpansion
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem no_issuance_no_entry_NEGATIVE :
    (0 : ℝ) < 1 ∧ ¬ (0 : ℝ) < 0 ∧ (0 : ℝ) ≤ 1 ∧
      (∀ t : ℕ, AutomationOwnership.shareAt 1 0 (1 / 4) 0 t = 0) ∧
      ¬ Filter.Tendsto (AutomationOwnership.shareAt 1 0 (1 / 4) 0)
          Filter.atTop (nhds (1 / 4))
```

### 75. `formal/EndogenousOwnershipExpansion.lean:82` — `headline_bridge_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousOwnershipExpansion
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      Filter.Tendsto (AutomationOwnership.shareAt 1 (1 / 2) (1 / 4) 0)
        Filter.atTop (nhds (1 / 4))
```

### 76. `formal/EndogenousReproducingEconomy.lean:341` — `convergence_leg`

- Verdict: share limit / convergence
- Economy: EndogenousReproducingEconomy [Simplex]
- Assumptions: named hypotheses: h, hA, hK0, hph, hx0, hi0, hmax

```lean
theorem convergence_leg {A α β K0 : ℝ} [Nonempty I]
    (θ lam ph Kc0 δstar : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households I K0)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (hph : ph ≠ 0)
    (hδlim : Tendsto (ComputeCapitalTransition.δc δw δr δo) atTop
      (𝓝 δstar))
    (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, ComputeCapitalTransition.δc δw δr δo t ≤ 1)
    {γg : ℝ} {βs x0 : I → ℝ} {i : I}
    (hγg : 0 ≤ γg) (hβs : ∀ j, 0 < βs j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → βs j < βs i) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β))
      ∧ Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam ph Kc0
            δw δr δo h) atTop
          (𝓝 (lam * (θ * (1 - α * β)
            * (A * EndogenousStationaryGE.Ks A α β ^ α)) / ph / δstar))
      ∧ Tendsto (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t i)
          atTop (𝓝 1)
      ∧ ∀ j, j ≠ i → Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t j)
          atTop (𝓝 0)
```

### 77. `formal/EndogenousStationaryGE.lean:141` — `holding_converges`

- Verdict: share limit / convergence
- Economy: EndogenousStationaryGE
- Assumptions: named hypotheses: hA, hK0, h

```lean
theorem holding_converges (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (i : ι) :
    Tendsto (fun t => kap A α β K0 h i t) atTop (𝓝 (h.k0 i / K0 * Ks A α β))
```

### 78. `formal/EndogenousWealthDistribution.lean:351` — `concentration_limit_joined`

- Verdict: concentration / vanishing share
- Economy: EndogenousWealthDistribution [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem concentration_limit_joined
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I)
    (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i)
      ∧ (∀ j, j ≠ i → Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t j)
          atTop (𝓝 0))
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i)
          atTop (𝓝 1)
      ∧ (∀ j t, UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t j
            / UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i
          = (par.βi j / par.βi i) ^ t * (x0 j / x0 i))
      ∧ Tendsto (fun t => CaptureConcentration.herf
            (UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t))
          atTop (𝓝 1)
      ∧ ∀ cap : ℝ, cap < 1 → ∃ t, cap
          < UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i
```

### 79. `formal/EndogenousWealthDistribution.lean:393` — `tied_max_limit_joined`

- Verdict: share limit / convergence
- Economy: EndogenousWealthDistribution [Simplex]
- Assumptions: named hypotheses: hw, hx0, hP

```lean
theorem tied_max_limit_joined (γ : ℝ) (hγ : 0 ≤ γ)
    (w x0 : I → ℝ) (hw : ∀ k, 0 < w k)
    (hx0 : VotedOwnership.Simplex x0)
    (hP : 0 < ∑ j ∈ UnequalPatienceLimit.patientSetOfW w, x0 j)
    (i : I) :
    (UnequalPatienceLimit.patientSetOfW w).Nonempty
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1 w x0 t i)
          atTop
          (𝓝 (if i ∈ UnequalPatienceLimit.patientSetOfW w then
            x0 i
              / ∑ j ∈ UnequalPatienceLimit.patientSetOfW w, x0 j
            else 0))
```

### 80. `formal/EndogenousWealthDistribution.lean:440` — `grant_interior_limit_joined`

- Verdict: share limit / convergence
- Economy: EndogenousWealthDistribution [Simplex, Equilibrium]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem grant_interior_limit_joined
    (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ j, 0 < par.βi j) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss
      ∧ ConstrainedShares.stepK γ lam
            (OwnershipShareMap.weightsOf par) ss = ss
      ∧ (∀ x0 : I → ℝ, VotedOwnership.Simplex x0 → ∀ i,
          Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ lam
                (OwnershipShareMap.weightsOf par) x0 t i)
            atTop (𝓝 (ss i)))
      ∧ (∀ ss' : I → ℝ, VotedOwnership.Simplex ss'
          → ConstrainedShares.stepK γ lam
                (OwnershipShareMap.weightsOf par) ss' = ss'
          → ss' = ss)
      ∧ (∀ i j, par.βi i < par.βi j → ss i < ss j)
      ∧ (∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
            ≤ ss i ∧ 0 < ss i)
      ∧ (∀ i, ss i ≤ 1 - ((Fintype.card I : ℝ) - 1)
            * ((1 - lam) * γ / (Fintype.card I : ℝ)
              / (1 + γ)))
      ∧ CaptureConcentration.herf ss
          ≤ 1 - ((Fintype.card I : ℝ) - 1)
            * ((1 - lam) * γ / (Fintype.card I : ℝ)
              / (1 + γ))
      ∧ 1 / (Fintype.card I : ℝ)
          ≤ CaptureConcentration.herf ss
```

### 81. `formal/EndogenousWealthDistribution.lean:681` — `long_run_distribution_characterisation`

- Verdict: long-run share (unsure)
- Economy: EndogenousWealthDistribution [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0

```lean
theorem long_run_distribution_characterisation
    (par : ComputeEquilibriumParams I κ J)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γ lam τ : ℝ) (x0 : I → ℝ) (i : I)
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) :
    ((0 ≤ γ → 0 < x0 i
        → (∀ j, j ≠ i → par.βi j < par.βi i)
        → Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1
                (OwnershipShareMap.weightsOf par) x0 t i)
            atTop (𝓝 1)
          ∧ (∀ j, j ≠ i → Tendsto (fun t =>
                UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t j)
              atTop (𝓝 0))
          ∧ Tendsto (fun t => CaptureConcentration.herf
                (UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t))
              atTop (𝓝 1))
      ∧ (0 < γ → 0 ≤ lam → lam < 1
          → ∃ ss : I → ℝ, VotedOwnership.Simplex ss
              ∧ ConstrainedShares.stepK γ lam
                    (OwnershipShareMap.weightsOf par) ss = ss
              ∧ (∀ y0 : I → ℝ, VotedOwnership.Simplex y0
                  → ∀ k, Tendsto (fun t =>
                        UnequalPatienceComputeGE.sharePath
                          γ lam
                          (OwnershipShareMap.weightsOf par)
                          y0 t k)
                      atTop (𝓝 (ss k)))
              ∧ (∀ i j, par.βi i < par.βi j → ss i < ss j)
              ∧ ∀ k, (1 - lam) * γ / (Fintype.card I : ℝ)
                    / (1 + γ) ≤ ss k ∧ 0 < ss k)
      ∧ (∀ wmin wmax : ℝ, 0 ≤ γ → 0 ≤ lam → lam ≤ 1
          → 0 < τ → τ ≤ 1
          → (∀ k, wmin ≤ OwnershipShareMap.weightsOf par k)
          → (∀ k, OwnershipShareMap.weightsOf par k ≤ wmax)
          → 0 < wmin
          → (∀ t, VotedOwnership.Simplex
                (LeviesAndInheritance.levyPath γ lam
                  (OwnershipShareMap.weightsOf par) τ x0 t))
              ∧ (∀ t k, τ / (Fintype.card I : ℝ)
                  ≤ LeviesAndInheritance.levyPath γ lam
                      (OwnershipShareMap.weightsOf par) τ x0
                      (t + 1) k)
              ∧ (∃ xstar, VotedOwnership.Simplex xstar
                  ∧ LeviesAndInheritance.levySuccessor γ lam
                        (OwnershipShareMap.weightsOf par) τ
                        xstar = xstar
                  ∧ ∀ k, τ / (Fintype.card I : ℝ) ≤ xstar k)
              ∧ ((1 - τ) * (wmax / wmin
                    + (Fintype.card I : ℝ) * wmax ^ 2
                      / wmin ^ 2) < 1
                  → ∃! xstar, VotedOwnership.Simplex xstar
                      ∧ LeviesAndInheritance.levySuccessor
                            γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ xstar = xstar
                      ∧ Tendsto
                          (LeviesAndInheritance.levyPath γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ x0)
                          atTop (𝓝 xstar)))
      ∧ ∀ c : ℝ, 0 < c → (∀ k, par.βi k = c)
          → con.lo = 1 → 0 ≤ γ
          → ∀ t, EqualPatienceFrozen.sharePathOf par con γ
              x0 t = x0)
```

### 82. `formal/EndogenousWealthDistribution.lean:778` — `equal_start_unequal_patience_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousWealthDistribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_start_unequal_patience_NEGATIVE :
    Monotone (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
          atTop (𝓝 0)
      ∧ ¬ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 (1 / 2))
```

### 83. `formal/EndogenousWealthDistribution.lean:823` — `small_levy_does_not_prevent_concentration_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousWealthDistribution [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem small_levy_does_not_prevent_concentration_NEGATIVE :
    ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x
      ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
            ![1 / 2, 5 / 6] (1 / 20) x = x
      ∧ (∀ i, (1 / 40 : ℝ) ≤ x i)
      ∧ (3 / 4 : ℝ) ≤ x 1
```

### 84. `formal/EndogenousWealthDistribution.lean:907` — `witness_distribution`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousWealthDistribution [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_distribution :
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      ∧ UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] 1
          = ![3 / 8, 5 / 8]
      ∧ CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
          = 17 / 32
      ∧ OwnershipShareMap.shareSuccessor
            (OwnershipShareMap.witnessParamsOf 1)
            OwnershipShareMap.witnessConstitution (1 / 4)
            ![1 / 2, 1 / 2]
          = ![3 / 8, 5 / 8]
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
          atTop (𝓝 0)
      ∧ CaptureConcentration.herf (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          = 5 / 8
      ∧ CaptureConcentration.herf (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          ≤ 3 / 4
      ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
            ![1 / 2, 5 / 6] (1 / 4) ![1 / 4, 3 / 4]
          = ![1 / 4, 3 / 4]
      ∧ (∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x
          ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
                ![1 / 2, 5 / 6] (1 / 20) x = x
          ∧ (∀ i, (1 / 40 : ℝ) ≤ x i)
          ∧ (3 / 4 : ℝ) ≤ x 1)
      ∧ (1 - 1 / 2 : ℝ) * (1 / 4) / (Fintype.card (Fin 2) : ℝ)
            / (1 + 1 / 4) = 1 / 20
      ∧ 0 < ConstrainedShares.stepK (1 / 4) (1 / 2)
            ![1 / 2, 5 / 6] ![0, 1] 0
      ∧ (∑ i, wealthOf (![3 / 4, 1 / 4] : Fin 2 → ℝ) 8 i) = 8
      ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
      ∧ ∀ s : Fin 2, CaptureConcentration.herf
            (StochasticOwnershipLimit.returnStep
              (StochasticOwnershipLimit.luckReturns s)
              StochasticOwnershipLimit.luckStart) = 5 / 9
```

### 85. `formal/EndogenousWealthDistribution.lean:1009` — `long_run_distribution_characterisation_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: EndogenousWealthDistribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem long_run_distribution_characterisation_witness :
    Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            (OwnershipShareMap.weightsOf
              (OwnershipShareMap.witnessParamsOf 1))
            ![1 / 2, 1 / 2] t 1)
        atTop (𝓝 1) ∧
      ∀ j : Fin 2, j ≠ 1 →
        Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath (1 / 4) 1
                (OwnershipShareMap.weightsOf
                  (OwnershipShareMap.witnessParamsOf 1))
                ![1 / 2, 1 / 2] t j)
            atTop (𝓝 0)
```

### 86. `formal/EntrantDilutionRace.lean:109` — `fixed_shares_dilute_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EntrantDilutionRace [fixed]
- Assumptions: named hypotheses: hS

```lean
theorem fixed_shares_dilute_NEGATIVE {S p₁ p₂ : ℝ}
    (hS : 0 < S) (hp₁ : 0 < p₁) (hp₂ : p₁ < p₂) :
    ownershipPerCapita S p₂ < ownershipPerCapita S p₁ ∧
    ownershipPerCapita S p₂ ≠ ownershipPerCapita S p₁
```

### 87. `formal/EnvStationary.lean:252` — `shares`

- Verdict: long-run share (unsure)
- Economy: EnvStationary
- Assumptions: named hypotheses: hgood, hne, hGd, hfull

```lean
theorem shares (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty)
    (hGd : MeasurableSet Gd) (hθ : MeasurePreserving θ μ μ) (hfull : ∀ᵐ ω ∂μ, pst ω ∈ GapStationary.Ω₀ Gd)
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => ShareDynamics.next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Sx) :
    (∀ x ∈ Sx, ∀ f : (H → ℝ) →ᵇ ℝ≥0,
      Tendsto (fun n => ∫⁻ ω, (f (Xf (Tw gW eW (L + L)) n ω x) : ℝ≥0∞) ∂μ) atTop
        (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂(μ.map (Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀))))) ∧
    (∀ᵐ ω ∂μ, Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ (θ ω)
      = Tw gW eW (L + L) (ω 0) (Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ ω)) ∧
    (∀ Z' : (ℤ → B) → H → ℝ, (∀ᵐ ω ∂μ, Z' ω ∈ Sx) →
      (∀ᵐ ω ∂μ, Z' (θ ω) = Tw gW eW (L + L) (ω 0) (Z' ω)) →
      ∀ᵐ ω ∂μ, Z' ω = Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ ω)
```

### 88. `formal/EqualPatienceFrozen.lean:338` — `grant_moves_shares`

- Verdict: long-run share (unsure)
- Economy: EqualPatienceFrozen [Simplex, Equilibrium]
- Assumptions: named hypotheses: hc, hlam0, hlam1, hx0, hlam, hmove

```lean
theorem grant_moves_shares
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi lam : ℝ) (hγi : 0 < γi) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed con
      (sharePathOf par con γi x0 t) = lam)
    (hmove : ∃ i, x0 i ≠ 1 / (Fintype.card I : ℝ)) :
    (∀ t i, sharePathOf par con γi x0 t i
        - 1 / (Fintype.card I : ℝ)
      = VotedOwnership.rho γi lam ^ t
          * (x0 i - 1 / (Fintype.card I : ℝ))) ∧
    (∀ i, Tendsto (fun t => sharePathOf par con γi x0 t i)
        atTop (𝓝 (1 / (Fintype.card I : ℝ)))) ∧
    sharePathOf par con γi x0 1 ≠ x0
```

### 89. `formal/EqualPatienceN.lean:91` — `jointPath_converges`

- Verdict: share limit / convergence
- Economy: EqualPatienceN [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hc, hs0

```lean
theorem jointPath_converges [Nonempty I] (γ lam c : ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hc : 0 < c) (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => jointPath γ lam (fun _ => c) s0 t i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ)))
```

### 90. `formal/EquilibriumIssuance.lean:141` — `equal_issuance_equilibrium_converges`

- Verdict: share limit / convergence
- Economy: EquilibriumIssuance [equilibrium]
- Assumptions: named hypotheses: hq, hd, hg

```lean
theorem equal_issuance_equilibrium_converges (q d g σ c x0 : ℝ) (hq : 0 < q) (hd : 0 ≤ d)
    (hg : 0 < g) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    Tendsto (eqShareAt q d g σ c x0) atTop (𝓝 c)
```

### 91. `formal/EquilibriumIssuance.lean:169` — `witness_equal_issuance_equilibrium_converges`

- Verdict: secondary / bundle (unsure direct)
- Economy: EquilibriumIssuance [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_equal_issuance_equilibrium_converges :
    (0 < (2 : ℝ)) ∧ (0 ≤ (1 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ (0 < (1 / 2 : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ 1) ∧
    Tendsto (eqShareAt 2 1 1 (1 / 2) (1 / 2) (1 / 4)) atTop (𝓝 (1 / 2))
```

### 92. `formal/EquilibriumIssuance.lean:182` — `equal_issuance_equilibrium_converges_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: EquilibriumIssuance [equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem equal_issuance_equilibrium_converges_NEGATIVE :
    (0 < (2 : ℝ)) ∧ (0 ≤ (1 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ¬ (0 < (0 : ℝ)) ∧
    ((0 : ℝ) ≤ 1) ∧
    ¬ Tendsto (eqShareAt 2 1 1 0 (1 / 2) (1 / 4)) atTop (𝓝 (1 / 2))
```

### 93. `formal/ErgodicShares.lean:61` — `log_sum_atTop`

- Verdict: long-run share (unsure)
- Economy: ErgodicShares
- Assumptions: named hypotheses: hgap

```lean
theorem log_sum_atTop (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} {h k : Hh}
    (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν) :
    ∀ᵐ y ∂ν, Tendsto (fun n => ∑ i ∈ range n, RandomShares.d g h k (y i)) atTop atTop
```

### 94. `formal/ErgodicShares.lean:90` — `share_one_ae`

- Verdict: ergodic / almost-sure share
- Economy: ErgodicShares
- Assumptions: named hypotheses: hg, hgap, hx, hstep

```lean
theorem share_one_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k = x y t h / x y t k * (g h (y t) / g k (y t))) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n h / ∑ k, x y n k) atTop (𝓝 1)
```

### 95. `formal/ErgodicShares.lean:120` — `contrib_ratio_zero_ae`

- Verdict: ergodic / almost-sure share
- Economy: ErgodicShares
- Assumptions: named hypotheses: hg, hgap, he, hek, hx, hxh, hnext, hx0

```lean
theorem contrib_ratio_zero_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s)
    {h k : Hh} (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 ≤ x y t j) (hxh : ∀ y t, 0 < x y t h)
    (hnext : ∀ y t, x y (t + 1) = ShareDynamics.next (x y t) (fun j => g j (y t)) (e t))
    (hx0 : ∀ y, 0 < x y 0 k) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0)
```

### 96. `formal/ErgodicShares.lean:181` — `share_one_ae_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ErgodicShares
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_one_ae_witness :
    ∀ᵐ _y ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))),
      Tendsto (fun n => ![(2 : ℝ) ^ n, 1] 0 / ∑ k, ![(2 : ℝ) ^ n, 1] k)
        atTop (𝓝 1)
```

### 97. `formal/ErgodicShares.lean:222` — `share_one_ae_hgap_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: ErgodicShares
- Assumptions: named hypotheses: h

```lean
theorem share_one_ae_hgap_drop_NEGATIVE :
    Ergodic shift (Measure.dirac (fun _ : ℕ => (0 : Fin 1))) ∧
      (∀ (h : Fin 2) (s : Fin 1), 0 < (fun _ _ => (1 : ℝ)) h s) ∧
      (∀ (_y : ℕ → Fin 1) (_t : ℕ) (h : Fin 2), 0 < (![1, 1] : Fin 2 → ℝ) h) ∧
      (∀ (_y : ℕ → Fin 1) (_t : ℕ) (k : Fin 2),
        (![1, 1] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) k =
          (![1, 1] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) k * ((1 : ℝ) / 1)) ∧
      ¬ (∀ k : Fin 2, k ≠ 0 →
          ∫ y, Real.log ((fun _ _ => (1 : ℝ)) k (y 0))
              ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))) <
            ∫ y, Real.log ((fun _ _ => (1 : ℝ)) 0 (y 0))
              ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1)))) ∧
      ¬ ∀ᵐ _y ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))),
          Tendsto (fun _n : ℕ => (![1, 1] : Fin 2 → ℝ) 0 /
            ∑ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k) atTop (𝓝 1)
```

### 98. `formal/ExactClearing.lean:356` — `budget_lhc`

- Verdict: long-run share (unsure)
- Economy: MaximumTheorem
- Assumptions: named hypotheses: hy, hq

```lean
theorem budget_lhc (M : ℝ) (ω : S → ℝ) (hω : ∀ s, 0 < ω s) (p : ↥(simplex S))
    (y : S → ℝ) (hy : y ∈ budget M ω p.1) (q : ℕ → ↥(simplex S))
    (hq : Tendsto q atTop (𝓝 p)) :
    ∃ w : ℕ → (S → ℝ), (∀ n, w n ∈ budget M ω (q n).1) ∧ Tendsto w atTop (𝓝 y)
```

### 99. `formal/FinalCapstone.lean:418` — `acceptance_tests_final`

- Verdict: secondary / bundle (unsure direct)
- Economy: FinalCapstone [Simplex, Equilibrium]
- Assumptions: hypothesis bundles: ParamsValid

```lean
theorem acceptance_tests_final :
    (OwnershipCapstone.witnessAssumptions.par
          = OwnershipShareMap.witnessParamsOf 1
        ∧ OwnershipCapstone.witnessAssumptions.x0
          = ![1 / 2, 1 / 2]
        ∧ VotedOwnership.Simplex
            (OwnershipShareMap.shareSuccessor
              OwnershipCapstone.witnessAssumptions.par
              OwnershipCapstone.witnessAssumptions.con (1 / 4)
              OwnershipCapstone.witnessAssumptions.x0)
        ∧ OwnershipShareMap.shareSuccessor
              OwnershipCapstone.witnessAssumptions.par
              OwnershipCapstone.witnessAssumptions.con (1 / 4)
              OwnershipCapstone.witnessAssumptions.x0
            = ![3 / 8, 5 / 8]
        ∧ Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath (1 / 4) 1
                (OwnershipShareMap.weightsOf
                  OwnershipCapstone.witnessAssumptions.par)
                OwnershipCapstone.witnessAssumptions.x0 t 1)
            atTop (𝓝 1)
        ∧ (∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss
            ∧ ConstrainedShares.stepK (1 / 4) (1 / 2)
                (OwnershipShareMap.weightsOf
                  OwnershipCapstone.witnessAssumptions.par)
                ss = ss
            ∧ ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i)
        ∧ (1 / 10 : ℝ) ≤ ConstrainedShares.stepK (1 / 4) 0
              (OwnershipShareMap.weightsOf
                OwnershipCapstone.witnessAssumptions.par)
              OwnershipCapstone.witnessAssumptions.x0 0
        ∧ ∀ t, EqualPatienceFrozen.sharePathOf
              EqualPatienceFrozen.witnessParams
              EqualPatienceFrozen.witnessConstitution (1 / 4)
              ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4])
    ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1)
            (Fin 1))
          (_V : ParamsValid par)
          (b : InvariantDomainAndTruncation.DomainBounds)
          (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
          (s0 : ESCBookBudgetDynamics.EndogenousState
            (Fin 1) Unit (Fin 1)),
          0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
          GovernedEconomyFinite.GovernedCompatibility par b
            game s0 ∧
          ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P
```

### 100. `formal/GateControlConcentration1866.lean:130` — `gate_concentration_canonical`

- Verdict: concentration / vanishing share
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem gate_concentration_canonical :
    gateConcentration canonicalGateControl canonicalHolders =
      2 / 7
```

### 101. `formal/GateControlConcentration1866.lean:145` — `gateControlConcentration1866_PARTIAL`

- Verdict: concentration / vanishing share
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem gateControlConcentration1866_PARTIAL :
    gateConcentration canonicalGateControl canonicalHolders =
        2 / 7 ∧
      gateConcentration canonicalGateControl canonicalHolders <
        gamma canonicalMatrix canonicalHolders ∧
      gateCount canonicalGateControl bank = 2 ∧
      gateCount canonicalGateControl registry = 2 ∧
      gateCount canonicalGateControl verifierInst = 1 ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank ∧
      bankResources.infraControl > registryResources.infraControl
```

### 102. `formal/GateControlConcentration1866.lean:187` — `gate_concentration_misses_capture_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem gate_concentration_misses_capture_NEGATIVE :
    gateConcentration canonicalGateControl canonicalHolders =
        2 / 7 ∧
      effectiveGateCount capturedGovernance canonicalGateControl
          ⟨9⟩ = 7 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8
```

### 103. `formal/GateControlConcentration1866.lean:207` — `gate_concentration_not_gamma_hollow`

- Verdict: concentration / vanishing share
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem gate_concentration_not_gamma_hollow :
    gateConcentration canonicalGateControl canonicalHolders ≠
        gamma canonicalMatrix canonicalHolders ∧
      canonicalGateControl.length = 7 ∧
      canonicalMatrix.assignments.length = 9 ∧
      holderCount canonicalMatrix registry = 3 ∧
      gateCount canonicalGateControl registry = 2
```

### 104. `formal/GateNegativeAtlasUpdate.lean:88` — `negative_atlas_update`

- Verdict: secondary / bundle (unsure direct)
- Economy: GateNegativeAtlasUpdate [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_atlas_update :
    (∀ (γ : ℕ → ℝ), (∀ t, 0 ≤ γ t) → ∀ n x0 : ℝ, x0 ≠ 1 / n →
      ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))) ∧
    (∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2)) ∧
    (∀ (m : EndogenousPriceDiscovery.PriceMarket),
      0 < m.demandSlope → 0 < m.supplySlope →
      ∀ p : ℝ, p ≠ EndogenousPriceDiscovery.clearingPrice m →
      (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
        EndogenousPriceDiscovery.nextPrice m p
          ≠ EndogenousPriceDiscovery.clearingPrice m) ∧
      (m.adjustmentSpeed = 0 →
        EndogenousPriceDiscovery.nextPrice m p = p ∧
          EndogenousPriceDiscovery.excess m p ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice { m with
          demandIntercept := m.demandIntercept
            + (m.demandSlope + m.supplySlope) }
        = EndogenousPriceDiscovery.clearingPrice m + 1) ∧
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption) ∧
    (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
```

### 105. `formal/GateNegativeAtlasUpdate.lean:175` — `headline_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: GateNegativeAtlasUpdate [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_witness :
    (∀ (γ : ℕ → ℝ), (∀ t, 0 ≤ γ t) → ∀ n x0 : ℝ, x0 ≠ 1 / n →
      ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))) ∧
    (∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2)) ∧
    (∀ (m : EndogenousPriceDiscovery.PriceMarket),
      0 < m.demandSlope → 0 < m.supplySlope →
      ∀ p : ℝ, p ≠ EndogenousPriceDiscovery.clearingPrice m →
      (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
        EndogenousPriceDiscovery.nextPrice m p
          ≠ EndogenousPriceDiscovery.clearingPrice m) ∧
      (m.adjustmentSpeed = 0 →
        EndogenousPriceDiscovery.nextPrice m p = p ∧
          EndogenousPriceDiscovery.excess m p ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice { m with
          demandIntercept := m.demandIntercept
            + (m.demandSlope + m.supplySlope) }
        = EndogenousPriceDiscovery.clearingPrice m + 1) ∧
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption) ∧
    (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0) := negative_atlas_update

/-- **Strict witness.** Atlas legs at concrete values: unit
issuance from `0` against equal share `1/2`, the constant-share
leg at unit values with distinct ratios `1` and `1/2`, witness
market at price `0`, exhibit dominance and non-selection. -/
theorem concrete_atlas_witness :
    (¬ Tendsto (ShareConvergence.path (fun _ => 1) 1 2 0)
        atTop (𝓝 (1 / 2))) ∧
    ¬ ((1 / 4 : ℝ) * 1 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 1) * 1 ∧
        (1 / 4 : ℝ) * 2 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 2) * 1) ∧
    ((EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          * (EndogenousPriceDiscovery.witnessMarket.demandSlope
            + EndogenousPriceDiscovery.witnessMarket.supplySlope)
        = 2 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0
          ≠ EndogenousPriceDiscovery.clearingPrice
            EndogenousPriceDiscovery.witnessMarket) ∧
      (EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          = 0 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0 = 0 ∧
          EndogenousPriceDiscovery.excess
            EndogenousPriceDiscovery.witnessMarket 0 ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice
          { EndogenousPriceDiscovery.witnessMarket with
            demandIntercept
```

### 106. `formal/GateNegativeAtlasUpdate.lean:208` — `concrete_atlas_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: GateNegativeAtlasUpdate [clearing]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concrete_atlas_witness :
    (¬ Tendsto (ShareConvergence.path (fun _ => 1) 1 2 0)
        atTop (𝓝 (1 / 2))) ∧
    ¬ ((1 / 4 : ℝ) * 1 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 1) * 1 ∧
        (1 / 4 : ℝ) * 2 + (1 - 1 / 2) * 1
          = (1 / 2) * (1 - 1 / 2 + 2) * 1) ∧
    ((EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          * (EndogenousPriceDiscovery.witnessMarket.demandSlope
            + EndogenousPriceDiscovery.witnessMarket.supplySlope)
        = 2 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0
          ≠ EndogenousPriceDiscovery.clearingPrice
            EndogenousPriceDiscovery.witnessMarket) ∧
      (EndogenousPriceDiscovery.witnessMarket.adjustmentSpeed
          = 0 →
        EndogenousPriceDiscovery.nextPrice
            EndogenousPriceDiscovery.witnessMarket 0 = 0 ∧
          EndogenousPriceDiscovery.excess
            EndogenousPriceDiscovery.witnessMarket 0 ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice
          { EndogenousPriceDiscovery.witnessMarket with
            demandIntercept
```

### 107. `formal/GatekeeperConcentration1851.lean:114` — `canonical_concentration`

- Verdict: concentration / vanishing share
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem canonical_concentration :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      gamma concentratedMatrix [registry] = 1 ∧
      dimensionCount canonicalMatrix registry informationPowers = 2 ∧
      dimensionCount canonicalMatrix verifierInst informationPowers = 1 ∧
      dimensionCount canonicalMatrix bank informationPowers = 0 ∧
      dimensionCount canonicalMatrix bank [Power.authorization] = 1 ∧
      dimensionCount canonicalMatrix registry [Power.authorization] = 0 ∧
      dimensionCount canonicalMatrix ruleAuthority [Power.amendment] = 1 ∧
      dimensionCount canonicalMatrix bank [Power.amendment] = 0 ∧
      controlledCount canonicalGovernance registry canonicalHolders = 1 ∧
      effectiveCount canonicalGovernance canonicalMatrix registry = 3
```

### 108. `formal/GrantKeepsEveryone.lean:37` — `not_vanish`

- Verdict: concentration / vanishing share
- Economy: GrantKeepsEveryone [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hs0

```lean
theorem not_vanish [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0) (i : I) :
    ¬ Tendsto (fun t => jointPath γ lam β s0 t i) atTop (𝓝 0)
```

### 109. `formal/GrantKeepsEveryone.lean:47` — `grant_contrast`

- Verdict: long-run share (unsure)
- Economy: GrantKeepsEveryone [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hs0, hj, hb

```lean
theorem grant_contrast [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j)
    (hb : β i < β j) :
    Tendsto (fun t => jointPath γ 1 β s0 t i) atTop (𝓝 0)
      ∧ ¬ Tendsto (fun t => jointPath γ lam β s0 t i) atTop (𝓝 0)
```

### 110. `formal/GrowingState.lean:134` — `grow_path`

- Verdict: long-run share (unsure)
- Economy: GrowingState
- Assumptions: named hypotheses: hnt, hg0, hg, hlt

```lean
theorem grow_path (j : J) (i : H)
    (hnt : ∀ t, (market (grow γ hγ lam hl0 hl1 x g0 t).hN (x t)
      (grow γ hγ lam hl0 hl1 x g0 t).s).2.2 = (grow γ hγ lam hl0 hl1 x g0 t).s.ownership) :
    ∀ t, sh (grow γ hγ lam hl0 hl1 x g0 t) j i
      = ShareConvergence.path γ lam (Fintype.card H) (sh g0 j i) t
  | 0 => rfl
  | t + 1 => by
    rw [grow_share]
    show _ = ShareConvergence.step (γ t) lam (Fintype.card H)
      (ShareConvergence.path γ lam (Fintype.card H) (sh g0 j i) t)
    rw [← grow_path j i hnt t]
    congr 1
    simp only [sh, mstep, step_ownership, hnt t]

theorem grow_converges (j : J) (i : H)
    (hnt : ∀ t, (market (grow γ hγ lam hl0 hl1 x g0 t).hN (x t)
      (grow γ hγ lam hl0 hl1 x g0 t).s).2.2 = (grow γ hγ lam hl0 hl1 x g0 t).s.ownership)
    {g0' : ℝ} (hg0 : 0 < g0') (hg : ∀ t, g0' ≤ γ t) (hlt : lam < 1) :
    Tendsto (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 111. `formal/GrowingState.lean:148` — `grow_converges`

- Verdict: share limit / convergence
- Economy: GrowingState
- Assumptions: named hypotheses: hnt, hg0, hg, hlt

```lean
theorem grow_converges (j : J) (i : H)
    (hnt : ∀ t, (market (grow γ hγ lam hl0 hl1 x g0 t).hN (x t)
      (grow γ hγ lam hl0 hl1 x g0 t).s).2.2 = (grow γ hγ lam hl0 hl1 x g0 t).s.ownership)
    {g0' : ℝ} (hg0 : 0 < g0') (hg : ∀ t, g0' ≤ γ t) (hlt : lam < 1) :
    Tendsto (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 112. `formal/HeterogeneousHouseholdWelfare.lean:516` — `share_weighted_welfare_concentrates`

- Verdict: long-run share (unsure)
- Economy: HeterogeneousHouseholdWelfare [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem share_weighted_welfare_concentrates {I : Type*} [Fintype I] [Nonempty I] {γ : ℝ} {β x0 : I →
    ℝ} {i : I} {u : I → ℝ → ℝ} {c : I → ℝ} (hγ : 0 ≤ γ) (hβ : ∀ j : I, 0 < β j) (hx0 :
    VotedOwnership.Simplex x0) (hi0 : 0 < x0 i) (hmax : ∀ j : I, j ≠ i → β j < β i) : Filter.Tendsto
    (fun t : ℕ => aggregateWelfare (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) u c) Filter.atTop
    (nhds (u i (c i)))
```

### 113. `formal/HighRiskLimit.lean:287` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: HighRiskLimit
- Assumptions: named hypotheses: hpos, hv

```lean
theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (i : H) :
    Tendsto (fun t => x ((rstep θ κ v)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 114. `formal/HighRiskLimit.lean:305` — `share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: HighRiskLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_witness :
    (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 2 ∧
      Tendsto (fun t => x ((rstep 1 1 2)^[t] (![1, 3] : Fin 2 → ℝ)) 0)
        atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 115. `formal/HighRiskLimit.lean:319` — `share_tendsto_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: HighRiskLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_NEGATIVE :
    (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧ ¬ (0 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 2 ∧
      ¬ Tendsto (fun t => x ((rstep 0 1 2)^[t] (![1, 3] : Fin 2 → ℝ)) 0)
        atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 116. `formal/HoldingsContribution.lean:78` — `share_limit`

- Verdict: share limit / convergence
- Economy: HoldingsContribution
- Assumptions: named hypotheses: hk, ha, hN

```lean
theorem share_limit {k : ℝ} (hk : 0 < k) {u0 a : H → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hN : 0 < ∑ j, u0 j) (i : H) :
    Tendsto (fun t => share k u0 a t i) atTop
      (𝓝 ((k * u0 i + a i) / (k * ∑ j, u0 j + ∑ j, a j)))
```

### 117. `formal/HoldingsContribution.lean:105` — `share_limit_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: HoldingsContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_witness :
    Filter.Tendsto (fun t => share 1 ![3, 1] ![1, 1] t 0) Filter.atTop (nhds (2 / 3)) ∧
      share 1 ![3, 1] (fun _ => 0) 2 0 = 3 / 4
```

### 118. `formal/HoldingsContribution.lean:120` — `share_limit_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: HoldingsContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_NEGATIVE :
    ¬ (0 : ℝ) < 0 ∧
    ¬ Filter.Tendsto (fun t => share 0 ![3, 1] ![0, 0] t 0) Filter.atTop
        (nhds ((0 * (![3, 1] : Fin 2 → ℝ) 0 + (![0, 0] : Fin 2 → ℝ) 0) /
          (0 * ∑ j, (![3, 1] : Fin 2 → ℝ) j + ∑ j, (![0, 0] : Fin 2 → ℝ) j)))
```

### 119. `formal/HorizonConvergence.lean:212` — `holdings_converge`

- Verdict: share limit / convergence
- Economy: HorizonConvergence
- Assumptions: named hypotheses: hR1

```lean
theorem holdings_converge {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (t : ℕ) : Tendsto (fun N : ℕ => aH R a₀ N t) atTop (𝓝 a₀)
```

### 120. `formal/HorizonGapLimit.lean:34` — `holding_gap_tendsto`

- Verdict: share limit / convergence
- Economy: HorizonGapLimit
- Assumptions: named hypotheses: hR1

```lean
theorem holding_gap_tendsto {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (ha₀ : 0 ≤ a₀) (t : ℕ) :
    Tendsto (fun d : ℕ => a₀ - aH R a₀ (t + d) t) atTop (𝓝 0)
```

### 121. `formal/HorizonLimit.lean:186` — `tendsto_shares`

- Verdict: share limit / convergence
- Economy: HorizonLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem tendsto_shares : Tendsto xT atTop (𝓝 (xp μ m φ κ A α s δ lam K0 x0))
```

### 122. `formal/HorizonLimit.lean:204` — `joint_limit`

- Verdict: share limit / convergence
- Economy: HorizonLimit [Simplex]
- Assumptions: named hypotheses: hs, hl0, hl1, h0, hx, hle, ht

```lean
theorem joint_limit [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0)
    {Tn tn : ℕ → ℕ} (hle : ∀ n, tn n ≤ Tn n) (ht : Tendsto tn atTop atTop) :
    Tendsto (fun n => KT (Tn n) (tn n)) atTop (𝓝 K) ∧
      Tendsto (fun n => LT (Tn n) (tn n)) atTop (𝓝 L) ∧
      Tendsto (fun n => wT (Tn n) (tn n)) atTop (𝓝 w) ∧
      Tendsto (fun n => rT (Tn n) (tn n)) atTop (𝓝 r) ∧
      ∀ i, Tendsto (fun n => xT (Tn n) (tn n) i) atTop (𝓝 (x i))
```

### 123. `formal/HorizonLimit.lean:226` — `diagonal`

- Verdict: long-run share (unsure)
- Economy: HorizonLimit [Simplex]
- Assumptions: named hypotheses: hs, hl0, hl1, h0, hx

```lean
theorem diagonal [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0) :
    Tendsto (fun T => KT T T) atTop (𝓝 K) ∧ Tendsto (fun T => LT T T) atTop (𝓝 L) ∧
      Tendsto (fun T => wT T T) atTop (𝓝 w) ∧ Tendsto (fun T => rT T T) atTop (𝓝 r) ∧
      ∀ i, Tendsto (fun T => xT T T i) atTop (𝓝 (x i))
```

### 124. `formal/HorizonLimit.lean:237` — `iterated_limit`

- Verdict: share limit / convergence
- Economy: HorizonLimit [Simplex]
- Assumptions: named hypotheses: hs, hl0, hl1, h0, hx

```lean
theorem iterated_limit [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0) :
    (∀ t, Tendsto (fun T => KT T t) atTop (𝓝 (Kp μ m φ A α s δ K0 t))) ∧
      Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) ∧
      Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) ∧ Tendsto (wp μ m φ A α s δ K0) atTop (𝓝 w) ∧
      Tendsto (rp μ m φ A α s δ K0) atTop (𝓝 r) ∧ Tendsto (γp μ m φ A α s δ K0) atTop (𝓝 γ) ∧
      ∀ i, Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i))
```

### 125. `formal/IdentificationLimits.lean:218` — `binding_share_one`

- Verdict: ergodic / almost-sure share
- Economy: IdentificationLimits
- Assumptions: named hypotheses: hbind, hdebt

```lean
theorem binding_share_one [Nonempty I] {e : RegimeEconomy I}
    (hbind : e.quantities.debt =
      e.quantities.chi * e.quantities.landValue)
    (hdebt : 0 < e.quantities.debt) :
    (regimeObservables e).landCollateralShare = 1
```

### 126. `formal/IdentificationLimits.lean:549` — `witness_binding_share_one_backfill`

- Verdict: secondary / bundle (unsure direct)
- Economy: IdentificationLimits
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_binding_share_one_backfill :
    r1Economy.quantities.debt
      = r1Economy.quantities.chi * r1Economy.quantities.landValue ∧
    (0 : ℝ) < r1Economy.quantities.debt ∧
    (regimeObservables r1Economy).landCollateralShare = 1
```

### 127. `formal/IdentificationLimits.lean:567` — `negative_binding_share_one_without_hbind_backfill`

- Verdict: secondary / bundle (unsure direct)
- Economy: IdentificationLimits
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem negative_binding_share_one_without_hbind_backfill :
    ∃ e : RegimeEconomy (Fin 2),
      (0 : ℝ) < e.quantities.debt ∧
      e.quantities.debt
        ≠ e.quantities.chi * e.quantities.landValue ∧
      (regimeObservables e).landCollateralShare ≠ 1
```

### 128. `formal/InfiniteAmendmentCycles.lean:644` — `cycle_or_capture`

- Verdict: long-run share (unsure)
- Economy: InfiniteAmendmentCycles [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem cycle_or_capture {γ : ℝ} {β x0 : Fin 3 → ℝ} {i : Fin 3}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ β' : ℝ, 0 ≤ β' → β' < 1 →
      ∃ eq : MixedStationaryVotingEquilibrium
          (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
          cyclePayG β', ∀ c, eq.p c = 1) ∧
    (∀ (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
      a.entrenched = true → c.amendQuota < 1 →
      ∀ᶠ t in atTop, ComputeConstitutionalAmendments.Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i})
```

### 129. `formal/InfiniteBoundary.lean:271` — `growth_no_bgp`

- Verdict: long-run share (unsure)
- Economy: InfiniteBoundary [Simplex]
- Assumptions: named hypotheses: hs, hg, hdg, hl0, hl1, h0, hx0

```lean
theorem growth_no_bgp [Nonempty I] (H : Hyp μ m φ A α i0) {g : ℝ} (hs : 0 < s)
    (hg : 0 < 1 + g) (hdg : δ + g ≤ 0) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ} (hx0 : Simplex x0) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x ∧ K 0 = K0 ∧ x 0 = x0) ∧
    (∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}, GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x →
      Tendsto (fun t => K t / tech g t) atTop atTop) ∧
    (∀ {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}, GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x →
      ∀ k : ℝ, ¬ ∀ t, K t = k * tech g t) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ IsStationary μ m φ κ A α (sg s g) (dg δ g) lam Ks Ls ws rs γs ℓs xs
```

### 130. `formal/InfiniteCapstone.lean:235` — `infinite_capstone`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteCapstone [Simplex, Equilibrium]
- Assumptions: hypothesis bundles: InfiniteAssumptions

```lean
theorem infinite_capstone
    (A : InfiniteAssumptions (I := I) (κ := κ) (J := J) (P := P)) :
    ∃ inf : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
        A.par A.menu A.b,
      inf.state = A.B.state ∧ inf.sel = A.B.sel ∧
      (∀ t, inf.price t =
        JointComputeFactorChoice.unitCost A.par.q A.par.a) ∧
      (∀ t,
        FiniteHorizonComputeEquilibriumExistence.DateConsistency
            A.par
            (InvariantDomainAndTruncation.truncationOf A.par A.b)
            (ctxOf A.par (inf.state t) (inf.sel t))
            (inf.state t).toDynamicState ∧
          ComputeMarketClearingMap.ClearingSelection A.par
            (InvariantDomainAndTruncation.truncationOf A.par A.b)
            (ctxOf A.par (inf.state t) (inf.sel t))
            (inf.state t).toDynamicState (inf.price t)) ∧
      (∀ i, TransversalityNoBubble.HouseholdTVC A.par A.menu A.b
        inf i) ∧
      (∀ i, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf A.par i)
        (TransversalityNoBubble.claimPrice A.par A.menu A.b
          inf)) ∧
      (∀ i, FiatNoBubble.Prices
          (TransversalityNoBubble.sdfOf A.par i)
          (TransversalityNoBubble.claimPrice A.par A.menu A.b inf)
          (TransversalityNoBubble.dividendOf A.par A.menu A.b
            inf) →
        (∀ t, 0 ≤ TransversalityNoBubble.dividendOf A.par A.menu
          A.b inf t) →
        ∀ t, HasSum (fun k =>
            TransversalityNoBubble.sdfOf A.par i (t + k + 1) *
              TransversalityNoBubble.dividendOf A.par A.menu A.b
                inf (t + k + 1))
          (TransversalityNoBubble.sdfOf A.par i t *
            TransversalityNoBubble.claimPrice A.par A.menu A.b
              inf t)) ∧
      Tendsto (fun t => (A.B.state t).K) atTop
          (𝓝 A.st.sStar.K) ∧
      Tendsto (fun t => (A.B.state t).Kc) atTop
          (𝓝 A.st.sStar.Kc) ∧
      (∀ i, Tendsto (fun t => (A.B.state t).x i) atTop
        (𝓝 (A.st.sStar.x i))) ∧
      (∀ i, Tendsto (fun t => (A.B.state t).ℓ i) atTop
        (𝓝 (A.st.sStar.ℓ i))) ∧
      (∀ j, Tendsto
        (fun t => (A.B.state t).stocks.serviceable j) atTop
        (𝓝 (A.st.sStar.stocks.serviceable j))) ∧
      Tendsto (fun t => (A.B.state t).stocks.cash) atTop
          (𝓝 A.st.sStar.stocks.cash) ∧
      Tendsto (fun t => (A.B.state t).stocks.reserve) atTop
          (𝓝 A.st.sStar.stocks.reserve) ∧
      Tendsto (fun t => (A.B.sel t).L) atTop (𝓝 A.st.sel.L) ∧
      (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        (A.B.state t).constitution = A.st.sStar.constitution) ∧
      (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        (A.B.state t).access = A.st.sStar.access) ∧
      (∀ γ lam : ℝ, 0 < γ → 0 ≤ lam → lam < 1 →
        (∀ t, (A.B.sel t).γi = γ) →
        (∀ t, (A.B.sel t).lamUsed = lam) →
        A.par.κ = OwnershipShareMap.weightsOf A.par →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
          ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf A.par) ss = ss ∧
          (∀ i, Tendsto (fun t => (A.B.state t).x i) atTop
            (𝓝 (ss i))) ∧
          ss = A.st.sStar.x ∧
          ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
              ≤ ss i ∧ 0 < ss i) ∧
      (∀ (bud : ComputeFirmBudgetPath.Budget)
          (Kc I' δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
          (Bnd : ℝ),
        (∀ t, Kc (t + 1)
          = (1 - (δw t + δr t + δo t)) * Kc t + I' t) →
        (ViabilityForever.ViableForever bud Kc I' δw δr δo
            Clearing Bnd ↔
          (∀ t, Clearing t) ∧
          (∀ t, ∑ s ∈ Finset.range t,
              ComputeReplacementPolicy.shortfall Kc I' δw δr δo s
            ≤ Kc 0 - Bnd) ∧
          (∀ t, 0 ≤ bud.cash0
            + ∑ s ∈ Finset.range t, bud.net s) ∧
          ∀ t, bud.reserve t ≤ bud.cash t)) ∧
      (∀ (f : ℕ → ℝ) (R : ℝ),
        (∀ t, 0 ≤ R + ∑ s ∈ Finset.range t, f s) ↔
          BddAbove (Set.range fun t =>
            -(∑ s ∈ Finset.range t, f s)) ∧
            ViabilityForever.prefixDeficit f ≤ R) ∧
      ∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := P) A.par A.menu A.b T,
        eq.state = inf.state ∧ eq.sel = inf.sel ∧
        eq.price = inf.price
```

### 131. `formal/InfiniteCapstone.lean:382` — `acceptance_tests_m5`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteCapstone [Simplex, Equilibrium]
- Assumptions: hypothesis bundles: ParamsValid

```lean
theorem acceptance_tests_m5 :
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      (∃ eq : ∀ T : ℕ, EndogenousEquilibrium (P := Unit) par menu b T,
        (∀ T : ℕ, (eq T).state 0 = s0) ∧
        ∀ (T T' t : ℕ), t ≤ min T T' →
          FiniteToInfinite.projState ((eq T).state t) =
            FiniteToInfinite.projState ((eq T').state t)) ∧
      s0.K = 1 ∧ s0.Kc = 1) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
        par menu b),
      (∀ i, TransversalityNoBubble.HouseholdTVC par menu b eq
        i) ∧
      ∀ i, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq)) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
        par menu b),
      st.sel.L = 1 / 4 ∧ st.sStar.K = 1 ∧ st.sStar.Kc = 1) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
        par menu b)
      (B : IntegratedConvergence.Basin (P := Unit) par menu b st),
      B.q = 1 - par.δ ∧
      Tendsto (fun t => (B.state t).K) atTop
        (𝓝 st.sStar.K) ∧
      Tendsto (fun t => (B.state t).Kc) atTop
        (𝓝 st.sStar.Kc)) ∧
    (ViabilityForever.ViableForever ViabilityForever.witnessBudget
        (fun _ => 4) (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 ∧
      ViabilityForever.prefixDeficit
        (fun s => (-(1 / 2 : ℝ) ^ s)) = 2) ∧
    ∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK (1 / 4) (1 / 2)
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1)) ss = ss ∧
      ss 0 < ss 1 ∧
      ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i
```

### 132. `formal/InfiniteCapstone.lean:459` — `boundaries_m5`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteCapstone
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem boundaries_m5 :
    ((∀ t : ℕ, Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        atTop (𝓝 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1| = 1) ∧
    (FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t)) ∧
    ¬ Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) atTop (𝓝 1) ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 (2 + T)) ∧
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) ∧
    (∃ (bud : Unit → ComputeFirmBudgetPath.Budget)
      (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable bud
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < 1) ∧
    (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
      CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25 ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}
```

### 133. `formal/InfiniteCapstone.lean:650` — `infinite_capstone_NEGATIVE_dropping_hlam1`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteCapstone
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem infinite_capstone_NEGATIVE_dropping_hlam1 :
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4 : ℝ) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 0) atTop (𝓝 0) ∧
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4 : ℝ) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) ∧
    ¬ ∃ ss : Fin 2 → ℝ,
      Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4 : ℝ) 1
            (OwnershipShareMap.weightsOf
              (OwnershipShareMap.witnessParamsOf 1))
            (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 0) atTop
        (𝓝 (ss 0)) ∧
      ∀ i, (1 / 20 : ℝ) ≤ ss i
```

### 134. `formal/InfiniteHorizonIssuance.lean:99` — `share_converges`

- Verdict: share limit / convergence
- Economy: InfiniteHorizonIssuance
- Assumptions: named hypotheses: hg

```lean
theorem share_converges (g σ c x0 : ℝ) (hg : 0 < g) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    Tendsto (shareAt g σ c x0) atTop (𝓝 c)
```

### 135. `formal/InfiniteHorizonIssuance.lean:126` — `witness_share_converges`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteHorizonIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_share_converges :
    (0 < (1 : ℝ)) ∧ (0 < (1 / 2 : ℝ)) ∧ ((1 / 2 : ℝ) ≤ 1) ∧
    Tendsto (shareAt 1 (1 / 2) (1 / 2) (1 / 4)) atTop (𝓝 (1 / 2))
```

### 136. `formal/InfiniteHorizonIssuance.lean:137` — `share_converges_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteHorizonIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_converges_NEGATIVE :
    (0 < (1 : ℝ)) ∧ ¬ (0 < (0 : ℝ)) ∧ ((0 : ℝ) ≤ 1) ∧
    ¬ Tendsto (shareAt 1 0 (1 / 2) (1 / 4)) atTop (𝓝 (1 / 2))
```

### 137. `formal/InfiniteReproducingEconomy.lean:440` — `ownership_grant_limit`

- Verdict: share limit / convergence
- Economy: InfiniteReproducingEconomy [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hlamt, hid

```lean
theorem ownership_grant_limit
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P))
    (γ lam : ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hγt : ∀ t : ℕ, (E.inf.sel t).γi = γ)
    (hlamt : ∀ t : ℕ, (E.inf.sel t).lamUsed = lam)
    (hid : E.A.par.κ = OwnershipShareMap.weightsOf E.A.par) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam
          (OwnershipShareMap.weightsOf E.A.par) ss = ss ∧
      (∀ i : I, Tendsto (fun t => (E.inf.state t).x i) atTop
        (𝓝 (ss i))) ∧
      ss = E.A.st.sStar.x ∧
      ∀ i : I, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ss i ∧ 0 < ss i
```

### 138. `formal/InfiniteReproducingEconomy.lean:529` — `supplied_infinite_economy_projection_bundle`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteReproducingEconomy [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem supplied_infinite_economy_projection_bundle
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
      (E.finite T).sel t = E.inf.sel t ∧
      (E.finite T).price t = E.inf.price t) ∧
    (∀ t : ℕ, E.inf.state t ∈
        InvariantDomainAndTruncation.InvariantStates
          E.A.par E.A.menu E.A.b ∧
      DerivedRegime E.A.par E.A.b (E.inf.state t)
        (E.inf.sel t) ∧
      E.inf.price t
        = JointComputeFactorChoice.unitCost E.A.par.q
            E.A.par.a ∧
      E.A.par.θ * expenditureAt E.A.par (E.inf.state t)
            (E.inf.sel t)
          = E.A.par.γ * outputAt E.A.par (E.inf.state t)
              (E.inf.sel t) ∧
      (E.inf.state (t + 1)).K
        = (1 - E.A.par.δ) * (E.inf.state t).K
            + (E.inf.sel t).alloc ∧
      (E.inf.state (t + 1)).x = ConstrainedShares.stepK
          (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ
          (E.inf.state t).x ∧
      VotedOwnership.Simplex (E.inf.state t).x) ∧
    Tendsto (fun t => (E.inf.state t).K) atTop
        (𝓝 E.A.st.sStar.K) ∧
    Tendsto (fun t => (E.inf.state t).Kc) atTop
        (𝓝 E.A.st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (E.inf.state t).x i) atTop
      (𝓝 (E.A.st.sStar.x i))) ∧
    Tendsto (fun t => (E.inf.sel t).L) atTop
        (𝓝 E.A.st.sel.L) ∧
    E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
    (∀ i : I, TransversalityNoBubble.HouseholdTVC E.A.par
      E.A.menu E.A.b E.inf i) ∧
    (∀ i : I, FiatNoBubble.TVC
      (TransversalityNoBubble.sdfOf E.A.par i)
      (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b
        E.inf)) ∧
    (∀ i : I, FiatNoBubble.Prices
        (TransversalityNoBubble.sdfOf E.A.par i)
        (TransversalityNoBubble.claimPrice E.A.par E.A.menu
          E.A.b E.inf)
        (TransversalityNoBubble.dividendOf E.A.par E.A.menu
          E.A.b E.inf) →
      (∀ t : ℕ, 0 ≤ TransversalityNoBubble.dividendOf E.A.par
          E.A.menu E.A.b E.inf t) →
      ∀ t : ℕ, HasSum (fun k =>
          TransversalityNoBubble.sdfOf E.A.par i (t + k + 1)
            * TransversalityNoBubble.dividendOf E.A.par
                E.A.menu E.A.b E.inf (t + k + 1))
        (TransversalityNoBubble.sdfOf E.A.par i t
          * TransversalityNoBubble.claimPrice E.A.par E.A.menu
              E.A.b E.inf t)) ∧
    (∀ (γ lam : ℝ), 0 < γ → 0 ≤ lam → lam < 1 →
      (∀ t : ℕ, (E.inf.sel t).γi = γ) →
      (∀ t : ℕ, (E.inf.sel t).lamUsed = lam) →
      E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
      ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
        ss = E.A.st.sStar.x ∧
        ∀ i : I, (1 - lam) * γ / (Fintype.card I : ℝ)
            / (1 + γ) ≤ ss i ∧ 0 < ss i)
```

### 139. `formal/InfiniteReproducingEconomy.lean:728` — `boundaries_negative`

- Verdict: secondary / bundle (unsure direct)
- Economy: InfiniteReproducingEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem boundaries_negative
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ t : ℕ, E.inf.price t
      = JointComputeFactorChoice.unitCost E.A.par.q
          E.A.par.a) ∧
    (∃ (δ K alloc K' : ℝ), K' = (1 - δ) * K + alloc ∧
      alloc ≠ δ * K ∧ K' ≠ K) ∧
    ((∀ t : ℕ, Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        atTop (𝓝 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1|
        = 1) ∧
    ¬ Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) atTop (𝓝 1) ∧
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1)
```

### 140. `formal/InstitutionalStabilityAndBasins1879.lean:163` — `basin_not_concentration_hollow`

- Verdict: concentration / vanishing share
- Economy: InstitutionalAccessControl
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem basin_not_concentration_hollow :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      InContestableBasin ⟨3, 80, true⟩ ∧
      ¬ InContestableBasin ⟨4, 80, true⟩ ∧
      proposalScore canonicalMechanism proposalA = 5 ∧
      proposalScore canonicalMechanism proposalB = 2 ∧
      captureMargin = 3 ∧
      proposalScore
          { canonicalMechanism with weights := [5, 3, 4] }
          proposalB = 4
```

### 141. `formal/IntegrableGap.lean:198` — `shares_drift`

- Verdict: long-run share (unsure)
- Economy: IntegrableGap
- Assumptions: named hypotheses: hT, hGpos, hFm, hFi, hE, hx0, hek, hneg

```lean
theorem shares_drift (hT : MeasurePreserving T μ μ) {G : Ω → H → ℝ} (hGpos : ∀ ω j, 0 < G ω j)
    {h k : H} (hFm : Measurable fun ω => Real.log (G ω k) - Real.log (G ω h))
    (hFi : Integrable (fun ω => Real.log (G ω k) - Real.log (G ω h)) μ)
    {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t j, 0 ≤ E ω t j) {x0 : H → ℝ} (hx0 : ∀ j, 0 < x0 j)
    (hek : ∀ ω t, E ω t k = 0)
    (hneg : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
      ∫ ω in A, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0)
```

### 142. `formal/IntegrableGap.lean:211` — `shares_ergodic_int`

- Verdict: ergodic / almost-sure share
- Economy: IntegrableGap
- Assumptions: named hypotheses: hT, herg, hGpos, hFm, hFi, hE, hx0, hek, hneg

```lean
theorem shares_ergodic_int (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) {G : Ω → H → ℝ}
    (hGpos : ∀ ω j, 0 < G ω j) {h k : H} (hFm : Measurable fun ω => Real.log (G ω k) - Real.log (G ω h))
    (hFi : Integrable (fun ω => Real.log (G ω k) - Real.log (G ω h)) μ)
    {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t j, 0 ≤ E ω t j) {x0 : H → ℝ} (hx0 : ∀ j, 0 < x0 j)
    (hek : ∀ ω t, E ω t k = 0) (hneg : ∫ ω, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0)
```

### 143. `formal/IntegrableGap.lean:235` — `shares_ergodic_int_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: IntegrableGap
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_ergodic_int_witness :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
          ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
          / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0)
```

### 144. `formal/IntegrableGap.lean:280` — `shares_ergodic_int_hneg_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: IntegrableGap
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_ergodic_int_hneg_drop_NEGATIVE :
    MeasurePreserving id (Measure.dirac ()) (Measure.dirac ()) ∧
      Ergodic id (Measure.dirac ()) ∧
      (∀ (ω : Unit) (j : Fin 2), 0 < (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω j) ∧
      Measurable (fun ω : Unit => Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
        - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) ∧
      Integrable (fun ω : Unit => Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
        - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) (Measure.dirac ()) ∧
      (∀ (ω : Unit) (t : ℕ) (j : Fin 2), 0 ≤ (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t j) ∧
      (∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j) ∧
      (∀ (ω : Unit) (t : ℕ), (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t 1 = (0 : ℝ)) ∧
      ¬ (∫ ω, (Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
          - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) ∂(Measure.dirac ()) < 0) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()),
          Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
              (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
              / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
                  ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0)
```

### 145. `formal/IntegratedStability.lean:197` — `varying_converge`

- Verdict: share limit / convergence
- Economy: IntegratedStability [Simplex]
- Assumptions: named hypotheses: hlim, hl0, hl1, hss, hf, hx0

```lean
theorem varying_converge (γ : ℕ → ℝ) (lam γs : ℝ) (κ ss x0 : I → ℝ) (hγ : ∀ t, 0 < γ t)
    (hlim : Tendsto γ atTop (𝓝 γs)) (hγs : 0 < γs) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γs lam κ ss = ss) (hx0 : Simplex x0)
    (i : I) : Tendsto (fun t => sharePath γ lam κ x0 t i) atTop (𝓝 (ss i))
```

### 146. `formal/IntegratedStability.lean:426` — `shares_converge`

- Verdict: share limit / convergence
- Economy: IntegratedStability [Simplex]
- Assumptions: named hypotheses: hs, hl0, hl1, h0, hx0

```lean
theorem shares_converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {K0 : ℝ} (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) (i : I) :
    Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i))
```

### 147. `formal/IntegratedStability.lean:440` — `integrated_converge`

- Verdict: share limit / convergence
- Economy: IntegratedStability [Simplex]
- Assumptions: named hypotheses: hs, hl0, hl1, h0, hx0

```lean
theorem integrated_converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {K0 : ℝ} (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) :
    Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) ∧ Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) ∧
      Tendsto (wp μ m φ A α s δ K0) atTop (𝓝 w) ∧ Tendsto (rp μ m φ A α s δ K0) atTop (𝓝 r) ∧
      Tendsto (γp μ m φ A α s δ K0) atTop (𝓝 γ) ∧
      ∀ i, Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i))
```

### 148. `formal/IntegratedStability.lean:505` — `lambda_one_vanishes`

- Verdict: concentration / vanishing share
- Economy: IntegratedStability [Simplex]
- Assumptions: named hypotheses: hx0, hlt, hx0h

```lean
theorem lambda_one_vanishes (γ' : ℕ → ℝ) (κ x0 : I → ℝ) (hγ : ∀ t, 0 ≤ γ' t)
    (hκ : ∀ i, 0 < κ i) (hx0 : Simplex x0) {h k : I} (hlt : κ k < κ h) (hx0h : 0 < x0 h) :
    Tendsto (fun t => sharePath γ' 1 κ x0 t k) atTop (𝓝 0)
```

### 149. `formal/IntergenerationalOwnershipReproduction.lean:528` — `concentration_dynamics`

- Verdict: concentration / vanishing share
- Economy: IntergenerationalOwnershipReproduction
- Assumptions: named hypotheses: hk

```lean
theorem concentration_dynamics {e : DynastyEconomy}
    (hk : 0 < e.heirCount) :
    (∀ W : ℝ, ∀ V : ℝ, W + V ≠ 0 →
      herfindahlTwo W V - 1 / 2
        = (W - V) ^ 2 / (2 * (W + V) ^ 2)) ∧
    (∀ W : ℝ, ∀ V : ℝ, 0 ≤ W → 0 ≤ V → 0 < W + V →
      1 / 2 ≤ herfindahlTwo W V ∧ herfindahlTwo W V ≤ 1) ∧
    (0 < persistence e → 0 < intercept e →
      ∀ W : ℝ, ∀ V : ℝ, 0 < W → 0 < V → W ≠ V →
      herfindahlTwo (nextWealth e W) (nextWealth e V)
        < herfindahlTwo W V)
```

### 150. `formal/IntergenerationalOwnershipReproduction.lean:714` — `ownership_share_reproduction`

- Verdict: long-run share (unsure)
- Economy: IntergenerationalOwnershipReproduction
- Assumptions: named hypotheses: hN

```lean
theorem ownership_share_reproduction {e : DynastyEconomy}
    (hN : e.householdCount ≠ 0) :
    shareNext e (1 / e.householdCount)
        = 1 / e.householdCount ∧
    (∀ x : ℝ, shareNext e x - 1 / e.householdCount
      = (1 - e.estateTax - e.entrantDilution)
        * (x - 1 / e.householdCount)) ∧
    (∀ {ι : Type*} [Fintype ι] (x : ι → ℝ),
      (∑ i, x i) = 1 →
      (Fintype.card ι : ℝ) = e.householdCount →
      (∑ i, shareNext e (x i)) = 1) ∧
    (∀ x₀ : ℝ, ∀ n : ℕ, sharePath e x₀ n
      = 1 / e.householdCount
        + (1 - e.estateTax - e.entrantDilution) ^ n
          * (x₀ - 1 / e.householdCount)) ∧
    (0 < e.estateTax + e.entrantDilution →
      e.estateTax + e.entrantDilution ≤ 1 →
      ∀ x₀ : ℝ, Tendsto (sharePath e x₀) atTop
        (𝓝 (1 / e.householdCount)))
```

### 151. `formal/InternationalTradeAndSpecialisation.lean:736` — `specialisation_concentration`

- Verdict: concentration / vanishing share
- Economy: InternationalTradeAndSpecialisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem specialisation_concentration (t : TradeSystem) :
    (0 < t.homeOutputX →
      (t.homeExportX / t.homeOutputX) * t.homeOutputX = t.homeExportX) ∧
    (0 < t.homeOutputX →
      homeConsumptionX t / t.homeOutputX +
          t.homeExportX / t.homeOutputX = 1) ∧
    (∀ domesticY : ℝ,
      domesticY + t.homeImportY - t.homeImportY = domesticY) ∧
    (0 + t.homeImportY - t.homeImportY = 0) ∧
    (∀ export₁ : ℝ, ∀ export₂ : ℝ, export₁ ≤ export₂ →
      0 < t.homeOutputX →
      export₁ / t.homeOutputX ≤ export₂ / t.homeOutputX) ∧
    (0 < t.homeImportY →
      t.homeImportY / (0 + t.homeImportY) = 1)
```

### 152. `formal/InvariantLaws.lean:65` — `share_law_converge_615`

- Verdict: share limit / convergence
- Economy: InvariantLaws [stationary]
- Assumptions: named hypotheses: hb, hx1, h

```lean
alias share_law_converge_615 := ShareLawConvergence.converge
/-- Stage 638: dependent ergodic returns, one type takes all without contributions. -/
alias ergodic_share_638 := ErgodicShares.share_one_ae

/-- Composition (fix-brief alias round, PARTIAL integration): `two_state_law`
composed with Stage 613's `stationary` (`share_law_613`), applied in the proof,
not merely cited. `share_law_unique_614`, `share_law_converge_615` and
`ergodic_share_638` remain aliases not used in proofs; uniqueness and rates of
convergence for general kernels remain OPEN here (existence is Stage 1110). -/
theorem two_state_share_composition {H A : Type*} [Fintype H] [Nonempty H]
    [MeasurableSpace A] (ν : MeasureTheory.Measure A)
    [MeasureTheory.IsProbabilityMeasure ν] {g e : A → H → ℝ} {G ε D : ℝ}
    (hb : StationaryShares.Bounds g e G ε D) [Nonempty A]
    (hΦ : Measurable (StationaryLaw.Φ g e)) {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) {p q : ℝ} (h : 0 < p + q) :
    ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀) =
      (ν.prod ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀))).map (StationaryLaw.Φ g e)) ∧
      Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)]
```

### 153. `formal/InvariantLaws.lean:67` — `ergodic_share_638`

- Verdict: ergodic / almost-sure share
- Economy: InvariantLaws [stationary]
- Assumptions: named hypotheses: hb, hx1, h

```lean
alias ergodic_share_638 := ErgodicShares.share_one_ae

/-- Composition (fix-brief alias round, PARTIAL integration): `two_state_law`
composed with Stage 613's `stationary` (`share_law_613`), applied in the proof,
not merely cited. `share_law_unique_614`, `share_law_converge_615` and
`ergodic_share_638` remain aliases not used in proofs; uniqueness and rates of
convergence for general kernels remain OPEN here (existence is Stage 1110). -/
theorem two_state_share_composition {H A : Type*} [Fintype H] [Nonempty H]
    [MeasurableSpace A] (ν : MeasureTheory.Measure A)
    [MeasureTheory.IsProbabilityMeasure ν] {g e : A → H → ℝ} {G ε D : ℝ}
    (hb : StationaryShares.Bounds g e G ε D) [Nonempty A]
    (hΦ : Measurable (StationaryLaw.Φ g e)) {x₀ : H → ℝ}
    (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1) {p q : ℝ} (h : 0 < p + q) :
    ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀) =
      (ν.prod ((MeasureTheory.Measure.infinitePi fun _ : ℕ => ν).map
        (StationaryShares.Zlim g e x₀))).map (StationaryLaw.Φ g e)) ∧
      Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)]
```

### 154. `formal/JointPrimitiveEconomy.lean:346` — `primitive_value_tendsto`

- Verdict: share limit / convergence
- Economy: OverlapPrimitive
- Assumptions: named hypotheses: h, hc, ha, hv, hcn, han

```lean
theorem primitive_value_tendsto (D : H → Data J S) (e : H → ℝ) (a0 : H → J → ℝ) (i : H)
    (v : ℕ → PrimitiveShock H J S) (h : ∀ n, Admissible D e a0 (v n))
    {cn : ℕ → ℝ} {an : ℕ → J → ℝ} {c : ℝ} {a : J → ℝ}
    (hc : 0 < c) (ha : ∀ j, 0 ≤ a j) (hv : Tendsto v atTop (𝓝 0))
    (hcn : Tendsto cn atTop (𝓝 c))
    (han : ∀ j, Tendsto (fun n => an n j) atTop (𝓝 (a j))) :
    Tendsto (fun n => OwnershipNormalized.value (changedData D e a0 (v n) (h n) i) (cn n) (an n))
      atTop (𝓝 (OwnershipNormalized.value (D i) c a))
```

### 155. `formal/KnifeEdgeEqualisation.lean:299` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: KnifeEdgeEqualisation
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_tendsto (hg : PairEdge g lam gmin gmax φ) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2))
```

### 156. `formal/KnifeEdgeEqualisation.lean:407` — `power_knife_share_tendsto`

- Verdict: share limit / convergence
- Economy: KnifeEdgeEqualisation
- Assumptions: named hypotheses: hb, hl0, hl1, hcond, hpos

```lean
theorem power_knife_share_tendsto {b r : ℝ} (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) = 1 + lam) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2))
```

### 157. `formal/KnifeEdgeEqualisation.lean:445` — `power_knife_share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: KnifeEdgeEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_knife_share_tendsto_witness :
    ∀ u : Fin 2 → ℝ, (∀ k, 0 < u k) →
      Tendsto (fun t => x ((gstep (fun k => ((1 : ℝ) * k) ^ (3 : ℝ)) (1 / 2))^[t] u) 0)
          atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun t => x ((gstep (fun k => ((1 : ℝ) * k) ^ (3 : ℝ)) (1 / 2))^[t] u) 1)
          atTop (𝓝 (1 / 2))
```

### 158. `formal/KnifeEdgeEqualisation.lean:459` — `power_knife_share_tendsto_hcond_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: KnifeEdgeEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_knife_share_tendsto_hcond_drop_NEGATIVE :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ¬ (4 : ℝ) * (1 - 1 / 2) = 1 + 1 / 2 ∧
      ¬ ∀ u : Fin 2 → ℝ, (∀ k, 0 < u k) →
        Tendsto (fun t => x ((gstep (fun k => ((1 : ℝ) * k) ^ (4 : ℝ)) (1 / 2))^[t] u) 0)
            atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun t => x ((gstep (fun k => ((1 : ℝ) * k) ^ (4 : ℝ)) (1 / 2))^[t] u) 1)
            atTop (𝓝 (1 / 2))
```

### 159. `formal/LabourShareTransition.lean:142` — `share_tendsto_zero`

- Verdict: share limit / convergence
- Economy: LabourShareTransition
- Assumptions: named hypotheses: h

```lean
theorem share_tendsto_zero {W0 K0 G : ℝ} (h : 0 < K0 + G) :
    Tendsto (fun a => labourShare W0 K0 G a) (𝓝 1) (𝓝 0)
```

### 160. `formal/LabourShareTransition.lean:202` — `headline_bridge`

- Verdict: secondary / bundle (unsure direct)
- Economy: LabourShareTransition
- Assumptions: named hypotheses: h

```lean
theorem headline_bridge :
    ∀ {H : Type*} [Fintype H] (wsh θ : H → ℝ) (R : ℝ) (h : H),
  Filter.Tendsto (fun lam => AutomationOwnership.income wsh θ R lam h) (nhds 0) (nhds (θ h * R))
```

### 161. `formal/LargeEconomy.lean:38` — `holder_share_limit`

- Verdict: share limit / convergence
- Economy: LargeEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem holder_share_limit (α : ℝ) :
    Tendsto (fun n : ℕ => α + (1 - α) / (n : ℝ)) atTop (𝓝 α)
```

### 162. `formal/LargeEconomy.lean:44` — `saver_share_limit`

- Verdict: share limit / convergence
- Economy: LargeEconomy
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem saver_share_limit (γ lam : ℝ) :
    Tendsto (fun n : ℕ => ((1 + lam * γ) + (1 - lam) * γ / (n : ℝ)) / (1 + γ)) atTop
      (𝓝 ((1 + lam * γ) / (1 + γ)))
```

### 163. `formal/LeviesAndInheritance.lean:459` — `levy_interior_limit`

- Verdict: share limit / convergence
- Economy: LeviesAndInheritance [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hwmin, hwmax, hwminpos, hx0

```lean
theorem levy_interior_limit {γi lam τ : ℝ} {w x0 : I → ℝ}
    {wmin wmax : ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin) (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, VotedOwnership.Simplex (levyPath γi lam w τ x0 t))
      ∧ (∀ t i, τ / (Fintype.card I : ℝ)
          ≤ levyPath γi lam w τ x0 (t + 1) i)
      ∧ (∃ xstar, VotedOwnership.Simplex xstar
          ∧ levySuccessor γi lam w τ xstar = xstar
          ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i)
      ∧ ((1 - τ) * (wmax / wmin
            + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) < 1
          → ∃! xstar, VotedOwnership.Simplex xstar
              ∧ levySuccessor γi lam w τ xstar = xstar
              ∧ Tendsto (levyPath γi lam w τ x0) atTop
                  (𝓝 xstar))
```

### 164. `formal/LeviesAndInheritance.lean:756` — `small_levy_concentration`

- Verdict: concentration / vanishing share
- Economy: LeviesAndInheritance [Simplex]
- Assumptions: named hypotheses: ha, hab, hB1, hB2, hx, hfix

```lean
theorem small_levy_concentration {a b B τ γi : ℝ}
    {x : Fin 2 → ℝ}
    (ha : 0 < a) (hab : a < b) (hB1 : 1 / 2 < B) (hB2 : B < 1)
    (hτ0 : 0 < τ) (hτle : τ ≤ (1 - B) * (b - a) / b)
    (hγi : 0 ≤ γi) (hx : VotedOwnership.Simplex x)
    (hfix : levySuccessor γi 1 ![a, b] τ x = x) :
    B ≤ x 1
      ∧ (∀ (w x0 : I → ℝ) (i : I), 0 ≤ γi
          → (∀ j, 0 < w j) → VotedOwnership.Simplex x0
          → 0 < x0 i → (∀ j, j ≠ i → w j < w i)
          → Tendsto (fun t => levyPath γi 1 w 0 x0 t i) atTop
              (𝓝 1))
```

### 165. `formal/LeviesAndInheritance.lean:1033` — `levy_interior_limit_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: LeviesAndInheritance [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem levy_interior_limit_witness :
    (∀ t, VotedOwnership.Simplex
      (levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) ![0, 1] t))
    ∧ (∀ t i, (9 / 10) / (Fintype.card (Fin 2) : ℝ)
        ≤ levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) ![0, 1]
          (t + 1) i)
    ∧ (∃ xstar, VotedOwnership.Simplex xstar
        ∧ levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) xstar
            = xstar
        ∧ ∀ i, (9 / 10) / (Fintype.card (Fin 2) : ℝ) ≤ xstar i)
    ∧ (1 - 9 / 10 : ℝ)
        * ((5 / 6) / (1 / 2)
          + (Fintype.card (Fin 2) : ℝ) * (5 / 6) ^ 2
            / (1 / 2) ^ 2) < 1
    ∧ (∃! xstar, VotedOwnership.Simplex xstar
        ∧ levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10) xstar
            = xstar
        ∧ Tendsto (levyPath (1 / 4) 1 ![1 / 2, 5 / 6] (9 / 10)
            ![0, 1]) atTop (𝓝 xstar))
```

### 166. `formal/LifecycleHouseholdEconomy.lean:548` — `ownership_accumulation`

- Verdict: long-run share (unsure)
- Economy: LifecycleHouseholdEconomy
- Assumptions: named hypotheses: hK

```lean
theorem ownership_accumulation {e : LifecycleHousehold}
    {c : ℕ → ℝ} (hK : 0 < e.capitalValue) :
    (∀ n : ℕ, sharePath e c n
      = e.ownershipShare
        + (∑ t ∈ Finset.range n, netSavingAt e c t)
          / e.capitalValue) ∧
    (∀ t : ℕ, sharePath e c t < sharePath e c (t + 1)
      ↔ 0 < netSavingAt e c t) ∧
    (∀ (n : ℕ) (target : ℝ), target ≤ sharePath e c n
      ↔ (target - e.ownershipShare) * e.capitalValue
        ≤ ∑ t ∈ Finset.range n, netSavingAt e c t)
```

### 167. `formal/LongRunComputeIndustryEquilibrium.lean:400` — `binding_shared_input_no_long_run_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: LongRunComputeIndustryEquilibrium
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem binding_shared_input_no_long_run_NEGATIVE :
    (∑ j : Fin 1, (fun _ => (4 : ℝ)) j = 12 / (2 + 1)) ∧
    (¬ ∀ k : Fin 1,
      ∑ j : Fin 1, (fun _ _ => (1 : ℝ)) j k * (fun _ => (4 : ℝ)) j
        ≤ (fun _ => (1 : ℝ)) k) ∧
    ¬ Nonempty (LongRunEq (J := Fin 1) (ι := Fin 1)
      (fun _ => 2) (fun _ => 1) (fun _ _ => 1) (fun _ => 1)
      12 (1 / 4))
```

### 168. `formal/LossIncidenceRegimes.lean:224` — `concentration_first_loss`

- Verdict: concentration / vanishing share
- Economy: LossIncidenceRegimes
- Assumptions: named hypotheses: hE, hF, hL, hLV

```lean
theorem concentration_first_loss (E F L : ℝ) (hE : 0 < E)
    (hF : 0 < F) (hL : 0 ≤ L) (hLV : L ≤ E + F) :
    ShockSharing.eqEntrepreneur E F L
        ≤ ShockSharing.debtEntrepreneur E L ∧
    ShockSharing.debtCreditor E L
        ≤ ShockSharing.eqOutsider E F L ∧
    (0 < L → L < E + F →
      ShockSharing.eqEntrepreneur E F L
        < ShockSharing.debtEntrepreneur E L) ∧
    (L ≤ E → ShockSharing.debtCreditor E L = 0 ∧
      ShockSharing.debtEntrepreneur E L = L) ∧
    (E ≤ L → E - ShockSharing.debtEntrepreneur E L = 0)
```

### 169. `formal/ManyEqualisation.lean:297` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: ManyEqualisation
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_tendsto [Nonempty H] (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (pw b r) lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 170. `formal/ManyEqualisation.lean:340` — `power_share_tendsto`

- Verdict: share limit / convergence
- Economy: ManyEqualisation
- Assumptions: named hypotheses: hb, hr, hl0, hl1, hcond, hpos

```lean
theorem power_share_tendsto [Nonempty H] (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hcond : r * (1 - lam) ≤ 1 + lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 171. `formal/ManyEqualisation.lean:359` — `power_share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ManyEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_share_tendsto_witness :
    Tendsto (fun t => x ((gstep (fun k => ((1 : ℝ) * k) ^ (3 : ℝ)) (1 / 2))^[t]
        ![1, 2, 3]) 0) atTop (𝓝 (1 / Fintype.card (Fin 3)))
```

### 172. `formal/ManyEqualisation.lean:370` — `power_share_tendsto_hb_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: ManyEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_share_tendsto_hb_drop_NEGATIVE :
    (0 : ℝ) ≤ 3 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (3 : ℝ) * (1 - 1 / 2) ≤ 1 + 1 / 2 ∧
      (∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k) ∧ ¬ (0 : ℝ) < 0 ∧
      ¬ Tendsto (fun t => x ((gstep (fun k => ((0 : ℝ) * k) ^ (3 : ℝ)) (1 / 2))^[t]
          ![1, 2, 3]) 0) atTop (𝓝 (1 / Fintype.card (Fin 3)))
```

### 173. `formal/ManySaverConverge.lean:79` — `converges`

- Verdict: share limit / convergence
- Economy: ManySaverConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hss, hf, hs0

```lean
theorem converges (γ lam : ℝ) (κ ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i))
```

### 174. `formal/ManySaverConverge.lean:97` — `converges_unique`

- Verdict: share limit / convergence
- Economy: ManySaverConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem converges_unique (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i, Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i))
```

### 175. `formal/ManySaverConverge.lean:105` — `three_converges`

- Verdict: share limit / convergence
- Economy: ManySaverConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem three_converges (γ lam : ℝ) (κ : Fin 3 → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : Fin 3 → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : Fin 3 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i))
```

### 176. `formal/ManySaverForget.lean:252` — `forget`

- Verdict: long-run share (unsure)
- Economy: ManySaverForget [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hk0, hklo, hkhi, hx0, hy0

```lean
theorem forget (γ lam : ℝ) (κ : ℕ → I → ℝ) (x0 y0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (kmin kmax : ℝ) (hk0 : 0 < kmin) (hklo : ∀ t i, kmin ≤ κ t i)
    (hkhi : ∀ t i, κ t i ≤ kmax) (hx0 : Simplex x0) (hy0 : Simplex y0) (i : I) :
    Tendsto (fun t => pathK γ lam κ x0 t i - pathK γ lam κ y0 t i) atTop (𝓝 0)
```

### 177. `formal/MaximumTheorem.lean:218` — `budget_lhc`

- Verdict: long-run share (unsure)
- Economy: MaximumTheorem
- Assumptions: named hypotheses: hy, hq

```lean
theorem budget_lhc (M : ℝ) (ω : S → ℝ) (hω : ∀ s, 0 < ω s) (p : ↥(simplex S))
    (y : S → ℝ) (hy : y ∈ budget M ω p.1) (q : ℕ → ↥(simplex S))
    (hq : Tendsto q atTop (𝓝 p)) :
    ∃ w : ℕ → (S → ℝ), (∀ n, w n ∈ budget M ω (q n).1) ∧ Tendsto w atTop (𝓝 y)
```

### 178. `formal/MixedGeneralLimit.lean:227` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: MixedGeneralLimit
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_tendsto (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 179. `formal/MixedGeneralLimit.lean:276` — `power_share_tendsto`

- Verdict: share limit / convergence
- Economy: MixedGeneralLimit
- Assumptions: named hypotheses: hb, hr0, hr1, hl0, hl1, hpos

```lean
theorem power_share_tendsto {b r : ℝ} (hb : 0 < b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 180. `formal/MixedGeneralLimit.lean:282` — `risk_share_tendsto`

- Verdict: share limit / convergence
- Economy: MixedGeneralLimit
- Assumptions: named hypotheses: hv, hvk, hl0, hl1, hpos

```lean
theorem risk_share_tendsto {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hvk : v ≤ κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => θ * k / (κ + v * k ^ 2)) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H))
```

### 181. `formal/MixedGeneralLimit.lean:292` — `share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: MixedGeneralLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_witness :
    Admissible (fun k => (1 * k) ^ ((1 / 2 : ℝ))) (1 / 2) ∧
      (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧
      Tendsto (fun t => x ((gstep (fun k => (1 * k) ^ ((1 / 2 : ℝ))) (1 / 2))^[t]
          (![1, 3] : Fin 2 → ℝ)) 0) atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 182. `formal/MixedGeneralLimit.lean:308` — `share_tendsto_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: MixedGeneralLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_NEGATIVE :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 →
        (fun _ : ℝ => (0 : ℝ)) a ≤ (fun _ : ℝ => (0 : ℝ)) b) ∧
      (∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 →
        (fun _ : ℝ => (0 : ℝ)) b * a ≤ (fun _ : ℝ => (0 : ℝ)) a * b) ∧
      ¬ (∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → 0 < (fun _ : ℝ => (0 : ℝ)) a) ∧
      (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun _ : ℝ => (0 : ℝ)) (1 / 2))^[t]
          (![1, 3] : Fin 2 → ℝ)) 0) atTop (𝓝 (1 / Fintype.card (Fin 2)))
```

### 183. `formal/MixedPayoutFeedback.lean:137` — `shares_converge`

- Verdict: share limit / convergence
- Economy: MixedPayoutFeedback
- Assumptions: named hypotheses: hN, hl0, hl1

```lean
theorem shares_converge {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (i : H) :
    Tendsto (fun t => x ((step θ κ lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 184. `formal/MixedPayoutFeedback.lean:155` — `shares_converge_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: MixedPayoutFeedback
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_converge_witness :
    Filter.Tendsto (fun t => x ((step 1 1 (1 / 2))^[t] ![3, 1]) 0)
        Filter.atTop (nhds (1 / 2)) ∧ A 1 1 (1 / 2) < D (Fin 2) 1 1 (1 / 2)
```

### 185. `formal/MixedPayoutFeedback.lean:168` — `shares_converge_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: MixedPayoutFeedback
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem shares_converge_NEGATIVE :
    ¬ (0 : ℝ) < 0 ∧
    ¬ Filter.Tendsto (fun t => x ((step 0 1 (1 / 2))^[t] ![3, 1]) 0)
        Filter.atTop (nhds (1 / 2))
```

### 186. `formal/MultiSectorPostWageStability.lean:173` — `joint_convergence_conditional`

- Verdict: share limit / convergence
- Economy: MultiSectorPostWageStability
- Assumptions: named hypotheses: h0, hratio, hg0, hl0, hl1, hn; hypothesis bundles: LabourCorners.Hyp

```lean
theorem joint_convergence_conditional {I : Type*} [Fintype I]
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (H : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 < K0)
    (hratio : Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ)))
    (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hn : n ≠ 0) :
    Tendsto (fun t => (datedShare μ m φ A α β δ K0 t,
        ShareConvergence.path γ lam n x0 t,
        OwnerSavingPath.rk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ, 1 / n,
        α / (LabourConverge.sstar α β δ / δ)))
```

### 187. `formal/MultiSectorPostWageStability.lean:237` — `multi_sector_post_wage_stability_PARTIAL`

- Verdict: long-run share (unsure)
- Economy: MultiSectorPostWageStability
- Assumptions: named hypotheses: hN, hw, h0, hratio, hg0, hl0, hl1, hn; hypothesis bundles: LabourCorners.Hyp

```lean
theorem multi_sector_post_wage_stability_PARTIAL
    {ι κ H I : Type*} [Fintype ι] [Fintype κ] [Fintype H]
    [Fintype I]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N)
    (wsh θ : H → ℝ) (R : ℝ)
    (hw : ∑ h, wsh h = 1) (hθ : ∑ h, θ h = 1)
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (Hyp : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 < K0)
    (hratio : Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ)))
    (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hn : n ≠ 0) :
    ((∀ j, 0 ≤ sectorAllocation N hN j) ∧
      MultiSectorProductionNetwork.Serves N (sectorAllocation N hN) ∧
      (∀ j, N.finalDemand j ≤ sectorAllocation N hN j) ∧
      (∀ y : ι → ℝ, (∀ j, 0 ≤ y j) →
        MultiSectorProductionNetwork.Serves N y →
        y = sectorAllocation N hN)) ∧
    ((∀ h, postWageIncome wsh θ R h = θ h * R) ∧
      (∑ h, postWageIncome wsh θ R h = R)) ∧
    Tendsto (fun t => (datedShare μ m φ A α β δ K0 t,
        ShareConvergence.path γ lam n x0 t,
        OwnerSavingPath.rk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ, 1 / n,
        α / (LabourConverge.sstar α β δ / δ)))
```

### 188. `formal/MultiSectorPostWageStability.lean:276` — `pro_rata_no_convergence_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: MultiSectorPostWageStability
- Assumptions: named hypotheses: hx

```lean
theorem pro_rata_no_convergence_NEGATIVE (γ : ℕ → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) {n x0 : ℝ} (hx : x0 ≠ 1 / n) :
    ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))
```

### 189. `formal/NavPricedIssuance.lean:155` — `nav_wash_out`

- Verdict: long-run share (unsure)
- Economy: NavPricedIssuance
- Assumptions: named hypotheses: hN, hC, hV0

```lean
theorem nav_wash_out {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (hV0 : 0 < V0)
    (i : H) :
    Tendsto (fun t => share u0 c (S (p 1 (∑ j, c j) V0 (∑ j, u0 j)) t) i) atTop
      (𝓝 (c i / ∑ k, c k))
```

### 190. `formal/NavPricedIssuance.lean:170` — `nav_persist`

- Verdict: shares frozen / persist
- Economy: NavPricedIssuance
- Assumptions: named hypotheses: hN, hC, hV0, hq

```lean
theorem nav_persist {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (hV0 : 0 < V0)
    (hq : 1 < q) :
    ∃ L, 0 ≤ L ∧ ∀ i, Tendsto (fun t => share u0 c (S (p q (∑ j, c j) V0 (∑ j, u0 j)) t) i)
      atTop (𝓝 ((u0 i + L * c i) / (∑ j, u0 j + L * ∑ j, c j)))
```

### 191. `formal/NavPricedIssuance.lean:181` — `nav_persist_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: NavPricedIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem nav_persist_witness :
    (∃ L, 0 ≤ L ∧ ∀ i, Filter.Tendsto
        (fun t => share ![3, 1] ![1, 1] (S (p 2 (∑ j, (![1, 1] : Fin 2 → ℝ) j) 4
          (∑ j, (![3, 1] : Fin 2 → ℝ) j)) t) i)
        Filter.atTop (nhds (((![3, 1] : Fin 2 → ℝ) i + L * (![1, 1] : Fin 2 → ℝ) i) /
          (∑ j, (![3, 1] : Fin 2 → ℝ) j + L * ∑ j, (![1, 1] : Fin 2 → ℝ) j)))) ∧
      Filter.Tendsto (fun t => share ![3, 1] ![1, 1]
          (S (p 1 (∑ j, (![1, 1] : Fin 2 → ℝ) j) 4 (∑ j, (![3, 1] : Fin 2 → ℝ) j)) t) 0)
        Filter.atTop (nhds (1 / 2))
```

### 192. `formal/NavPricedIssuance.lean:204` — `nav_persist_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: NavPricedIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem nav_persist_NEGATIVE :
    ¬ (1 : ℝ) < 1 ∧
    ¬ ∃ L, 0 ≤ L ∧ ∀ i, Filter.Tendsto
        (fun t => share ![3, 1] ![1, 1] (S (p 1 (∑ j, (![1, 1] : Fin 2 → ℝ) j) 4
          (∑ j, (![3, 1] : Fin 2 → ℝ) j)) t) i)
        Filter.atTop (nhds (((![3, 1] : Fin 2 → ℝ) i + L * (![1, 1] : Fin 2 → ℝ) i) /
          (∑ j, (![3, 1] : Fin 2 → ℝ) j + L * ∑ j, (![1, 1] : Fin 2 → ℝ) j)))
```

### 193. `formal/NoGrantConcentration.lean:67` — `less_patient_vanishes`

- Verdict: concentration / vanishing share
- Economy: NoGrantConcentration [Simplex]
- Assumptions: named hypotheses: hs0, hj, hb

```lean
theorem less_patient_vanishes [Nonempty I] (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ)
    (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j) (hb : β i < β j) :
    Tendsto (fun t => jointPath γ 1 β s0 t i) atTop (𝓝 0)
```

### 194. `formal/ObservableImplicationsOfOwnershipEconomies.lean:688` — `breadth_concentration_implication`

- Verdict: concentration / vanishing share
- Economy: ObservableImplicationsOfOwnershipEconomies
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem breadth_concentration_implication (s : ObservableSystem) :
    (s.broadShare + s.topShare = 1 → 0 < s.profit →
      (1 / 2 < s.broadShare ↔ topIncome s < broadIncome s)) ∧
    (s.broadShare + s.topShare = 1 →
      topIncome s - broadIncome s = (2 * s.topShare - 1) * s.profit) ∧
    (s.broadShare = 0 → broadIncome s = 0) ∧
    (s.topShare = 0 → topIncome s = 0) ∧
    (s.broadShare = 1 → broadIncome s = s.profit) ∧
    (∀ (share : ℝ), shareOf share 0 = 0)
```

### 195. `formal/ObservableMap.lean:245` — `concentration_observable_bounds`

- Verdict: concentration / vanishing share
- Economy: ObservableMap
- Assumptions: named hypotheses: hq0, hq1, hf

```lean
theorem concentration_observable_bounds [Nonempty I] [DecidableEq I]
    {q : ModelQuantities I} {f : ℝ}
    (hq0 : ∀ i, 0 ≤ q.shares i) (hq1 : ∑ i, q.shares i = 1)
    (hf : ∀ i, f ≤ q.shares i) :
    (observableMap q).topShare ≤
        1 - ((Fintype.card I : ℝ) - 1) * f ∧
    (observableMap q).herf ≤
        1 - ((Fintype.card I : ℝ) - 1) * f ∧
    1 / (Fintype.card I : ℝ) ≤ (observableMap q).herf
```

### 196. `formal/OptimalComputeRetentionPayout.lean:405` — `median_vs_optimal`

- Verdict: long-run share (unsure)
- Economy: OptimalComputeRetentionPayout [Simplex]
- Assumptions: named hypotheses: hw, ht, hsp, h

```lean
theorem median_vs_optimal {ι : Type*} [Fintype ι] {w t : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1)
    {U : ι → ℝ → ℝ}
    (hsp : ∀ k a b, (t k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t k) →
      U k b ≤ U k a) :
    RetentionVote.rmed w t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ x : ℝ, ∑ k, w k
      ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => U k x ≤ U k (RetentionVote.rmed w t)), w k) ∧
    (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → (∀ k, t k ≤ a) →
      RetentionVote.rmed w t ≤ a) ∧
    (∀ a : ℝ, 0 < ∑ k, w k → (∀ k, a ≤ t k) →
      a ≤ RetentionVote.rmed w t) ∧
    (∀ {Hh : Type*} (ω : Hh → ℝ) {κ I T : ℝ}, 0 < κ → κ < 1 → 0 < I →
      0 < T → T * κ ≤ I → ∀ (h : Hh), 0 < ω h → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      T ≤ SustainablePayout.fund κ I ρ →
      ρ ≠ SustainablePayout.best κ I T →
      ω h * SustainablePayout.pay κ I ρ
        < ω h * SustainablePayout.pay κ I
            (SustainablePayout.best κ I T)) ∧
    ((∀ σ ∈ Set.Icc (0 : ℝ) 1,
        PayoutVote.φ σ ≤ PayoutVote.φ (1 / 2)) ∧
      2 * (1 - 1 / 2) + PayoutVote.φ (1 / 2)
        < 2 * (1 - 0) + PayoutVote.φ 0) ∧
    (∀ {γ : ℝ} {β x0 : ι → ℝ} {i : ι}, 0 ≤ γ → (∀ j, 0 < β j) →
      VotedOwnership.Simplex x0 → 0 < x0 i →
      (∀ j, j ≠ i → β j < β i) →
      Monotone (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s i) ∧
      Filter.Tendsto
        (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s i)
        Filter.atTop (nhds 1) ∧
      ∀ j, j ≠ i → Filter.Tendsto
        (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s j)
        Filter.atTop (nhds 0))
```

### 197. `formal/OverlapLocalWeightFamily.lean:246` — `interior_actual_trading_family`

- Verdict: long-run share (unsure)
- Economy: OverlapLocal [IsEq, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem interior_actual_trading_family :
    ∃ psi : ℝ → MarketState (Fin 2) (Fin 2),
      psi 0=(OwnershipSupported.CornerControl.qstar,OwnershipSupported.InteriorControl.initial) ∧
      ContDiffAt ℝ 1 psi 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ hw : ∀ i s,
        0 < (OwnershipSupported.InteriorControl.D i).weight s+t*interiorShock i s,
        IsEquilibrium (affineData OwnershipSupported.InteriorControl.D interiorShock t hw)
          OwnershipSupported.InteriorControl.endowment OwnershipSupported.InteriorControl.initial
          OwnershipSupported.CornerControl.supply (psi t).1
          (budgetValue OwnershipSupported.InteriorControl.endowment
            OwnershipSupported.InteriorControl.initial (psi t)) (psi t).2 ∧
        (t ≠ 0 → (psi t).2 ≠ OwnershipSupported.InteriorControl.initial))
```

### 198. `formal/OwnershipCapstone.lean:152` — `ownership_capstone`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipCapstone [Simplex]
- Assumptions: hypothesis bundles: OwnershipAssumptions

```lean
theorem ownership_capstone (A : OwnershipAssumptions (I := I)
    (κ := κ) (J := J)) :
    (∀ γi : ℝ, 0 ≤ γi →
      VotedOwnership.Simplex
          (OwnershipShareMap.shareSuccessor A.par A.con γi A.x0)
        ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
              A.con A.x0) * γi / (Fintype.card I : ℝ) / (1 + γi)
            ≤ OwnershipShareMap.shareSuccessor A.par A.con γi
              A.x0 i)
    ∧ (∀ (c : ℝ), 0 < c → (∀ i, A.par.βi i = c) →
        ∀ γi lam : ℝ, 0 ≤ γi →
          ((∀ x : I → ℝ, VotedOwnership.Simplex x →
            ConstrainedShares.stepK γi lam
              (OwnershipShareMap.weightsOf A.par) x = x)
            ↔ lam = 1 ∨ γi = 0))
    ∧ (∀ (c : ℝ), 0 < c → (∀ i, A.par.βi i = c) →
        ∀ γi lam : ℝ, 0 < γi → 0 ≤ lam → lam < 1 →
          (∀ t, GovernanceFeedbackAndAmendment.lamUsed A.con
            (EqualPatienceFrozen.sharePathOf A.par A.con γi
              A.x0 t) = lam) →
          (∃ i, A.x0 i ≠ 1 / (Fintype.card I : ℝ)) →
          ∀ i, Tendsto
            (fun t => EqualPatienceFrozen.sharePathOf A.par
              A.con γi A.x0 t i)
            atTop (𝓝 (1 / (Fintype.card I : ℝ))))
    ∧ (∀ γ : ℝ, 0 ≤ γ → ∀ i : I, 0 < A.x0 i →
        (∀ j, j ≠ i → A.par.βi j < A.par.βi i) →
        Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf A.par) A.x0 t i)
            atTop (𝓝 1)
          ∧ ∀ j, j ≠ i → Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1
                (OwnershipShareMap.weightsOf A.par) A.x0 t j)
              atTop (𝓝 0))
    ∧ (∀ γ lam : ℝ, 0 < γ → 0 ≤ lam → lam < 1 →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss
          ∧ ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf A.par) ss = ss
          ∧ ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ)
                / (1 + γ) ≤ ss i ∧ 0 < ss i)
    ∧ (∀ γ : ℝ, 0 ≤ γ → (∃ i j, A.par.βi i ≠ A.par.βi j) →
        ¬ ∃ x : I → ℝ, VotedOwnership.Simplex x
          ∧ (∀ i, 0 < x i)
          ∧ ConstrainedShares.stepK γ 1
              (OwnershipShareMap.weightsOf A.par) x = x)
    ∧ (∀ γi : ℝ, 0 ≤ γi → ∀ (w : I → ℝ) (i : I), A.x0 i = 0 →
        ∀ t, ConstrainedShares.pathK γi 1 (fun _ => w) A.x0 t i
          = 0)
    ∧ (∀ γi lam : ℝ, 0 < γi → 0 ≤ lam → lam < 1 → ∀ i : I,
        (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
          ≤ ConstrainedShares.stepK γi lam
            (OwnershipShareMap.weightsOf A.par) A.x0 i
        ∧ 0 < ConstrainedShares.stepK γi lam
            (OwnershipShareMap.weightsOf A.par) A.x0 i)
    ∧ (∀ (γi lam τ wmin wmax : ℝ), 0 ≤ γi → 0 ≤ lam → lam ≤ 1 →
        0 < τ → τ ≤ 1 →
        (∀ i, wmin ≤ OwnershipShareMap.weightsOf A.par i) →
        (∀ i, OwnershipShareMap.weightsOf A.par i ≤ wmax) →
        0 < wmin →
        ∃ xstar : I → ℝ, VotedOwnership.Simplex xstar
          ∧ LeviesAndInheritance.levySuccessor γi lam
              (OwnershipShareMap.weightsOf A.par) τ xstar = xstar
          ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i)
    ∧ (∀ (τ V γi lam : ℝ) (j : I), 0 ≤ τ → τ ≤ 1 → 0 < V →
        0 < γi → lam < 1 →
        (∑ _i : I, LeviesAndInheritance.grantPerCapita (I := I) τ V)
            = LeviesAndInheritance.levyRevenue τ V
          ∧ (A.x0 j = 0 →
              LeviesAndInheritance.levyStep τ A.x0 j * V
                = LeviesAndInheritance.grantPerCapita (I := I)
                  τ V))
    ∧ (∀ f : ℝ, (∀ i, f ≤ A.x0 i) →
        (∀ i, A.x0 i
            ≤ 1 - ((Fintype.card I : ℝ) - 1) * f)
          ∧ CaptureConcentration.herf A.x0
            ≤ 1 - ((Fintype.card I : ℝ) - 1) * f
          ∧ 1 / (Fintype.card I : ℝ)
            ≤ CaptureConcentration.herf A.x0)
    ∧ (∀ γ : ℝ, 0 ≤ γ → ∀ i : I, 0 < A.x0 i →
        (∀ j, j ≠ i → A.par.βi j < A.par.βi i) →
        Tendsto (fun t => CaptureConcentration.herf
          (UnequalPatienceComputeGE.sharePath γ 1
            (OwnershipShareMap.weightsOf A.par) A.x0 t))
          atTop (𝓝 1))
    ∧ (∀ (x : ℕ → I → ℝ) (f κcap q : ℝ),
        (∀ t i, 0 ≤ x t i) → (∀ t, ∑ i, x t i = 1) →
        (∀ t i, f ≤ x t i) → 0 < f → f ≤ κcap →
        0 ≤ q → q ≤ 1 →
        κcap ≤ q * ((Fintype.card I : ℝ) * min f κcap) →
        (∀ t i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights κcap (x t))
            q {i})
          ∧ ∀ t, (∀ i, ¬ VotingPower.Decisive (x t) q {i}) →
              CaptureConcentration.herf (x t) ≤ q)
```

### 199. `formal/OwnershipCapstone.lean:310` — `acceptance_tests_m2`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipCapstone
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem acceptance_tests_m2 :
    (OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8])
    ∧ (∀ t, EqualPatienceFrozen.sharePathOf
        EqualPatienceFrozen.witnessParams
        EqualPatienceFrozen.witnessConstitution (1 / 4)
        ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4])
    ∧ Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1)
    ∧ (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
        ![0, 1] 0 = 1 / 10)
    ∧ (LeviesAndInheritance.levySuccessor (1 / 4) 1
        ![1 / 2, 5 / 6] (1 / 4) ![1 / 4, 3 / 4]
        = ![1 / 4, 3 / 4])
    ∧ (CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25)
```

### 200. `formal/OwnershipCapstone.lean:354` — `boundaries_m2`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipCapstone [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem boundaries_m2 :
    (∀ (par : ComputeEquilibriumParams I κ J) (c : ℝ), 0 < c →
      (∀ i, par.βi i = c) →
      ∀ (con : ComputeConstitutionalAmendments.Constitution),
        con.lo = 1 → ∀ γi lam : ℝ, 0 < γi → lam < 1 →
        {x : I → ℝ | VotedOwnership.Simplex x
            ∧ OwnershipShareMap.shareSuccessor par con γi x = x}
          = {x : I → ℝ | VotedOwnership.Simplex x})
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ : ℝ),
        0 ≤ γ → (∀ j, 0 < par.βi j) → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 → ∀ i : I, 0 < x0 i →
            (∀ j, j ≠ i → par.βi j < par.βi i) →
            ∀ q : ℝ, q < 1 → ∀ᶠ t in atTop,
              VotingPower.Decisive
                (UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t) q {i}
              ∧ q < CaptureConcentration.herf
                  (UnequalPatienceComputeGE.sharePath γ 1
                    (OwnershipShareMap.weightsOf par) x0 t))
    ∧ (∀ γi : ℝ, 0 ≤ γi → ∀ (w x0 : I → ℝ) (i : I),
        x0 i = 0 → ∀ t,
          ConstrainedShares.pathK γi 1 (fun _ => w) x0 t i = 0)
    ∧ ((1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0
        ∧ CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
          = 11 / 25
        ∧ ∀ i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i})
    ∧ (∀ γi lam : ℝ, 0 ≤ γi → 0 ≤ lam → lam ≤ 1 →
        ∀ (w x : I → ℝ), (∀ i, 0 < w i) →
          VotedOwnership.Simplex x →
          ∃ τ1 τ2 : ℝ, τ1 ≠ τ2 ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ 0 < τ2
            ∧ τ2 ≤ 1
            ∧ VotedOwnership.Simplex
                (LeviesAndInheritance.levySuccessor γi lam w τ1 x)
            ∧ VotedOwnership.Simplex
                (LeviesAndInheritance.levySuccessor γi lam w τ2 x))
    ∧ (∀ (a b B τ γi : ℝ) (x : Fin 2 → ℝ), 0 < a → a < b →
        1 / 2 < B → B < 1 → 0 < τ →
        τ ≤ (1 - B) * (b - a) / b → 0 ≤ γi →
        VotedOwnership.Simplex x →
        LeviesAndInheritance.levySuccessor γi 1 ![a, b] τ x = x →
        B ≤ x 1)
    ∧ (¬ ∃ G : ℝ → ℝ, ∀ sv x : Fin 2 → ℝ,
        CaptureConcentration.herf
            (ReciprocalOwnership.saveStep 1 sv x)
          = G (CaptureConcentration.herf x))
    ∧ ((2 / 3 : ℝ) ≠ 1 / 3
        ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
              (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 0)
            atTop (𝓝 (2 / 3))
        ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
              (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) t 0)
            atTop (𝓝 (1 / 3)))
```

### 201. `formal/OwnershipCapstone.lean:477` — `worked_example_ownership`

- Verdict: long-run share (unsure)
- Economy: OwnershipCapstone [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem worked_example_ownership :
    witnessAssumptions.par
        = OwnershipShareMap.witnessParamsOf 1
    ∧ witnessAssumptions.x0 = ![1 / 2, 1 / 2]
    ∧ VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor witnessAssumptions.par
          witnessAssumptions.con (1 / 4) witnessAssumptions.x0)
    ∧ OwnershipShareMap.shareSuccessor witnessAssumptions.par
          witnessAssumptions.con (1 / 4) witnessAssumptions.x0
        = ![3 / 8, 5 / 8]
    ∧ Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            (OwnershipShareMap.weightsOf witnessAssumptions.par)
            witnessAssumptions.x0 t 1) atTop (𝓝 1)
    ∧ (∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss
        ∧ ConstrainedShares.stepK (1 / 4) (1 / 2)
            (OwnershipShareMap.weightsOf witnessAssumptions.par)
            ss = ss
        ∧ ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i)
    ∧ (1 / 10 : ℝ) ≤ ConstrainedShares.stepK (1 / 4) 0
          (OwnershipShareMap.weightsOf witnessAssumptions.par)
          witnessAssumptions.x0 0
    ∧ (∀ t, EqualPatienceFrozen.sharePathOf
          EqualPatienceFrozen.witnessParams
          EqualPatienceFrozen.witnessConstitution (1 / 4)
          ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4])
```

### 202. `formal/OwnershipCapstone.lean:538` — `capstone_regressions`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipCapstone [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem capstone_regressions :
    (∀ (par : ComputeEquilibriumParams I κ J) (c : ℝ), 0 < c →
      (∀ i, par.βi i = c) →
      ∀ (con : ComputeConstitutionalAmendments.Constitution),
        con.lo = 1 → ∀ γi : ℝ, 0 ≤ γi → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 →
          ∀ t, EqualPatienceFrozen.sharePathOf par con γi x0 t
            = x0)
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ : ℝ),
        0 ≤ γ → (∀ j, 0 < par.βi j) → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 → ∀ i : I, 0 < x0 i →
            (∀ j, j ≠ i → par.βi j < par.βi i) →
            Tendsto (fun t =>
                UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t i)
                atTop (𝓝 1))
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ),
        0 < γ → 0 ≤ lam → lam < 1 → (∀ j, 0 < par.βi j) →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss
          ∧ ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf par) ss = ss
          ∧ ∀ i, 0 < ss i)
    ∧ (DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
          ![3 / 5, 1 / 5, 1 / 5]
        ∧ ∀ i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i})
    ∧ (∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        1 / (Fintype.card I : ℝ)
          ≤ CaptureConcentration.herf x)
```

### 203. `formal/OwnershipComposition.lean:35` — `formation_ownership_dynamics`

- Verdict: long-run share (unsure)
- Economy: OwnershipComposition [Equilibrium]
- Assumptions: named hypotheses: he, hB0, hR0

```lean
theorem formation_ownership_dynamics {H S S1 A Sh : Type*} [Fintype H] [Fintype S]
    [Nonempty H] [Fintype S1] (P : VoluntaryPrimaryMarket.Plan)
    (E : PrimaryCRRAFormation.Economy H S1) (q : ℝ) (a : H → ℝ)
    (he : PrimaryCRRAFormation.Equilibrium P E q a) (s : S1) (L : ℝ)
    (B0 : Unit → ℝ) (hB0 : ∀ j, 0 ≤ B0 j) (R0 : ℝ) (hR0 : 0 ≤ R0) (G : Gate A Unit)
    (rule : State H Unit (fun _ => VoluntaryPrimaryMarket.supply P) → Sh → Inputs H Unit S)
    (ω : ℕ → Sh) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) :
    let hN : ∀ j : Unit, 0 < (fun _ => VoluntaryPrimaryMarket.supply P) j
```

### 204. `formal/OwnershipComposition.lean:70` — `stage437_witness_formation_dynamics`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipComposition
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stage437_witness_formation_dynamics :
    let x0 : Fin 2 → ℝ := fun i : Fin 2 =>
      CycleGovernance.share (VoluntaryPrimaryMarket.supply IntegratedExample.plan)
        (fun i : Fin 2 =>
          (e2eRun (fun _j : Unit =>
              VoluntaryPrimaryMarket.supply_pos IntegratedExample.plan)
            EvidenceGate.stage428Gate
            (fun (_ : State (Fin 2) Unit
                (fun _ : Unit =>
                  VoluntaryPrimaryMarket.supply IntegratedExample.plan))
                (_ : Fin 2) => UncertainRun.stage427Inputs)
            (fun _ : ℕ => 0)
            (ofFormation IntegratedExample.plan IntegratedExample.economy (2 : ℝ)
              (fun _ : Fin 2 => (3 : ℝ)) IntegratedExample.formation 0 (8 : ℝ)
              (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => by norm_num) (0 : ℝ)
              (by norm_num)) 0).ownership i ()) i
    (∀ t : ℕ, ∑ i : Fin 2,
        path (fun _ : ℕ => (1 : ℝ)) ((1 : ℝ) / 2) (2 : ℝ) (x0 i) t = 1) ∧
      ∀ i : Fin 2,
        Tendsto (path (fun _ : ℕ => (1 : ℝ)) ((1 : ℝ) / 2) (2 : ℝ) (x0 i))
          atTop (𝓝 ((1 : ℝ) / 2))
```

### 205. `formal/OwnershipDynamicsRegimes.lean:608` — `r0_concentration_unequal_patience`

- Verdict: concentration / vanishing share
- Economy: OwnershipDynamicsRegimes [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax, hlam

```lean
theorem r0_concentration_unequal_patience
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) (hi0 : 0 < x0 lender)
    (hmax : ∀ j, j ≠ lender → par.βi j < par.βi lender)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi 0 lender x0 t) = 1) :
    Monotone (fun t =>
      regimePath par c γi 0 lender x0 t lender) ∧
    (∀ j, j ≠ lender → Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t j) atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t lender)
      atTop (𝓝 1)
```

### 206. `formal/OwnershipDynamicsRegimes.lean:650` — `debt_not_necessary_for_concentration`

- Verdict: concentration / vanishing share
- Economy: OwnershipDynamicsRegimes [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax, hlam

```lean
theorem debt_not_necessary_for_concentration
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) (hi0 : 0 < x0 lender)
    (hmax : ∀ j, j ≠ lender → par.βi j < par.βi lender)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi 0 lender x0 t) = 1) :
    Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t lender)
      atTop (𝓝 1)
```

### 207. `formal/OwnershipDynamicsRegimes.lean:674` — `debt_not_sufficient_for_concentration`

- Verdict: concentration / vanishing share
- Economy: OwnershipDynamicsRegimes [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem debt_not_sufficient_for_concentration
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (lender : I) (x0 : I → ℝ)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (savings retained debt ph alloc Kc : ℝ) :
    (∀ t, regimePath par c γi 0 lender x0 t
      = EqualPatienceFrozen.sharePathOf par c γi x0 t) ∧
    DebtRegimeEquilibrium.fundsWithDebt terms savings retained
        debt (DebtRegimeEquilibrium.interestOn terms debt)
      = FundingPortfolioAndGoodsClosure.fundsOf savings
          retained ∧
    OwnershipShareMap.gammaIOf ph
        (DebtRegimeEquilibrium.fundsWithDebt terms savings
          retained debt
          (DebtRegimeEquilibrium.interestOn terms debt))
        alloc Kc
      = OwnershipShareMap.gammaIOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings
            retained) alloc Kc
```

### 208. `formal/OwnershipDynamicsRegimes.lean:803` — `ownership_dynamics_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: OwnershipDynamicsRegimes [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem ownership_dynamics_witness :
    DebtRegimeEquilibrium.DebtTermsValid witnessTerms ∧
    (1 / 4 : ℝ) ≤ witnessTerms.cap ∧
    (3 / 2 : ℝ) < witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.Participates (5 / 6)
      witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.interestOn witnessTerms (1 / 4)
      = 1 / 4 ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    regimeSuccessor (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4) (1 / 4) 1
        ![1 / 2, 1 / 2] = ![2 / 7, 5 / 7] ∧
    (5 / 8 : ℝ) < 5 / 7 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      = 17 / 32 ∧
    CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ)
      = 29 / 49 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      < CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ)
```

### 209. `formal/OwnershipLiquidityEfficiency.lean:276` — `liqBud_lhc`

- Verdict: long-run share (unsure)
- Economy: OwnershipLiquidityEfficiency
- Assumptions: named hypotheses: hc, hq

```lean
theorem liqBud_lhc (E : OwnershipEconomy I J F D G) (i : I) (env : OwnershipEconomy.Env I J F D G)
    (c : HHChoice J F D G) (hc : c ∈ liqBud E i env)
    (q : ℕ → OwnershipEconomy.Env I J F D G) (hq : Tendsto q atTop (𝓝 env)) :
    ∃ w : ℕ → HHChoice J F D G, (∀ n, w n ∈ liqBud E i (q n)) ∧ Tendsto w atTop (𝓝 c)
```

### 210. `formal/PairEqualisation.lean:383` — `share_of_ratio`

- Verdict: long-run share (unsure)
- Economy: PairEqualisation
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_of_ratio (hg : PairBase g lam gmin gmax) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k)
    (hρ : Tendsto (fun t => (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) atTop (𝓝 1)) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2))
```

### 211. `formal/PairEqualisation.lean:412` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: PairEqualisation
- Assumptions: named hypotheses: hg, hpos

```lean
theorem share_tendsto (hg : PairBounded g lam K gmin gmax) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2))
```

### 212. `formal/PairEqualisation.lean:447` — `power_share_tendsto`

- Verdict: share limit / convergence
- Economy: PairEqualisation
- Assumptions: named hypotheses: hb, hr, hl0, hl1, hcond, hpos

```lean
theorem power_share_tendsto {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) < 1 + lam) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2))
```

### 213. `formal/PairEqualisation.lean:599` — `power_share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PairEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_share_tendsto_witness :
    Tendsto (fun t => x ((gstep (fun k => (1 * k) ^ (1 : ℝ)) (1 / 2))^[t]
        ![1, 2]) 0) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun t => x ((gstep (fun k => (1 * k) ^ (1 : ℝ)) (1 / 2))^[t]
        ![1, 2]) 1) atTop (𝓝 (1 / 2))
```

### 214. `formal/PairEqualisation.lean:612` — `power_share_tendsto_hcond_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: PairEqualisation
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem power_share_tendsto_hcond_drop_NEGATIVE :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 4 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ¬ (4 : ℝ) * (1 - 1 / 2) < 1 + 1 / 2 ∧
      ∃ u : Fin 2 → ℝ, (∀ k, 0 < u k) ∧
        ¬ Tendsto (fun t => x ((gstep (fun k => (1 * k) ^ (4 : ℝ)) (1 / 2))^[t]
            u) 1) atTop (𝓝 (1 / 2))
```

### 215. `formal/ParameterBounds.lean:425` — `concentration_sign_needs_interior_share_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: ParameterBounds
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_sign_needs_interior_share_NEGATIVE :
    elasticity (1 / 2) < 0 ∧
    ¬ lenderShare 0 1 1 < lenderShare 0 2 1
```

### 216. `formal/PartialDepreciationHouseholdSaving.lean:255` — `stationary_share`

- Verdict: stationary shares
- Economy: PartialDepreciationHouseholdSaving [stationary]
- Assumptions: named hypotheses: hA, hK, hL, hC

```lean
theorem stationary_share {A α γ β δ K L C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hα : 0 < α) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    (saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C)
        = LabourConverge.sstar α β δ
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ)
    ∧ (β * grossReturn A α γ δ K L C = 1
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ)
```

### 217. `formal/PathwiseShares.lean:112` — `share_one`

- Verdict: ergodic / almost-sure share
- Economy: PathwiseShares
- Assumptions: named hypotheses: hx0, hg, he, hek, hgap

```lean
theorem share_one (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) {h : H}
    (hek : ∀ k, k ≠ h → ∀ t, e t k = 0) (hgap : ∀ k, k ≠ h → Tendsto (gap g h k) atTop atBot) :
    Tendsto (fun n => xs x0 g e n h) atTop (𝓝 1)
```

### 218. `formal/PatienceConverge.lean:54` — `joint_converges`

- Verdict: share limit / convergence
- Economy: PatienceConverge [Simplex]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem joint_converges (γ lam : ℝ) (β : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ i, 0 < β i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam β ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath γ lam β s0 t i) atTop (𝓝 (ss i))
```

### 219. `formal/PatienceConverge.lean:94` — `joint_converges_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PatienceConverge [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joint_converges_witness :
    ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 0 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 0 ![2, 1] s0 t i) atTop (𝓝 (ss i))
```

### 220. `formal/PatienceConverge.lean:106` — `joint_converges_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: PatienceConverge [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem joint_converges_NEGATIVE :
    ¬ ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 1 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 1 ![2, 1] s0 t i) atTop (𝓝 (ss i))
```

### 221. `formal/PostShockComputeRecovery.lean:331` — `ownership_drift_despite_assumed_capital_convergence`

- Verdict: share limit / convergence
- Economy: PostShockComputeRecovery [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax, hKc

```lean
theorem ownership_drift_despite_assumed_capital_convergence [Nonempty I] {γ : ℝ} {β x0 : I → ℝ}
    {i : I} (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (Kc : ℕ → ℝ) (Kstar : ℝ)
    (hKc : Tendsto Kc atTop (𝓝 Kstar)) :
    Tendsto Kc atTop (𝓝 Kstar) ∧
      Monotone (fun t => sharePath γ 1 β x0 t i) ∧
      Tendsto (fun t => sharePath γ 1 β x0 t i) atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => sharePath γ 1 β x0 t j)
          atTop (𝓝 0) ∧
        (0 < x0 j → ∃ t, sharePath γ 1 β x0 t j < x0 j)
```

### 222. `formal/PostShockComputeRecovery.lean:413` — `recovery_not_restoration`

- Verdict: long-run share (unsure)
- Economy: PostShockComputeRecovery [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax, hj, hxj, hr, hs

```lean
theorem recovery_not_restoration [Nonempty I] {γ : ℝ} {β x0 : I → ℝ}
    {i j : I} (hγ : 0 ≤ γ) (hβ : ∀ k, 0 < β k)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ k, k ≠ i → β k < β i) (hj : j ≠ i) (hxj : 0 < x0 j)
    (tech : TechShock S) (c : S → ℝ) (q u δh ρ : ℝ)
    (hr : 0 < δh + ρ) (μ : S → ℝ) (hμ : MarkovStationary.Law μ)
    (s : S) (hs : c s < u) (hμs : 0 < μ s) :
    ¬ Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 (x0 j)) ∧
      0 < scrapMass μ c u ∧
      max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0 = 0
```

### 223. `formal/PostWageDynamicEquilibriumCapstone.lean:459` — `supplied_infinite_economy_bridge_corollary`

- Verdict: long-run share (unsure)
- Economy: PostWageDynamicEquilibriumCapstone [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem supplied_infinite_economy_bridge_corollary :
    ∀ {I : Type*} {κ : Type*} {J : Type*} {P : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Nonempty I]
  [Nonempty J] (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J) (P := P)),
  (∀ (T t : ℕ),
      (E.finite T).state t = E.inf.state t ∧ (E.finite T).sel t = E.inf.sel t ∧ (E.finite T).price t = E.inf.price t) ∧
    (∀ (t : ℕ),
        E.inf.state t ∈ InvariantDomainAndTruncation.InvariantStates E.A.par E.A.menu E.A.b ∧
          EndogenousDateConsistency.DerivedRegime E.A.par E.A.b (E.inf.state t) (E.inf.sel t) ∧
            E.inf.price t = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
              E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par (E.inf.state t) (E.inf.sel t) =
                  E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t) ∧
                (E.inf.state (t + 1)).K = (1 - E.A.par.δ) * (E.inf.state t).K + (E.inf.sel t).alloc ∧
                  (E.inf.state (t + 1)).x =
                      ConstrainedShares.stepK (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ (E.inf.state t).x ∧
                    VotedOwnership.Simplex (E.inf.state t).x) ∧
      Filter.Tendsto (fun t => (E.inf.state t).K) Filter.atTop (nhds E.A.st.sStar.K) ∧
        Filter.Tendsto (fun t => (E.inf.state t).Kc) Filter.atTop (nhds E.A.st.sStar.Kc) ∧
          (∀ (i : I), Filter.Tendsto (fun t => (E.inf.state t).x i) Filter.atTop (nhds (E.A.st.sStar.x i))) ∧
            Filter.Tendsto (fun t => (E.inf.sel t).L) Filter.atTop (nhds E.A.st.sel.L) ∧
              E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
                (∀ (i : I), TransversalityNoBubble.HouseholdTVC E.A.par E.A.menu E.A.b E.inf i) ∧
                  (∀ (i : I),
                      FiatNoBubble.TVC (TransversalityNoBubble.sdfOf E.A.par i)
                        (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)) ∧
                    (∀ (i : I),
                        FiatNoBubble.Prices (TransversalityNoBubble.sdfOf E.A.par i)
                            (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)
                            (TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf) →
                          (∀ (t : ℕ), 0 ≤ TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf t) →
                            ∀ (t : ℕ),
                              HasSum
                                (fun k =>
                                  TransversalityNoBubble.sdfOf E.A.par i (t + k + 1) *
                                    TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf (t + k + 1))
                                (TransversalityNoBubble.sdfOf E.A.par i t *
                                  TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf t)) ∧
                      (∀ (γ lam : ℝ),
                          0 < γ →
                            0 ≤ lam →
                              lam < 1 →
                                (∀ (t : ℕ), (E.inf.sel t).γi = γ) →
                                  (∀ (t : ℕ), (E.inf.sel t).lamUsed = lam) →
                                    E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
                                      ∃ ss,
                                        VotedOwnership.Simplex ss ∧
                                          ss = E.A.st.sStar.x ∧
                                            ∀ (i : I), (1 - lam) * γ / ↑(Fintype.card I) / (1 + γ) ≤ ss i ∧ 0 < ss i)
```

### 224. `formal/PostWageDynamicEquilibriumCapstone.lean:532` — `headline_bridge_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PostWageDynamicEquilibriumCapstone [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge_witness :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
        E.A.st.sStar.Kc = 1 ∧
        (∀ (T t : ℕ),
              (E.finite T).state t = E.inf.state t ∧ (E.finite T).sel t = E.inf.sel t ∧ (E.finite T).price t = E.inf.price t) ∧
            (∀ (t : ℕ),
                E.inf.state t ∈ InvariantDomainAndTruncation.InvariantStates E.A.par E.A.menu E.A.b ∧
                  EndogenousDateConsistency.DerivedRegime E.A.par E.A.b (E.inf.state t) (E.inf.sel t) ∧
                    E.inf.price t = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
                      E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par (E.inf.state t) (E.inf.sel t) =
                          E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par (E.inf.state t) (E.inf.sel t) ∧
                        (E.inf.state (t + 1)).K = (1 - E.A.par.δ) * (E.inf.state t).K + (E.inf.sel t).alloc ∧
                          (E.inf.state (t + 1)).x =
                              ConstrainedShares.stepK (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ (E.inf.state t).x ∧
                            VotedOwnership.Simplex (E.inf.state t).x) ∧
              Filter.Tendsto (fun t => (E.inf.state t).K) Filter.atTop (nhds E.A.st.sStar.K) ∧
                Filter.Tendsto (fun t => (E.inf.state t).Kc) Filter.atTop (nhds E.A.st.sStar.Kc) ∧
                  (∀ (i : Fin 1), Filter.Tendsto (fun t => (E.inf.state t).x i) Filter.atTop (nhds (E.A.st.sStar.x i))) ∧
                    Filter.Tendsto (fun t => (E.inf.sel t).L) Filter.atTop (nhds E.A.st.sel.L) ∧
                      E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
                        (∀ (i : Fin 1), TransversalityNoBubble.HouseholdTVC E.A.par E.A.menu E.A.b E.inf i) ∧
                          (∀ (i : Fin 1),
                              FiatNoBubble.TVC (TransversalityNoBubble.sdfOf E.A.par i)
                                (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)) ∧
                            (∀ (i : Fin 1),
                                FiatNoBubble.Prices (TransversalityNoBubble.sdfOf E.A.par i)
                                    (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf)
                                    (TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf) →
                                  (∀ (t : ℕ), 0 ≤ TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf t) →
                                    ∀ (t : ℕ),
                                      HasSum
                                        (fun k =>
                                          TransversalityNoBubble.sdfOf E.A.par i (t + k + 1) *
                                            TransversalityNoBubble.dividendOf E.A.par E.A.menu E.A.b E.inf (t + k + 1))
                                        (TransversalityNoBubble.sdfOf E.A.par i t *
                                          TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b E.inf t)) ∧
                              (∀ (γ lam : ℝ),
                                  0 < γ →
                                    0 ≤ lam →
                                      lam < 1 →
                                        (∀ (t : ℕ), (E.inf.sel t).γi = γ) →
                                          (∀ (t : ℕ), (E.inf.sel t).lamUsed = lam) →
                                            E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
                                              ∃ ss,
                                                VotedOwnership.Simplex ss ∧
                                                  ss = E.A.st.sStar.x ∧
                                                    ∀ (i : Fin 1), (1 - lam) * γ / ↑(Fintype.card (Fin 1)) / (1 + γ) ≤ ss i ∧ 0 < ss i)
```

### 225. `formal/PowerConcentration.lean:180` — `share_tendsto_zero`

- Verdict: share limit / convergence
- Economy: PowerConcentration
- Assumptions: named hypotheses: hpos, hb, hr, hL, hfL

```lean
theorem share_tendsto_zero {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr : 1 < r)
    {L f : H} (hL : ∀ k, u k ≤ u L) (hfL : u f < u L) :
    Tendsto (fun t => x ((pstep b r)^[t] u) f) atTop (𝓝 0)
```

### 226. `formal/PowerConcentration.lean:191` — `leader_share_tendsto_one`

- Verdict: concentration / vanishing share
- Economy: PowerConcentration
- Assumptions: named hypotheses: hpos, hb, hr, hLs

```lean
theorem leader_share_tendsto_one [DecidableEq H] {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (hb : 0 < b) (hr : 1 < r) {L : H} (hLs : ∀ k, k ≠ L → u k < u L) :
    Tendsto (fun t => x ((pstep b r)^[t] u) L) atTop (𝓝 1)
```

### 227. `formal/PowerConcentration.lean:225` — `leader_share_tendsto_one_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PowerConcentration
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem leader_share_tendsto_one_witness :
    (∀ k, 0 < (![1, 3] : Fin 2 → ℝ) k) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      (∀ k, k ≠ 1 → (![1, 3] : Fin 2 → ℝ) k < (![1, 3] : Fin 2 → ℝ) 1) ∧
      Tendsto (fun t => x ((pstep 1 2)^[t] (![1, 3] : Fin 2 → ℝ)) 1)
        atTop (𝓝 1)
```

### 228. `formal/PowerConcentration.lean:246` — `leader_share_tendsto_one_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: PowerConcentration
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem leader_share_tendsto_one_NEGATIVE :
    (∀ k, 0 < (![3, 3] : Fin 2 → ℝ) k) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      ¬ (∀ k, k ≠ 1 → (![3, 3] : Fin 2 → ℝ) k < (![3, 3] : Fin 2 → ℝ) 1) ∧
      ¬ Tendsto (fun t => x ((pstep 1 2)^[t] (![3, 3] : Fin 2 → ℝ)) 1)
        atTop (𝓝 1)
```

### 229. `formal/PowerCostLimit.lean:203` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: PowerCostLimit
- Assumptions: named hypotheses: hpos, hb, hr0, hr1

```lean
theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i : H) :
    Tendsto (fun t => x ((pstep b r)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 230. `formal/PowerCostLimit.lean:221` — `share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PowerCostLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_witness :
    Filter.Tendsto (fun t => x ((pstep 1 (1 / 2))^[t] ![1, 3]) 0)
        Filter.atTop (nhds (1 / 2)) ∧
      pstep 1 (1 / 2) ![1, 3] 1 / pstep 1 (1 / 2) ![1, 3] 0 < 3
```

### 231. `formal/PowerCostLimit.lean:239` — `share_tendsto_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: PowerCostLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_NEGATIVE :
    ¬ (1 : ℝ) < 1 ∧
    ¬ Filter.Tendsto (fun t => x ((pstep 1 1)^[t] ![1, 3]) 0)
        Filter.atTop (nhds (1 / 2))
```

### 232. `formal/PricedIssuance.lean:46` — `slow_prices_wash_out`

- Verdict: long-run share (unsure)
- Economy: PricedIssuance
- Assumptions: named hypotheses: hN, hC, hx0, hx

```lean
theorem slow_prices_wash_out {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i)
    {x : ℕ → ℝ} (hx0 : ∀ t, 0 ≤ x t) (hx : Tendsto x atTop atTop) (i : H) :
    Tendsto (fun t => share u0 c (x t) i) atTop (𝓝 (c i / ∑ k, c k))
```

### 233. `formal/PricedIssuance.lean:60` — `fast_prices_persist`

- Verdict: shares frozen / persist
- Economy: PricedIssuance
- Assumptions: named hypotheses: hN, hC, hL, hx

```lean
theorem fast_prices_persist {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i)
    {x : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hx : Tendsto x atTop (𝓝 L)) (i : H) :
    Tendsto (fun t => share u0 c (x t) i) atTop
      (𝓝 ((u0 i + L * c i) / (∑ j, u0 j + L * ∑ j, c j)))
```

### 234. `formal/PricedIssuance.lean:78` — `geometric_shares`

- Verdict: long-run share (unsure)
- Economy: PricedIssuance
- Assumptions: named hypotheses: hN, hC

```lean
theorem geometric_shares {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (i : H) :
    Tendsto (fun t => share u0 c (S (fun s => (2 : ℝ) ^ s) t) i) atTop
      (𝓝 ((u0 i + 2 * c i) / (∑ j, u0 j + 2 * ∑ j, c j)))
```

### 235. `formal/PricedIssuance.lean:87` — `slow_prices_wash_out_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: PricedIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem slow_prices_wash_out_witness :
    Filter.Tendsto (fun t : ℕ => share ![3, 1] ![1, 1] t 0) Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (fun t => share ![3, 1] ![1, 1] (S (fun s => (2 : ℝ) ^ s) t) 0)
        Filter.atTop (nhds (5 / 8))
```

### 236. `formal/PricedIssuance.lean:105` — `slow_prices_wash_out_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: PricedIssuance
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem slow_prices_wash_out_NEGATIVE :
    ¬ Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop Filter.atTop ∧
    ¬ Filter.Tendsto (fun _t : ℕ => share ![3, 1] ![1, 1] 0 0) Filter.atTop (nhds (1 / 2))
```

### 237. `formal/RandomShares.lean:101` — `share_one_ae`

- Verdict: ergodic / almost-sure share
- Economy: RandomShares
- Assumptions: named hypotheses: hg, hgap, hm, hind, hid, hlaw, hx, hstep

```lean
theorem share_one_ae {q : Sx → ℝ} {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∑ s, q s * Real.log (g k s) < ∑ s, q s * Real.log (g h s))
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {x : Ω → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k
      = x y t h / x y t k * (g h (ω t y) / g k (ω t y))) :
    ∀ᵐ y ∂μ, Tendsto (fun n => x y n h / ∑ k, x y n k) atTop (𝓝 1)
```

### 238. `formal/RepeatedContribution.lean:384` — `share_limit`

- Verdict: share limit / convergence
- Economy: RepeatedContribution
- Assumptions: named hypotheses: hl0, hl1, hN

```lean
theorem share_limit [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hN : 0 < ∑ j, u0 j) (i : I) :
    Tendsto (fun t => share (units θ κ lam u0 t) i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ)))
```

### 239. `formal/RepeatedContribution.lean:456` — `pro_rata_limit`

- Verdict: share limit / convergence
- Economy: RepeatedContribution
- Assumptions: named hypotheses: hN

```lean
theorem pro_rata_limit [Nonempty I] (θ κ : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hN : 0 < ∑ j, u0 j) (i : I) :
    Tendsto (fun t => share (units θ κ 1 u0 t) i) atTop (𝓝 (1 / (Fintype.card I : ℝ)))
```

### 240. `formal/RepeatedContribution.lean:467` — `witness_share_limit`

- Verdict: secondary / bundle (unsure direct)
- Economy: RepeatedContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem witness_share_limit :
    Tendsto (fun t : ℕ => share (units 1 1 (1 / 2) (![1, 3] : Fin 2 → ℝ) t) (0 : Fin 2))
      atTop (𝓝 (1 / (Fintype.card (Fin 2) : ℝ)))
```

### 241. `formal/RepeatedContribution.lean:478` — `share_limit_NEGATIVE_dropping_hl0`

- Verdict: secondary / bundle (unsure direct)
- Economy: RepeatedContribution
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_NEGATIVE_dropping_hl0 :
    ¬ Tendsto (fun t : ℕ => share (units 1 1 0 (![1, 3] : Fin 2 → ℝ) t) (0 : Fin 2))
      atTop (𝓝 (1 / (Fintype.card (Fin 2) : ℝ)))
```

### 242. `formal/RiskAverseLimit.lean:263` — `share_tendsto`

- Verdict: share limit / convergence
- Economy: RiskAverseLimit
- Assumptions: named hypotheses: hpos, hv, hvk

```lean
theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (hvk : v ≤ κ) (i : H) :
    Tendsto (fun t => x ((rstep θ κ v)^[t] u) i) atTop (𝓝 (1 / Fintype.card H))
```

### 243. `formal/RiskAverseLimit.lean:289` — `share_tendsto_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: RiskAverseLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_witness :
    Filter.Tendsto (fun t => x ((rstep 1 1 (1 / 2))^[t] ![1, 3]) 0)
        Filter.atTop (nhds (1 / 2)) ∧
      rstep 1 1 (1 / 2) ![1, 3] 1 / rstep 1 1 (1 / 2) ![1, 3] 0 < 3
```

### 244. `formal/RiskAverseLimit.lean:306` — `share_tendsto_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: RiskAverseLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_tendsto_NEGATIVE :
    ¬ (0 : ℝ) < 0 ∧
    ¬ Filter.Tendsto (fun t => x ((rstep 0 1 (1 / 2))^[t] ![1, 3]) 0)
        Filter.atTop (nhds (1 / 2))
```

### 245. `formal/SelectionAS.lean:106` — `share_one_ae`

- Verdict: ergodic / almost-sure share
- Economy: SelectionAS
- Assumptions: named hypotheses: hq, hq1, htrue, hwrong, hm, hind, hid, hlaw, hT, hstep

```lean
theorem share_one_ae {q : Sx → ℝ} (hq : ∀ s, 0 < q s) (hq1 : ∑ s, q s = 1)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {h : Hh}
    (htrue : π h = q) (hwrong : ∀ k, k ≠ h → π k ≠ q) {ω : ℕ → Ω → Sx}
    (hm : ∀ i, Measurable (ω i)) (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t k, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (π h (ω t x) / π k (ω t x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n h / ∑ k, T x n k) atTop (𝓝 1)
```

### 246. `formal/SeparationOfComputePowers.lean:680` — `boundaries_wave9`

- Verdict: secondary / bundle (unsure direct)
- Economy: SeparationOfComputePowers
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem boundaries_wave9 :
    (∃ v : RepeatedComputeIssuanceVoting.RepeatedVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt v 0 = 0 ∧
      RepeatedComputeIssuanceVoting.lamAt v 1 = 1 ∧
      RepeatedComputeIssuanceVoting.lamAt v 2 = 0) ∧
    (∃ p : UnequalPatienceComputeVoting.PatienceVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) 0 = 0 ∧
      ∀ t, 1 ≤ t → RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3)
        ({2} : Finset (Fin 3))ᶜ) ∧
    ((∀ n : ℕ, ComputeConstitutionalAmendments.Amends
        ![((n : ℝ) + 3) / ((n : ℝ) + 4), 1 / ((n : ℝ) + 4)]
        ⟨0, 1 / 2, 2 / 3, 1, (1 / 2) ^ n, 1, 0, n⟩
        ⟨fun c' => { c' with auditBudget := c'.auditBudget / 2 },
          0, true⟩ {0}) ∧
      Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop
        (nhds 0)) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (i : I)
        {κ : ℝ}, 0 < κ → κ < x i → ∀ n : ℕ, 0 < n →
        x i ≤ n * κ →
        ∑ j : Fin n, min (DynamicOwnershipVoteCaps.splitHolding
            x i n j) κ = x i) ∧
    (∃ c : ComputeControllerPrivateBenefits.Controller (Fin 3),
      c.stake = 1 / 10 ∧ ∀ t,
        0 < ComputeControllerPrivateBenefits.extractionGain
          c (-5) t) ∧
    ((∀ i : Fin 3, ¬ VotingPower.Decisive (fun _ => (1 : ℝ) / 3)
          (1 / 2) {i}) ∧
      DynamicOwnershipVoteCaps.CapHolds (1 / 3) (1 / 2)
        (fun _ : Fin 3 => (1 : ℝ) / 3)) ∧
    (¬ ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1 ∧
      ∀ filed : ℕ,
        ¬ ComputeGovernanceAppeals.CanAppeal
          (⟨1, 0, 1, 5, 3⟩ :
            ComputeGovernanceAppeals.GovernanceAppeal (Fin 2))
          (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2)
          (![10, 1 / 2] : Fin 2 → ℝ) filed) ∧
    (∃ c : StateContingentComputeGovernance.ContingentConstitution
        (Fin 2) (Fin 3),
      ∃ c0 : ComputeConstitutionalAmendments.Constitution,
        (∀ s, ComputeConstitutionalAmendments.Amends
            ![3 / 5, 1 / 5, 1 / 5] c0
            ⟨fun _ => c.rule s, 0, true⟩ {0}) ∧
        VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
          (c.rule 1).quota {0} ∧
        ¬ VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
            (c.rule 0).quota {0})
```

### 247. `formal/ShareWeightedVoting.lean:83` — `share_rule_frozen`

- Verdict: shares frozen / persist
- Economy: ShareWeightedVoting
- Assumptions: named hypotheses: hlo0, hlo1

```lean
theorem share_rule_frozen [Nonempty I] (γ lo : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) (t : ℕ) :
    votedRule lo (votedPath γ lo (fun s => s) s0 t) (votedPath γ lo (fun s => s) s0 t)
      = votedRule lo s0 s0
```

### 248. `formal/ShareWeightedVoting.lean:100` — `share_rule_frozen_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ShareWeightedVoting
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_rule_frozen_witness :
    votedRule 0
        (votedPath 1 0 (fun u : Bool → ℝ => u)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5) 2)
        (votedPath 1 0 (fun u : Bool → ℝ => u)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5) 2)
      = votedRule 0 (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5)
```

### 249. `formal/ShareWeightedVoting.lean:118` — `share_rule_frozen_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: ShareWeightedVoting
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_rule_frozen_NEGATIVE :
    ¬ votedRule 9
        (votedPath 1 9 (fun u : Bool → ℝ => u)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5) 1)
        (votedPath 1 9 (fun u : Bool → ℝ => u)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5) 1)
      = votedRule 9 (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5)
          (fun b : Bool => if b then (3 / 10 : ℝ) else 2 / 5)
```

### 250. `formal/StabilityConvergenceShareOwnershipPrice.lean:76` — `share_tendsto_iff_sstar`

- Verdict: share limit / convergence
- Economy: StabilityConvergenceShareOwnershipPrice
- Assumptions: named hypotheses: _h0; hypothesis bundles: LabourCorners.Hyp

```lean
theorem share_tendsto_iff_sstar {I : Type*} [Fintype I]
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (_H : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (_h0 : 0 < K0) :
    Tendsto (fun t => α * β - (1 - β) * (1 - δ) *
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
          OwnerSavingPath.Yk μ m φ A α
            (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ)) ↔
    Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ))
```

### 251. `formal/StabilityConvergenceShareOwnershipPrice.lean:161` — `ownership_converges_geometric`

- Verdict: share limit / convergence
- Economy: StabilityConvergenceShareOwnershipPrice
- Assumptions: named hypotheses: hg0, hl0, hl1, hn

```lean
theorem ownership_converges_geometric (γ : ℕ → ℝ)
    {g0 lam n x0 : ℝ} (hg0 : 0 < g0) (hγ : ∀ t, g0 ≤ γ t)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : n ≠ 0) :
    Tendsto (ShareConvergence.path γ lam n x0) atTop (𝓝 (1 / n)) ∧
      ∀ t, |ShareConvergence.path γ lam n x0 t - 1 / n|
        ≤ ShareConvergence.rho g0 lam ^ t * |x0 - 1 / n|
```

### 252. `formal/StabilityConvergenceShareOwnershipPrice.lean:172` — `pro_rata_no_convergence_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: StabilityConvergenceShareOwnershipPrice
- Assumptions: named hypotheses: hx

```lean
theorem pro_rata_no_convergence_NEGATIVE (γ : ℕ → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) {n x0 : ℝ} (hx : x0 ≠ 1 / n) :
    ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))
```

### 253. `formal/StabilityConvergenceShareOwnershipPrice.lean:194` — `headline_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: StabilityConvergenceShareOwnershipPrice
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_witness :
    (Tendsto (fun t => (1 / 2 : ℝ) * (1 / 2)
        - (1 - 1 / 2) * (1 - 1 / 2) *
          (OwnerSavingPath.Ko (fun _ : Fin 1 => (1 : ℝ))
              (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
              1 (1 / 2) (1 / 2) (1 / 2) 1 t /
            OwnerSavingPath.Yk (fun _ : Fin 1 => (1 : ℝ))
              (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
              1 (1 / 2)
              (OwnerSavingPath.Ko (fun _ : Fin 1 => (1 : ℝ))
                (fun _ : Fin 1 => (0 : ℝ))
                (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 2) (1 / 2)
                (1 / 2) 1 t)))
      atTop (𝓝 (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2))) ↔
    Tendsto (fun t => OwnerSavingPath.Ko (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          1 (1 / 2) (1 / 2) (1 / 2) 1 t /
        OwnerSavingPath.Yk (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          1 (1 / 2)
          (OwnerSavingPath.Ko (fun _ : Fin 1 => (1 : ℝ))
            (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
            1 (1 / 2) (1 / 2) (1 / 2) 1 t))
      atTop (𝓝 (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)
        / (1 / 2)))) ∧
    Tendsto (ShareConvergence.path (fun _ => 1) (1 / 2) 2 0)
      atTop (𝓝 (1 / 2)) ∧
    ∀ t, |ShareConvergence.path (fun _ => 1) (1 / 2) 2 0 t
        - 1 / 2|
      ≤ ShareConvergence.rho 1 (1 / 2) ^ t * |(0 : ℝ) - 1 / 2|
```

### 254. `formal/StabilityConvergenceShareOwnershipPrice.lean:238` — `lam_one_drop_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: StabilityConvergenceShareOwnershipPrice
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem lam_one_drop_NEGATIVE :
    ¬ (1 : ℝ) < 1 ∧
      ¬ Tendsto (ShareConvergence.path (fun _ => 1) 1 2 0)
        atTop (𝓝 (1 / 2))
```

### 255. `formal/StableBroadBasedOwnership.lean:92` — `converges_above_floor`

- Verdict: share limit / convergence
- Economy: StableBroadBasedOwnership
- Assumptions: named hypotheses: hg, hf, hf1, ht

```lean
theorem converges_above_floor (growth frac target start m : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1)
    (ht : m ≤ target) :
    Tendsto (AutomationOwnership.shareAt growth frac target start)
      atTop (𝓝 target) ∧ m ≤ target
```

### 256. `formal/StateContingentComputeGovernance.lean:495` — `contingent_capture_avoidance`

- Verdict: long-run share (unsure)
- Economy: StateContingentComputeGovernance [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem contingent_capture_avoidance [Nonempty ι]
    (c : ContingentConstitution S ι) :
    (∀ (lo : ℝ), (∀ s, contingentLam c s = lo) →
      ∀ (σ : ℕ → S) (t : ℕ), (datedRule c σ t).lo = lo) ∧
    (∀ (b : S), contingentLam c b = 1 →
      ∀ (σ : ℕ → S) (t : ℕ), σ t = b →
        (datedRule c σ t).lo = 1) ∧
    (∀ (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ i, 0 < p.β i) →
      VotedOwnership.Simplex p.x0 →
      ∀ {i : ι}, 0 < p.x0 i →
      (∀ j, j ≠ i → p.β j < p.β i) →
      (∀ T, 1 / 2 <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) T i →
        (∀ t, T ≤ t →
          RepeatedComputeIssuanceVoting.lamAt
              (UnequalPatienceComputeVoting.toRepeated p) t = 1 ∧
          1 / 2 < RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t i) ∧
        Tendsto (fun t =>
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i)
          atTop (𝓝 1) ∧
        ∀ j, j ≠ i → Tendsto (fun t =>
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t j)
          atTop (𝓝 0)) ∧
      (1 / 2 < p.x0 i → ∀ t,
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1)) ∧
    (∀ [DecidableEq ι]
        (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ i, 0 < p.β i) →
      VotedOwnership.Simplex p.x0 →
      ∀ {i : ι}, 3 ≤ Fintype.card ι →
      (∀ j, j ≠ i → (Fintype.card ι : ℝ) * p.β j ≤ p.β i) →
      (Fintype.card ι : ℝ) * (1 + p.γ)
        < 2 * ((Fintype.card ι : ℝ) - 1) * (1 - p.lo) * p.γ →
      ((∀ j, j ≠ i → p.x0 j < 1 / (Fintype.card ι : ℝ)) ∧
        p.x0 i < 1 / 2) →
      (∀ t, RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo ∧
        (∀ j, j ≠ i →
          RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t j
            < 1 / (Fintype.card ι : ℝ)) ∧
        RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i
          < 1 / 2 ∧
        1 / (Fintype.card ι : ℝ) <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i) ∧
      (∀ t j, (1 - p.lo) * p.γ / (Fintype.card ι : ℝ)
          / (1 + p.γ) ≤
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) (t + 1) j) ∧
      ¬ ∃ T, ∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1)
```

### 257. `formal/StationaryDistributionComputeGE.lean:290` — `share_long_run`

- Verdict: long-run share (unsure)
- Economy: StationaryDistributionComputeGE
- Assumptions: named hypotheses: hg, hgap, hx, hstep, hgapk, he, hek, hx', hxh, hnext, hx0

```lean
theorem share_long_run {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]
    [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
    {ν : Measure (ℕ → Sx)} [IsProbabilityMeasure ν]
    (hν : Ergodic ErgodicShares.shift ν)
    {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {i h k : Hh}
    (hgap : ∀ j, j ≠ i →
      ∫ y, Real.log (g j (y 0)) ∂ν < ∫ y, Real.log (g i (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 < x y t j)
    (hstep : ∀ y t j, x y (t + 1) i / x y (t + 1) j
      = x y t i / x y t j * (g i (y t) / g j (y t)))
    (hgapk : ∫ y, Real.log (g k (y 0)) ∂ν
      < ∫ y, Real.log (g h (y 0)) ∂ν)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x' : (ℕ → Sx) → ℕ → Hh → ℝ} (hx' : ∀ y t j, 0 ≤ x' y t j)
    (hxh : ∀ y t, 0 < x' y t h)
    (hnext : ∀ y t, x' y (t + 1)
      = ShareDynamics.next (x' y t) (fun j => g j (y t)) (e t))
    (hx0 : ∀ y, 0 < x' y 0 k) :
    (∀ᵐ y ∂ν, Tendsto (fun n => x y n i / ∑ j, x y n j) atTop (𝓝 1)) ∧
      (∀ᵐ y ∂ν, Tendsto (fun n => x' y n k / x' y n h) atTop (𝓝 0))
```

### 258. `formal/StationaryDistributionComputeGE.lean:322` — `share_concentration_floor`

- Verdict: concentration / vanishing share
- Economy: StationaryDistributionComputeGE [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax, hx, hxpos

```lean
theorem share_concentration_floor {I : Type*} [Fintype I] [Nonempty I]
    {γ lam : ℝ} {β x0 x : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (hx : VotedOwnership.Simplex x) (hxpos : ∀ j, 0 < x j) :
    (Monotone (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
        atTop (𝓝 0)) ∧
      Tendsto (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
        atTop (𝓝 1)) ∧
    ((∀ j k, β j ≠ β k → ConstrainedShares.stepK γ 1 β x ≠ x) ∧
      (∀ j, UnequalPatienceComputeGE.aggPatience β x < β j →
        x j < ConstrainedShares.stepK γ 1 β x j)) ∧
    (0 ≤ lam → lam < 1 → 0 < γ → ∀ j,
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ConstrainedShares.stepK γ lam β x j ∧
        0 < ConstrainedShares.stepK γ lam β x j)
```

### 259. `formal/StationaryHolder.lean:96` — `stationary_ownership`

- Verdict: stationary shares
- Economy: StationaryHolder [stationary]
- Assumptions: named hypotheses: h0, hle, hy, hK, hc

```lean
theorem stationary_ownership {I : Type*} [Fintype I] [DecidableEq I] (β : I → ℝ) (R : ℝ)
    (y : I → ℝ) (i0 : I) (K : ℝ) (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (h0 : β i0 * R = 1)
    (hle : ∀ i, β i * R ≤ 1) (hy : ∀ i, 0 < y i) (hK : 0 ≤ K)
    (hc : 0 < (R - 1) * K + y i0) :
    (∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))
```

### 260. `formal/StationaryHolder.lean:121` — `stationary_ownership_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: StationaryHolder [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_ownership_witness :
    (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) = 1) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) → ∀ T : ℕ,
      ∑ t ∈ range (T + 1), ![1 / 2, 1 / 4] i ^ t *
          Real.log (cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) ≤
        ∑ t ∈ range (T + 1), ![1 / 2, 1 / 4] i ^ t * Real.log (![1, 1] i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t) →
      ∀ U : ℝ,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        ![1 / 2, 1 / 4] 0 ^ t *
          Real.log (cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t))
        atTop (𝓝 U) →
      U ≤ (1 - ![1 / 2, 1 / 4] 0)⁻¹ * Real.log ((2 - 1) * 1 + ![1, 1] 0))
```

### 261. `formal/StationaryHolder.lean:154` — `stationary_ownership_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: StationaryHolder [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_ownership_NEGATIVE :
    ¬ ((∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) = 1) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) → ∀ T : ℕ,
      ∑ t ∈ range (T + 1), ![1 / 2, 2] i ^ t *
          Real.log (cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) ≤
        ∑ t ∈ range (T + 1), ![1 / 2, 2] i ^ t * Real.log (![1, 1] i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t) →
      ∀ U : ℝ,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        ![1 / 2, 2] 0 ^ t *
          Real.log (cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t))
        atTop (𝓝 U) →
      U ≤ (1 - ![1 / 2, 2] 0)⁻¹ * Real.log ((2 - 1) * 1 + ![1, 1] 0)))
```

### 262. `formal/StationaryOwnershipEquilibrium.lean:149` — `stationary_ownership_equilibrium`

- Verdict: stationary shares
- Economy: StationaryOwnershipEquilibrium [stationary, equilibrium]
- Assumptions: named hypotheses: hA, hP, hw, hl, hcb, hcb1, hL

```lean
theorem stationary_ownership_equilibrium
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {β π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβπ : β * (1 + π) = 1)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 < w) {l : G → ℝ} (hl : ∀ j, 0 < l j)
    {cb : G → ℝ} (hcb : ∀ g, 0 ≤ cb g) (hcb1 : 0 < ∑ g, cb g)
    {L θ₀ : I → ℝ} (hL : ∀ i, 0 < L i) (hθ : ∀ i, 0 ≤ θ₀ i) (hθ1 : ∑ i, θ₀ i = 1) :
    ∃ (p x : G → ℝ) (Z K P : ℝ) (zs : I → ℝ),
      K = ∑ j, vecMul p A j * x j ∧ P = ∑ g, p g * cb g ∧
      -- ownership prices with residual return `π`
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
      0 < P ∧ 0 ≤ K ∧ 0 < π ∧
      -- the stock is the reproduction path
      (∀ g, 0 ≤ x g) ∧ (∀ g, x g = mulVec A x g + Z * cb g) ∧ 0 < Z ∧
      -- labour, goods and ownership clear at every date
      (∑ j, l j * x j = ∑ i, L i) ∧ (∀ g, ∑ i, zs i * cb g = Z * cb g) ∧
      (∑ i, θ₀ i * K = K) ∧
      -- stationary plans meet the budget with equality
      (∀ i, 0 < zs i ∧ P * zs i + θ₀ i * K = w * L i + (1 + π) * (θ₀ i * K)) ∧
      -- and beat every feasible debt-free path
      (∀ i (z a : ℕ → ℝ), (∀ t, 0 < z t) → (∀ t, 0 ≤ a t) →
        P * z 0 + a 0 ≤ w * L i + (1 + π) * (θ₀ i * K) →
        (∀ t, P * z (t + 1) + a (t + 1) ≤ w * L i + (1 + π) * a t) →
        (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log (zs i)) ≤
          β ^ N / (P * zs i) * (θ₀ i * K - a N)) ∧
        (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
          β ^ t * (Real.log (z t) - Real.log (zs i))) atTop (𝓝 Lim) → Lim ≤ 0))
```

### 263. `formal/StationaryOwnershipEquilibrium.lean:276` — `stationary_ownership_equilibrium_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: StationaryOwnershipEquilibrium [stationary, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_ownership_equilibrium_witness :
    ∃ (p x : Unit → ℝ) (Z K P : ℝ) (zs : Unit → ℝ),
      K = ∑ j, SelfReproduction.vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j * x j ∧
      P = ∑ g, p g * (fun _ : Unit => (1 : ℝ)) g ∧
      (∀ j, 0 ≤ p j) ∧
      (∀ j, p j = (1 + (1 / 2 : ℝ)) *
        SelfReproduction.vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j +
        1 * (fun _ : Unit => (1 : ℝ)) j) ∧
      0 < P ∧ 0 ≤ K ∧ 0 < (1 / 2 : ℝ) ∧
      (∀ g, 0 ≤ x g) ∧
      (∀ g, x g = SelfReproduction.mulVec (fun _ _ : Unit => (1 / 2 : ℝ)) x g +
        Z * (fun _ : Unit => (1 : ℝ)) g) ∧
      0 < Z ∧
      (∑ j, (fun _ : Unit => (1 : ℝ)) j * x j = ∑ i, (fun _ : Unit => (1 : ℝ)) i) ∧
      (∀ g, ∑ i, zs i * (fun _ : Unit => (1 : ℝ)) g =
        Z * (fun _ : Unit => (1 : ℝ)) g) ∧
      (∑ i, (fun _ : Unit => (1 : ℝ)) i * K = K) ∧
      (∀ i, 0 < zs i ∧ P * zs i + (fun _ : Unit => (1 : ℝ)) i * K =
        1 * (fun _ : Unit => (1 : ℝ)) i +
          (1 + (1 / 2 : ℝ)) * ((fun _ : Unit => (1 : ℝ)) i * K)) ∧
      (∀ i (z a : ℕ → ℝ), (∀ t, 0 < z t) → (∀ t, 0 ≤ a t) →
        P * z 0 + a 0 ≤ 1 * (fun _ : Unit => (1 : ℝ)) i +
          (1 + (1 / 2 : ℝ)) * ((fun _ : Unit => (1 : ℝ)) i * K) →
        (∀ t, P * z (t + 1) + a (t + 1) ≤
          1 * (fun _ : Unit => (1 : ℝ)) i + (1 + (1 / 2 : ℝ)) * a t) →
        (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ t * (Real.log (z t) - Real.log (zs i)) ≤
          (2 / 3 : ℝ) ^ N / (P * zs i) * ((fun _ : Unit => (1 : ℝ)) i * K - a N)) ∧
        (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ t * (Real.log (z t) - Real.log (zs i))) atTop (𝓝 Lim) →
          Lim ≤ 0))
```

### 264. `formal/StationaryOwnershipEquilibrium.lean:337` — `stationary_ownership_equilibrium_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: StationaryOwnershipEquilibrium [stationary, equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_ownership_equilibrium_NEGATIVE :
    ¬ ∃ (p x : Unit → ℝ) (Z K P : ℝ) (zs : Unit → ℝ),
      K = ∑ j, SelfReproduction.vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j * x j ∧
      P = ∑ g, p g * (fun _ : Unit => (0 : ℝ)) g ∧
      (∀ j, 0 ≤ p j) ∧
      (∀ j, p j = (1 + (1 / 2 : ℝ)) *
        SelfReproduction.vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j +
        1 * (fun _ : Unit => (1 : ℝ)) j) ∧
      0 < P ∧ 0 ≤ K ∧ 0 < (1 / 2 : ℝ) ∧
      (∀ g, 0 ≤ x g) ∧
      (∀ g, x g = SelfReproduction.mulVec (fun _ _ : Unit => (1 / 2 : ℝ)) x g +
        Z * (fun _ : Unit => (0 : ℝ)) g) ∧
      0 < Z ∧
      (∑ j, (fun _ : Unit => (1 : ℝ)) j * x j = ∑ i, (fun _ : Unit => (1 : ℝ)) i) ∧
      (∀ g, ∑ i, zs i * (fun _ : Unit => (0 : ℝ)) g =
        Z * (fun _ : Unit => (0 : ℝ)) g) ∧
      (∑ i, (fun _ : Unit => (1 : ℝ)) i * K = K) ∧
      (∀ i, 0 < zs i ∧ P * zs i + (fun _ : Unit => (1 : ℝ)) i * K =
        1 * (fun _ : Unit => (1 : ℝ)) i +
          (1 + (1 / 2 : ℝ)) * ((fun _ : Unit => (1 : ℝ)) i * K)) ∧
      (∀ i (z a : ℕ → ℝ), (∀ t, 0 < z t) → (∀ t, 0 ≤ a t) →
        P * z 0 + a 0 ≤ 1 * (fun _ : Unit => (1 : ℝ)) i +
          (1 + (1 / 2 : ℝ)) * ((fun _ : Unit => (1 : ℝ)) i * K) →
        (∀ t, P * z (t + 1) + a (t + 1) ≤
          1 * (fun _ : Unit => (1 : ℝ)) i + (1 + (1 / 2 : ℝ)) * a t) →
        (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ t * (Real.log (z t) - Real.log (zs i)) ≤
          (2 / 3 : ℝ) ^ N / (P * zs i) * ((fun _ : Unit => (1 : ℝ)) i * K - a N)) ∧
        (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ t * (Real.log (z t) - Real.log (zs i))) atTop (𝓝 Lim) →
          Lim ≤ 0))
```

### 265. `formal/StochasticCRRAInfinite.lean:222` — `clearing_preserved_under_limit`

- Verdict: share limit / convergence
- Economy: StochasticCRRAInfinite [clearing]
- Assumptions: named hypotheses: hV, hx, hq, hxl; hypothesis bundles: StochasticFiniteCRRA.Valid

```lean
theorem clearing_preserved_under_limit
    {E : StochasticFiniteCRRA.Economy S I}
    (hV : StochasticFiniteCRRA.Valid E)
    {q : ℕ → ↥(MaximumTheorem.simplex S)} {x : ℕ → S → ℝ}
    {qL : ↥(MaximumTheorem.simplex S)} {xL : S → ℝ}
    (hx : ∀ n : ℕ,
      x n ∈ StochasticFiniteCRRA.aggregateExcessDemand E (q n))
    (hq : Tendsto q atTop (𝓝 qL))
    (hxl : Tendsto x atTop (𝓝 xL)) :
    xL ∈ StochasticFiniteCRRA.aggregateExcessDemand E qL
```

### 266. `formal/StochasticCapstone.lean:739` — `no_complete_stochastic_claim`

- Verdict: long-run share (unsure)
- Economy: StochasticCapstone [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem no_complete_stochastic_claim :
    (∀ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (sd : StochasticContextFromChoices.StochasticDerivedSelection
          (Fin 2) (Fin 1) Unit (Fin 1)) (s : Fin 2),
        (sd.sel s).L = 0 →
        ¬ StochasticContextFromChoices.PathwiseConsistent par b sd)
      ∧ (MarkovStationary.Law ComputeCapitalInvariantLaw.witnessLaw ∧
      InvariantLaws.Stationary
        (ComputeCapitalInvariantLaw.gridKernel
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid)
        ComputeCapitalInvariantLaw.witnessLaw ∧
      (∑ a, ComputeCapitalInvariantLaw.witnessLaw a
          * ComputeCapitalInvariantLaw.witnessPolicy a.1
            (ComputeCapitalInvariantLaw.witnessGrid.point a.2))
        = (∑ a, ComputeCapitalInvariantLaw.witnessLaw a
            * (ComputeTechnologyMarkovShocks.δcS
                ComputeCapitalInvariantLaw.witnessTech a.1
              * ComputeCapitalInvariantLaw.witnessGrid.point a.2))
          - ∑ a, ComputeCapitalInvariantLaw.witnessLaw a
              * ComputeCapitalInvariantLaw.roundingError
                ComputeCapitalInvariantLaw.witnessTech
                ComputeCapitalInvariantLaw.witnessPolicy
                ComputeCapitalInvariantLaw.witnessGrid a ∧
      ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1)
        < ComputeTechnologyMarkovShocks.δcS
            ComputeCapitalInvariantLaw.witnessTech 0
          * ComputeCapitalInvariantLaw.witnessGrid.point 1 ∧
      StochasticComputeCapitalPolicy.stepKc
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1) = 3 / 4 ∧
      StochasticComputeCapitalPolicy.stepKc
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy 0
          (ComputeCapitalInvariantLaw.witnessGrid.point 1)
        < ComputeCapitalInvariantLaw.witnessGrid.point 1 ∧
      ComputeCapitalInvariantLaw.roundingError
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid (0, 0) = -1 / 4 ∧
      ComputeCapitalInvariantLaw.roundingError
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid (0, 1) = 1 / 4 ∧
      ¬ ∀ a : Fin 2 × Fin 2,
        StochasticComputeCapitalPolicy.stepKc
            ComputeCapitalInvariantLaw.witnessTech
            ComputeCapitalInvariantLaw.witnessPolicy a.1
            (ComputeCapitalInvariantLaw.witnessGrid.point a.2)
          = ComputeCapitalInvariantLaw.witnessGrid.point a.2)
      ∧ (∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
        (μ : ℕ → Fin 2 × Fin 1 → ℝ),
        (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
          InvariantLaws.Stationary
            (ComputeCapitalInvariantLaw.gridKernel
              ComputeCapitalInvariantLaw.witnessTech
              ComputeCapitalInvariantLaw.witnessPolicy (grid n))
            (μ n)) ∧
        (∀ n : ℕ, (∑ a, μ n a * (grid n).point a.2) = n) ∧
        ¬ ∃ L : ℝ, Filter.Tendsto
            (fun n => ∑ a, μ n a * (grid n).point a.2)
            Filter.atTop (nhds L))
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ (CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
          ∧ ∀ s : Fin 2,
            CaptureConcentration.herf
                (StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns s)
                  StochasticOwnershipLimit.luckStart) = 5 / 9
              ∧ 1 / 2 < CaptureConcentration.herf
                  (StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart)
              ∧ ∃ i : Fin 2,
                StochasticOwnershipLimit.returnStep
                    (StochasticOwnershipLimit.luckReturns s)
                    StochasticOwnershipLimit.luckStart i = 2 / 3)
      ∧ (∃ (g : ESCBookBudgetDynamics.GateParams)
          (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1))
          (st : ESCBookBudgetDynamics.DatedStocks (Fin 1)),
          ESCBookBudgetDynamics.GateValid g
            ∧ ESCBookBudgetDynamics.recognitionFraction g = 1 / 4
            ∧ st.cash = 0 ∧ st.escrow = 10
            ∧ ∀ D : ℝ, 0 ≤ D →
                (ESCBookBudgetDynamics.stepStocks
                  (ESCBookBudgetDynamics.recognitionFraction g)
                  { q with distributions := D } st).cash < 0)
```

### 267. `formal/StochasticEndogenousEquilibrium.lean:354` — `ownership_equal_returns_frozen`

- Verdict: shares frozen / persist
- Economy: StochasticEndogenousEquilibrium
- Assumptions: named hypotheses: hc, hret

```lean
theorem ownership_equal_returns_frozen
    (E : JoinedEconomy S I κ J P SG G) (s : S) {c : ℝ}
    (hc : 0 < c) (hret : E.returns s = fun _ => c) :
    nextShares E s = E.shares
```

### 268. `formal/StochasticOwnershipLimit.lean:214` — `expected_share_frozen`

- Verdict: shares frozen / persist
- Economy: StochasticOwnershipLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem expected_share_frozen :
    (fun i => (1 / 2 : ℝ)
        * returnStep (luckReturns 0) luckStart i
        + (1 / 2 : ℝ)
          * returnStep (luckReturns 1) luckStart i)
      = luckStart
      ∧ (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 0) luckStart)
        + (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 1) luckStart) = 5 / 9
      ∧ CaptureConcentration.herf luckStart
        < (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 0) luckStart)
        + (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 1) luckStart)
```

### 269. `formal/StochasticOwnershipLimit.lean:243` — `concentration_probability_positive`

- Verdict: concentration / vanishing share
- Economy: StochasticOwnershipLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem concentration_probability_positive :
    (∑ s : Fin 2, (1 / 2 : ℝ)
      * (if 1 / 2 + 1 / 36
            < CaptureConcentration.herf
              (returnStep (luckReturns s) luckStart)
          then 1 else 0)) = 1
      ∧ 0 < ∑ s : Fin 2, (1 / 2 : ℝ)
        * (if 1 / 2 + 1 / 36
              < CaptureConcentration.herf
                (returnStep (luckReturns s) luckStart)
            then 1 else 0)
```

### 270. `formal/StochasticProductiveComputeGE.lean:404` — `boundaries_stochastic`

- Verdict: secondary / bundle (unsure direct)
- Economy: StochasticProductiveComputeGE
- Assumptions: named hypotheses: hK0, hi, hagree, hdiff, hbelow, hhtm, hmove, hxflip, h

```lean
theorem boundaries_stochastic
    (econ : StochasticComputeEconomy S ι J)
    (hα : 0 < econ.ge.α) (hα1 : econ.ge.α < 1) (hβ : 0 < econ.ge.β)
    (hK0 : 0 < econ.ge.K0) (h h' : ℕ → S) {i : ι}
    (hi : econ.ge.H.k0 i = 0) (hℓ : 0 < econ.ge.H.ℓ i) (t : ℕ)
    (hagree : ∀ j < t, h j = h' j)
    (hdiff : econ.ge.tech.A (h t) ≠ econ.ge.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : econ.ge.β * w < (1 - econ.ge.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u)
    (wD D : S → ℝ) (βshare : ℝ) (xflip : ℝ) (hxflip : xflip ≠ 1 / 2) :
    (StochasticOwnerWorkerGE.con econ.ge.tech.A econ.ge.α econ.ge.β
        econ.ge.K0 h econ.ge.H i t
      ≠ StochasticOwnerWorkerGE.con econ.ge.tech.A econ.ge.α econ.ge.β
        econ.ge.K0 h' econ.ge.H i t)
    ∧ (StochasticComputeSolvency.ExpectedSolvent
          (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
        ∧ StochasticComputeSolvency.insolventMass
            (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
          = 1 / 2
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ (StochasticComputeSolvency.LawSolvent
          (fun s : Fin 2 => if s = 0 then 1 else 0)
          (fun s => if s = 0 then 3 else -1)
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ (∃ (d : ComputeDemandMarkovProcess.DemandShock (Fin 2))
          (μ : Fin 2 → ℝ), MarkovStationary.Law μ
          ∧ ComputeDemandMarkovProcess.meanSpend μ 1 d = 1 * 2
          ∧ ∀ s, ComputeDemandMarkovProcess.spend 1 d s ≠ 1 * 2)
    ∧ (∀ s₁ s₂ : S, ∑ i, econ.income i s₁ < ∑ i, econ.income i s₂ →
        ∃ i, econ.income i s₁ + econ.transfer i s₁
          < econ.income i s₂ + econ.transfer i s₂)
    ∧ (∀ s₁ s₂ : S, 0 < βshare → D s₁ < D s₂ →
        wD s₂ - wD s₁ < (wD s₂ + βshare * D s₂) - (wD s₁ + βshare * D s₁))
    ∧ ¬ ∃ L, Filter.Tendsto (fun n => (MarkovShocks.step 1 1)^[n] xflip)
        Filter.atTop (nhds L)
```

### 271. `formal/SubsystemSolutionsNeedNotCompose.lean:256` — `stationary_share_obstruction_concrete`

- Verdict: stationary shares
- Economy: SubsystemSolutionsNeedNotCompose [stationary]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem stationary_share_obstruction_concrete :
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) = 1 / 6 ∧
    (1 / 2 : ℝ) * 1 = 1 / 2 ∧
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)
      ≠ (1 / 2 : ℝ) * 1
```

### 272. `formal/SuppliedMapAuditClosure.lean:147` — `stationary_shares_ordered_by_supplied_kappa`

- Verdict: stationary shares
- Economy: SuppliedMapAuditClosure [stationary]
- Assumptions: named hypotheses: hij

```lean
theorem stationary_shares_ordered_by_supplied_kappa
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i j : I)
    (hij : e.κ i < e.κ j) : xs i < xs j
```

### 273. `formal/SuppliedPrimitiveAudit1028.lean:136` — `stationary_shares_ordered_by_supplied_kappa`

- Verdict: stationary shares
- Economy: SuppliedPrimitiveAudit1028 [stationary]
- Assumptions: named hypotheses: hij

```lean
theorem stationary_shares_ordered_by_supplied_kappa
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i j : I)
    (hij : e.κ i < e.κ j) : xs i < xs j
```

### 274. `formal/TieLimitShares.lean:47` — `share_limit`

- Verdict: share limit / convergence
- Economy: TieLimitShares
- Assumptions: named hypotheses: hl0, hl1, hq, h0, hi

```lean
theorem share_limit (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (i : I)
    (hi : i ∈ S) :
    Tendsto (fun t : ℕ => pathK γ lam (fun _ => kS S q) s0 (t + 1) i) atTop
      (𝓝 (((1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) /
        (1 + γ) / (S.card : ℝ)))
```

### 275. `formal/TieLimitShares.lean:72` — `share_limit_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: TieLimitShares
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_witness :
    Tendsto (fun t : ℕ => pathK 1 0 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
      ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0) atTop (𝓝 (1 / 2))
```

### 276. `formal/TieLimitShares.lean:84` — `share_limit_NEGATIVE`

- Verdict: secondary / bundle (unsure direct)
- Economy: TieLimitShares
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_limit_NEGATIVE :
    ¬ Tendsto (fun t : ℕ => pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
      ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0) atTop (𝓝 (1 / 2))
```

### 277. `formal/UnequalPatienceComputeGE.lean:110` — `share_dynamics`

- Verdict: long-run share (unsure)
- Economy: UnequalPatienceComputeGE [Simplex]
- Assumptions: named hypotheses: hl0, hl1, hx0

```lean
theorem share_dynamics [Nonempty I] {γ lam : ℝ} {β x0 : I → ℝ}
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hβ : ∀ i, 0 < β i) (hx0 : Simplex x0) :
    (∀ t, Simplex (sharePath γ lam β x0 t)) ∧
      (∀ i, 0 < x0 i → ∀ t, 0 < sharePath γ lam β x0 t i) ∧
      (∀ t i, sharePath γ lam β x0 (t + 1) i =
        issue γ lam (saveStep β (sharePath γ lam β x0 t)) i)
```

### 278. `formal/UnequalPatienceComputeGE.lean:134` — `patient_concentration`

- Verdict: concentration / vanishing share
- Economy: UnequalPatienceComputeGE [Simplex]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem patient_concentration [Nonempty I] {γ : ℝ} {β x0 : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    Monotone (fun t => sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Tendsto (fun t => sharePath γ 1 β x0 t j) atTop (𝓝 0)) ∧
      Tendsto (fun t => sharePath γ 1 β x0 t i) atTop (𝓝 1)
```

### 279. `formal/UnequalPatienceComputeGE.lean:410` — `patient_concentration_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: UnequalPatienceComputeGE
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem patient_concentration_witness :
    Monotone (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) (fun _ : Bool => (1 / 2 : ℝ)) t true) ∧
      (∀ j, j ≠ true → Tendsto (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) (fun _ : Bool => (1 / 2 : ℝ)) t j)
        atTop (𝓝 0)) ∧
      Tendsto (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) (fun _ : Bool => (1 / 2 : ℝ)) t true) atTop (𝓝 1)
```

### 280. `formal/UnequalPatienceComputeGE.lean:438` — `patient_concentration_NEGATIVE_dropping_hmax`

- Verdict: secondary / bundle (unsure direct)
- Economy: UnequalPatienceComputeGE [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem patient_concentration_NEGATIVE_dropping_hmax :
    (0 : ℝ) ≤ 0 ∧ (∀ j, 0 < (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) j) ∧ Simplex (fun _ : Bool => (1 / 2 : ℝ)) ∧
      0 < (fun _ : Bool => (1 / 2 : ℝ)) true ∧
      ¬ (∀ j, j ≠ true → (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) j < (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) true) ∧
      ¬ (Monotone (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) (fun _ : Bool => (1 / 2 : ℝ)) t true) ∧
      (∀ j, j ≠ true → Tendsto (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) (fun _ : Bool => (1 / 2 : ℝ)) t j)
        atTop (𝓝 0)) ∧
      Tendsto (fun t => sharePath 0 1 (fun b : Bool => if b then (1 / 4 : ℝ) else 1 / 2) (fun _ : Bool => (1 / 2 : ℝ)) t true) atTop (𝓝 1))
```

### 281. `formal/UnequalPatienceComputeVoting.lean:247` — `concentration_under_retaken_vote`

- Verdict: concentration / vanishing share
- Economy: UnequalPatienceComputeVoting [Simplex]
- Assumptions: named hypotheses: hlo0, hlo1, hx0, hi0, hmax

```lean
theorem concentration_under_retaken_vote [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i) :
    ((∃ T, ∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) →
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i)
        atTop (𝓝 1) ∧
      (∀ j, j ≠ i → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
      ∃ T, (∀ t, T ≤ t →
          RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
        ∀ s t, T ≤ s → s ≤ t →
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) s i ≤
            RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ∧
    (∀ lamBar T, lamBar < 1 →
      (∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t ≤ lamBar) →
      0 < p.γ →
      (∀ t, T ≤ t → ∀ j, (1 - lamBar) * p.γ / (Fintype.card I : ℝ)
          / (1 + p.γ) ≤
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j) ∧
      ∀ j, ¬ Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t j)
      atTop (𝓝 0))
```

### 282. `formal/UnequalPatienceComputeVoting.lean:1134` — `patience_captures_rule`

- Verdict: long-run share (unsure)
- Economy: UnequalPatienceComputeVoting
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem patience_captures_rule :
    ∃ p : PatienceVote (Fin 3), p.γ = 1 ∧ p.lo = 0 ∧
      p.β = ![1, 1, 3] ∧ p.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0 = 0 ∧
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1
        = ![1 / 4, 1 / 4, 1 / 2] ∧
      (∀ t, 1 ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
      (∀ t, 1 ≤ t →
        (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) * p.γ
          = 0) ∧
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t 2)
        atTop (𝓝 1) ∧
      (∀ j, j ≠ 2 → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
      ∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t
        = VotedOwnership.votedRule p.lo
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)
```

### 283. `formal/UnequalPatienceLimit.lean:269` — `limit_no_grant_unique_max`

- Verdict: share limit / convergence
- Economy: UnequalPatienceLimit [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem limit_no_grant_unique_max
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t j) atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) atTop (𝓝 1) ∧
    ∀ j t, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i =
      (par.βi j / par.βi i) ^ t * (x0 j / x0 i)
```

### 284. `formal/UnequalPatienceLimit.lean:301` — `limit_no_grant_tied_max`

- Verdict: share limit / convergence
- Economy: UnequalPatienceLimit [Simplex]
- Assumptions: named hypotheses: hw, hx0, hP

```lean
theorem limit_no_grant_tied_max (γ : ℝ) (hγ : 0 ≤ γ)
    (w x0 : I → ℝ) (hw : ∀ k, 0 < w k)
    (hx0 : VotedOwnership.Simplex x0)
    (hP : 0 < ∑ j ∈ patientSetOfW w, x0 j) (i : I) :
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1 w x0 t i) atTop
      (𝓝 (if i ∈ patientSetOfW w then
        x0 i / ∑ j ∈ patientSetOfW w, x0 j else 0))
```

### 285. `formal/UnequalPatienceLimit.lean:383` — `limit_grant_interior`

- Verdict: share limit / convergence
- Economy: UnequalPatienceLimit [Simplex, Equilibrium]
- Assumptions: named hypotheses: hl0, hl1

```lean
theorem limit_grant_interior
    (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ j, 0 < par.βi j) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam
        (OwnershipShareMap.weightsOf par) ss = ss ∧
      (∀ x0 : I → ℝ, VotedOwnership.Simplex x0 → ∀ i,
        Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath γ lam
            (OwnershipShareMap.weightsOf par) x0 t i)
          atTop (𝓝 (ss i))) ∧
      (∀ ss' : I → ℝ, VotedOwnership.Simplex ss' →
        ConstrainedShares.stepK γ lam
          (OwnershipShareMap.weightsOf par) ss' = ss' →
        ss' = ss) ∧
      (∀ i j, par.βi i < par.βi j → ss i < ss j) ∧
      ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ ss i ∧
        0 < ss i
```

### 286. `formal/UnequalPatienceLimit.lean:481` — `crra_limit`

- Verdict: share limit / convergence
- Economy: UnequalPatienceLimit [Simplex, Equilibrium]
- Assumptions: named hypotheses: hx0, hi0, hmax

```lean
theorem crra_limit (par : ComputeEquilibriumParams I κ J)
    (γ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 < par.σ)
    (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    (∀ j, j ≠ i →
      OwnershipShareMap.weightsCRRA par j <
        OwnershipShareMap.weightsCRRA par i) ∧
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t i) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t j)
      atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t i)
      atTop (𝓝 1) ∧
    (∀ j t, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsCRRA par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsCRRA par) x0 t i =
      ((par.βi j / par.βi i) ^ (1 / par.σ)) ^ t *
        (x0 j / x0 i)) ∧
    (par.σ = 1 → OwnershipShareMap.weightsCRRA par =
      OwnershipShareMap.weightsOf par)
```

### 287. `formal/UnequalPatienceLimit.lean:613` — `endogenous_rule_dichotomy`

- Verdict: long-run share (unsure)
- Economy: UnequalPatienceLimit [Simplex, Equilibrium]
- Assumptions: named hypotheses: hlo0, hlo1, hx0, hi0, hmax

```lean
theorem endogenous_rule_dichotomy
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ : ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    ((∃ T, ∀ t, T ≤ t →
        GovernanceFeedbackAndAmendment.lamUsed c
          (joinedPath par c γ x0 t) = 1) →
      Tendsto (fun t => joinedPath par c γ x0 t i)
        atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => joinedPath par c γ x0 t j)
        atTop (𝓝 0)) ∧
    (∀ lamBar T, lamBar < 1 →
      (∀ t, T ≤ t →
        GovernanceFeedbackAndAmendment.lamUsed c
          (joinedPath par c γ x0 t) ≤ lamBar) →
      0 < γ →
      (∀ t, T ≤ t → ∀ j,
        (1 - lamBar) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
          joinedPath par c γ x0 (t + 1) j) ∧
      ∀ j, ¬ Tendsto (fun t => joinedPath par c γ x0 t j)
        atTop (𝓝 0))
```

### 288. `formal/UnequalPatienceLimit.lean:725` — `limit_not_identified_from_aggregates`

- Verdict: share limit / convergence
- Economy: UnequalPatienceLimit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem limit_not_identified_from_aggregates :
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 0)
      atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) t 0)
      atTop (𝓝 (1 / 3)) ∧
    (∑ j ∈ patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ),
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j) =
      ∑ j ∈ patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ),
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) j ∧
    UnequalPatienceComputeGE.aggPatience
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) =
      UnequalPatienceComputeGE.aggPatience
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∧
    (2 / 3 : ℝ) ≠ 1 / 3
```

### 289. `formal/UnequalPatienceLimit.lean:785` — `unequal_patience_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: UnequalPatienceLimit [Simplex]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem unequal_patience_witness :
    (∀ j, 0 < (OwnershipShareMap.witnessParamsOf 1).βi j) ∧
    (∀ j, j ≠ 1 →
      (OwnershipShareMap.witnessParamsOf 1).βi j <
        (OwnershipShareMap.witnessParamsOf 1).βi 1) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) ∧
    (∀ t, UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 0 /
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1 =
      (3 / 5) ^ t) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 2)
      atTop (𝓝 0) ∧
    ∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK (1 / 4) (1 / 2)
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1)) ss = ss ∧
      ss 0 < ss 1 ∧
      ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i
```

### 290. `formal/UnequalSaveTakeover.lean:56` — `others_vanish`

- Verdict: concentration / vanishing share
- Economy: UnequalSaveTakeover [Simplex]
- Assumptions: named hypotheses: hs0, hi0, hj

```lean
theorem others_vanish (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs0 : Simplex s0) (i0 : I) (hi0 : 0 < s0 i0) (j : I) (hj : κ j < κ i0) :
    Tendsto (fun t => pathK γ 1 (fun _ => κ) s0 t j) atTop (𝓝 0)
```

### 291. `formal/UnequalSaveTakeover.lean:70` — `top_takes_all`

- Verdict: concentration / vanishing share
- Economy: UnequalSaveTakeover [Simplex]
- Assumptions: named hypotheses: hs0, hi0, htop

```lean
theorem top_takes_all (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs0 : Simplex s0) (i0 : I) (hi0 : 0 < s0 i0) (htop : ∀ j, j ≠ i0 → κ j < κ i0) :
    Tendsto (fun t => pathK γ 1 (fun _ => κ) s0 t i0) atTop (𝓝 1)
```

### 292. `formal/UnifiedBoundaryAndFailureAtlas.lean:824` — `cited_concentration_capture`

- Verdict: concentration / vanishing share
- Economy: UnifiedBoundaryAndFailureAtlas
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem cited_concentration_capture :
    (∀ _t : ℕ, DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧ ∀ i : Fin 3, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧ (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
    CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
      = 11 / 25 ∧ (1 / 4 : ℝ)
      < CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
```

### 293. `formal/UniformFiniteHorizonBounds.lean:644` — `regression1276Boundaries`

- Verdict: secondary / bundle (unsure direct)
- Economy: UniformFiniteHorizonBounds
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem regression1276Boundaries :
    ((∀ t : ℕ, Filter.Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        Filter.atTop (nhds 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1| = 1) ∧
    (FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t)) ∧
    ¬ Filter.Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) Filter.atTop (nhds 1) ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 (2 + T)) ∧
    Filter.Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) Filter.atTop (nhds 1) ∧
    (∃ (bud : Unit → ComputeFirmBudgetPath.Budget)
      (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable bud
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < 1) ∧
    (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
      CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25 ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}
```

### 294. `formal/UniversalProductiveOwnership.lean:78` — `equal_issuance_converges`

- Verdict: share limit / convergence
- Economy: UniversalProductiveOwnership
- Assumptions: named hypotheses: hg, hf, hf1

```lean
theorem equal_issuance_converges (n : ℕ) (growth frac start : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1) :
    Tendsto (AutomationOwnership.shareAt growth frac (equalShare n) start)
      atTop (𝓝 (equalShare n))
```

### 295. `formal/UniversalProductiveOwnership.lean:105` — `headline_bridge`

- Verdict: secondary / bundle (unsure direct)
- Economy: UniversalProductiveOwnership [Simplex, Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem headline_bridge :
    ∀ {I : Type*} {κ : Type*} {J : Type*}
  [Fintype I] [DecidableEq I] [Nonempty I] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
  (γ lam : ℝ),
  0 < γ →
    0 ≤ lam →
      lam < 1 →
        (∀ (j : I), 0 < par.βi j) →
          ∃ ss,
            VotedOwnership.Simplex ss ∧
              ConstrainedShares.stepK γ lam (OwnershipShareMap.weightsOf par) ss = ss ∧
                (∀ (x0 : I → ℝ),
                    VotedOwnership.Simplex x0 →
                      ∀ (i : I),
                        Filter.Tendsto
                          (fun t => UnequalPatienceComputeGE.sharePath γ lam (OwnershipShareMap.weightsOf par) x0 t i)
                          Filter.atTop (nhds (ss i))) ∧
                  (∀ (ss' : I → ℝ),
                      VotedOwnership.Simplex ss' →
                        ConstrainedShares.stepK γ lam (OwnershipShareMap.weightsOf par) ss' = ss' → ss' = ss) ∧
                    (∀ (i j : I), par.βi i < par.βi j → ss i < ss j) ∧
                      (∀ (i : I), (1 - lam) * γ / ↑(Fintype.card I) / (1 + γ) ≤ ss i ∧ 0 < ss i) ∧
                        (∀ (i : I),
                            ss i ≤ 1 - (↑(Fintype.card I) - 1) * ((1 - lam) * γ / ↑(Fintype.card I) / (1 + γ))) ∧
                          CaptureConcentration.herf ss ≤
                              1 - (↑(Fintype.card I) - 1) * ((1 - lam) * γ / ↑(Fintype.card I) / (1 + γ)) ∧
                            1 / ↑(Fintype.card I) ≤ CaptureConcentration.herf ss
```

### 296. `formal/VaryingIssueConvergence.lean:96` — `varying_witness_composition`

- Verdict: secondary / bundle (unsure direct)
- Economy: VaryingIssueConvergence
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem varying_witness_composition :
    Filter.Tendsto
        (fun t => ForwardVoting.planPath 1 (fun _ => 1 / 2)
          (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false)
        Filter.atTop (nhds (1 / (Fintype.card Bool : ℝ))) ∧
    (∀ t, |ForwardVoting.planPath 1 (fun _ => 1 / 2)
          (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false -
        1 / (Fintype.card Bool : ℝ)| ≤
      VotedOwnership.rho 1 (1 / 2) ^ t *
        |(fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) false -
          1 / (Fintype.card Bool : ℝ)|)
```

### 297. `formal/VaryingJoint.lean:60` — `equal_patience_converges`

- Verdict: share limit / convergence
- Economy: VaryingJoint [Simplex]
- Assumptions: named hypotheses: hl0, hhi, hhi1, hc, hs0

```lean
theorem equal_patience_converges [Nonempty I] (γ hi : ℝ) (lam : ℕ → ℝ) (c : ℝ) (s0 : I → ℝ)
    (hγ : 0 < γ) (hl0 : ∀ k, 0 ≤ lam k) (hhi : ∀ k, lam k ≤ hi) (hhi1 : hi < 1) (hc : 0 < c)
    (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => jointPathV γ lam (fun _ => c) s0 t i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ)))
```

### 298. `formal/ViabilityTVCStrong1806.lean:775` — `residual_recount_PARTIAL`

- Verdict: long-run share (unsure)
- Economy: ViabilityTVCStrong1806
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem residual_recount_PARTIAL :
    (0 + 2 + 10 = 12) ∧
    ¬ EulerCandidate witnessPar witnessState ∧
    ¬ wage witnessPar 0 witnessState
      = witnessPar.shock 0 * witnessPar.techA ∧
    (∃ B : ℝ, ∀ _t : ℕ, (1 : ℝ) ≤ B) ∧
    ¬ Tendsto (fun t : ℕ => (1 : ℝ) ^ t * 1 / 1) atTop (𝓝 0) ∧
    (¬ ∃ B : ℝ, ∀ t, (2 : ℝ) ^ t ≤ B) ∧
    (∑ _i : Fin 1, CanonicalJointTuple.postIssuanceShares 0 (1 / 2)
      (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) _i) ≠ 1 ∧
    ¬ ∃ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i = 1 - 1 / 8
```

### 299. `formal/VoluntaryComputeRiskPool.lean:128` — `pooling_gain_correlation`

- Verdict: long-run share (unsure)
- Economy: VoluntaryComputeRiskPool
- Assumptions: named hypotheses: hn

```lean
theorem pooling_gain_correlation {n : ℕ} (hn : 0 < n) (σ2 ρ : ℝ)
    (hσ : 0 ≤ σ2) (hρ : ρ ≤ 1) :
    CorrelatedPool.share n σ2 ρ = ρ * σ2 + (1 - ρ) * σ2 / n ∧
    CorrelatedPool.share n σ2 0 = σ2 / n ∧
    CorrelatedPool.share n σ2 1 = σ2 ∧
    ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
    (∀ m : ℕ, n ≤ m → CorrelatedPool.share m σ2 ρ ≤ CorrelatedPool.share n σ2 ρ) ∧
    (∀ k : ℕ, 0 < k → PoolingLimit.pv ρ σ2 k = CorrelatedPool.share k σ2 ρ) ∧
    Tendsto (PoolingLimit.pv ρ σ2) atTop (𝓝 (ρ * σ2))
```

### 300. `formal/VoluntaryComputeRiskPool.lean:400` — `pooling_gain_correlation_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: VoluntaryComputeRiskPool
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem pooling_gain_correlation_witness :
    CorrelatedPool.share 4 8 (1 / 2) = 5 ∧
    (1 / 2 : ℝ) * 8 ≤ CorrelatedPool.share 4 8 (1 / 2) ∧
    Tendsto (PoolingLimit.pv (1 / 2) 8) atTop (𝓝 ((1 / 2 : ℝ) * 8))
```

### 301. `formal/VotedOwnership.lean:163` — `impatient_share_vanishes`

- Verdict: concentration / vanishing share
- Economy: VotedOwnership
- Assumptions: named hypotheses: hR, hW0, hhk

```lean
theorem impatient_share_vanishes (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (hR : 0 < R)
    (hβ : ∀ h, 0 < β h) (hW0 : ∀ h, 0 < W0 h) (h k : I) (hhk : β k < β h) :
    Tendsto (fun t : ℕ => shareOf (fun j => rulePath (β j) R (W0 j) t) k) atTop (𝓝 0)
```

### 302. `formal/VotedOwnership.lean:410` — `share_weighted_frozen`

- Verdict: shares frozen / persist
- Economy: VotedOwnership
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem share_weighted_frozen (γ lo : ℝ) (hγ : 0 ≤ γ) (t : ℕ) : votedPath γ lo id ex t = ex
```

### 303. `formal/WageToOwnershipIncomeTransition.lean:146` — `income_tendsto_ceiling`

- Verdict: share limit / convergence
- Economy: WageToOwnershipIncomeTransition
- Assumptions: named hypotheses: hq0, hq1

```lean
theorem income_tendsto_ceiling (s : IncomeTransition)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1) :
    Filter.Tendsto (fun t => incomeAt s t) Filter.atTop
        (nhds s.ownershipCeiling) ∧
    Filter.Tendsto (fun t => wageAt s t) Filter.atTop (nhds 0)
```

### 304. `formal/WageToOwnershipIncomeTransition.lean:178` — `wage_to_ownership_income_transition`

- Verdict: long-run share (unsure)
- Economy: WageToOwnershipIncomeTransition
- Assumptions: named hypotheses: hq0, hq1, hreplace

```lean
theorem wage_to_ownership_income_transition (s : IncomeTransition)
    (t : ℕ)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1)
    (hreplace : s.initialWage ≤ s.ownershipCeiling) :
    (incomeAt s t =
      s.shrinkFactor ^ t * s.initialWage +
        (1 - s.shrinkFactor ^ t) * s.ownershipCeiling) ∧
    (s.initialWage ≤ incomeAt s t) ∧
    Filter.Tendsto (fun u => incomeAt s u) Filter.atTop
      (nhds s.ownershipCeiling)
```

### 305. `formal/WageToOwnershipIncomeTransition.lean:232` — `headline_bridge`

- Verdict: secondary / bundle (unsure direct)
- Economy: WageToOwnershipIncomeTransition
- Assumptions: named hypotheses: h

```lean
theorem headline_bridge :
    ∀ {H : Type*} [Fintype H] (wsh θ : H → ℝ) (R : ℝ) (h : H),
  Filter.Tendsto (fun lam => AutomationOwnership.income wsh θ R lam h) (nhds 0) (nhds (θ h * R))
```

### 306. `formal/WorkerCapital.lean:131` — `share_frozen`

- Verdict: shares frozen / persist
- Economy: WorkerCapital
- Assumptions: named hypotheses: hK, hlaw

```lean
theorem share_frozen (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) (k0 : ℝ)
    (t : ℕ) : kpath α β Y K k0 t / K t = k0 / K 0
```

### 307. `formal/ZeroCapitalExit.lean:241` — `grant_share_can_vanish`

- Verdict: concentration / vanishing share
- Economy: ZeroCapitalExit [Simplex]
- Assumptions: named hypotheses: hx0, hj, hmax, hij

```lean
theorem grant_share_can_vanish (γi : ℝ) (hγi : 0 ≤ γi)
    (β x0 : I → ℝ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (i j : I)
    (hj : 0 < x0 j) (hmax : ∀ k, k ≠ j → β k < β j)
    (hij : i ≠ j) :
    Tendsto (fun t => UnequalPatienceComputeGE.sharePath γi 1 β x0 t i)
      atTop (𝓝 0)
```

### 308. `formal/ZeroCapitalExit.lean:260` — `floor_exit_limit`

- Verdict: share limit / convergence
- Economy: ZeroCapitalExit [Equilibrium]
- Assumptions: named hypotheses: hl0, hl1, hx0, _hi, hshare, hrent

```lean
theorem floor_exit_limit {κin J P : Type*} [Fintype κin] [Fintype J]
    [DecidableEq J]
    (γi lam : ℝ) (hγi : 0 < γi) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κ x0 : I → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hx0 : ∀ j, 0 ≤ x0 j)
    (i : I) (_hi : x0 i = 0)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κin J)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (L C : ℝ)
    (hshare : s.x i
      = ConstrainedShares.pathK γi lam (fun _ => κ) x0 1 i)
    (hrent : 0 < ComputeAugmentedProduction.rentC par.A par.α par.γ
      s.K L C * s.K)
    (hμ : 0 < par.μ i) :
    (∀ t, (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
        ≤ ConstrainedShares.pathK γi lam (fun _ => κ) x0 (t + 1) i)
      ∧ ¬ Tendsto
          (fun t => ConstrainedShares.pathK γi lam (fun _ => κ) x0 t i)
          atTop (𝓝 0)
      ∧ 0 < EndogenousLabourAndHours.dividendIncome par s L C i
      ∧ (κ i = 0 → ConstrainedShares.stepK γi lam κ x0 i
          = (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi))
```

### 309. `formal/ZeroCapitalExit.lean:543` — `floor_exit_limit_witness`

- Verdict: secondary / bundle (unsure direct)
- Economy: ZeroCapitalExit [Equilibrium]
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem floor_exit_limit_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 2) (Fin 1) (Fin 1))
      (s : DynamicComputeEquilibriumState.DynamicState (Fin 2) Unit),
      (∀ t, (1 - (1 / 2 : ℝ)) * 1 / (Fintype.card (Fin 2) : ℝ)
          / (1 + 1)
        ≤ ConstrainedShares.pathK 1 (1 / 2) (fun _ => fun _ => 0)
          ![0, 1] (t + 1) 0)
      ∧ ¬ Filter.Tendsto
          (fun t => ConstrainedShares.pathK 1 (1 / 2)
            (fun _ => fun _ => 0) ![0, 1] t 0)
          Filter.atTop (𝓝 0)
      ∧ 0 < EndogenousLabourAndHours.dividendIncome par s
          (1 / 4) 1 0
```

### 310. `formal/ZeroCapitalExit.lean:595` — `floor_exit_limit_hl1_necessary`

- Verdict: share limit / convergence
- Economy: ZeroCapitalExit
- Assumptions: none named in binders; conditions, if any, are inside the quoted statement (unsure extraction)

```lean
theorem floor_exit_limit_hl1_necessary :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
    (∀ j, (0 : ℝ) ≤ (fun _ : Fin 2 => (0 : ℝ)) j) ∧
    (∀ j, (0 : ℝ) ≤ (![0, 1] : Fin 2 → ℝ) j) ∧
    (![0, 1] : Fin 2 → ℝ) 0 = 0 ∧
    (∀ t, ConstrainedShares.pathK (1 : ℝ) 1
        (fun _ => fun _ : Fin 2 => (0 : ℝ))
        (![0, 1] : Fin 2 → ℝ) t 0 = 0) ∧
    Filter.Tendsto
        (fun t => ConstrainedShares.pathK (1 : ℝ) 1
          (fun _ => fun _ : Fin 2 => (0 : ℝ))
          (![0, 1] : Fin 2 → ℝ) t 0)
        Filter.atTop (𝓝 0) ∧
    ∀ f : ℝ, 0 < f →
      ¬ ∀ t, f ≤ ConstrainedShares.pathK (1 : ℝ) 1
          (fun _ => fun _ : Fin 2 => (0 : ℝ))
          (![0, 1] : Fin 2 → ℝ) (t + 1) 0
```
