# Uncertainty and failing repair reuse list

Author: Shehzad Ahmed.

This page lists existing theorems only. It makes no claim about use in the complete core.

## Finite event trees and random paths

### `ratio_exists`

File: `formal/CRRATree.lean`. Label: PARTIAL, from `docs/stages/1112_CRRATree.md`.

Exact Lean statement:

```lean
theorem ratio_exists (H : Hyp β γ π Y b) :
    ∃ q : S → ℝ, T β γ π Y q = q ∧ (∀ w, T β γ π Y w = w → w = q) ∧
      ∀ v0, Tendsto (fun n => (T β γ π Y)^[n] v0) atTop (𝓝 q)
```

Assumptions: `H : Hyp β γ π Y b`.

### `bellman_eq`

File: `formal/CRRATreeBellman.lean`. Label: PROVED.

Exact Lean statement:

```lean
theorem bellman_eq (H : Hyp β γ π Y b) (hγ : 0 < γ) {q : S → ℝ}
    (hq : T β γ π Y q = q) (hq0 : ∀ s, 0 ≤ q s) {s : S} (hqs : 0 < q s) {W : ℝ} (hW : 0 < W) :
    0 < q s / (1 + q s) ∧ q s / (1 + q s) < 1 ∧
      u γ ((1 - q s / (1 + q s)) * W) +
        β * ∑ s', π s s' * V γ q s' (ret q Y s s' * (q s / (1 + q s) * W)) = V γ q s W
```

Assumptions: `H : Hyp β γ π Y b`; `hγ : 0 < γ`; `q : S → ℝ`; `hq : T β γ π Y q = q`; `hq0 : ∀ s, 0 ≤ q s`; `s : S`; `hqs : 0 < q s`; `W : ℝ`; `hW : 0 < W`.

### `history_le`

File: `formal/StochasticHistory.lean`. Label: PROVED.

Exact Lean statement:

```lean
theorem history_le (H : Hyp A r f p β Rb) (n : ℕ) :
    ∀ (τ : List Sx → X → Act), (∀ h x, τ h x ∈ A) → ∀ x, JH r f p β n τ x ≤ vstar H x + β ^ n * ‖vstar H‖
```

Assumptions: `H : Hyp A r f p β Rb`; `n : ℕ`.

### `markov_expected_units`

File: `formal/MarkovGrowth.lean`. Label: PROVED, from `docs/stages/449_MarkovGrowth.md`.

Exact Lean statement:

```lean
theorem markov_expected_units {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
    [Inhabited Sh] (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
    (X : Sh → Inputs H J S) (init : GState H J) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (P : Sh → Sh → ℝ) (T : ℕ) (s : Sh) (j : J) :
    ∑ p : Fin T → Sh, mprob P T s p *
        (StochasticGrowth.run rate hg0 hr X init lam hl0 hl1 (ext p) T).N j
      = V P (fun s => 1 + rate s) T s * init.N j
```

Assumptions: `H J S : Type*`; `rate : Sh → ℝ`; `g0 : ℝ`; `hg0 : 0 < g0`; `hr : ∀ s, g0 ≤ rate s`; `X : Sh → Inputs H J S`; `init : GState H J`; `lam : ℝ`; `hl0 : 0 ≤ lam`; `hl1 : lam ≤ 1`; `P : Sh → Sh → ℝ`; `T : ℕ`; `s : Sh`; `j : J`; `[Fintype H]`; `[Fintype J]`; `[Fintype S]`; `[Nonempty H]`; `[Inhabited Sh]`.

## CRRA under risk

### `stochastic_infinite_exists`

File: `formal/StochasticCRRAInfinite.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem stochastic_infinite_exists
    (E : ℕ → StochasticFiniteCRRA.Economy S I)
    (hV : ∀ t : ℕ, StochasticFiniteCRRA.Valid (E t))
    {B : ℝ} (hB : ∀ t : ℕ, (E t).M ≤ B
      ∧ ∀ (i : I) (s : S), (E t).ω i s ≤ B) :
    ∃ eq : InfiniteEquilibrium E,
      (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
        ∧ ∀ (t : ℕ) (s : S),
          |eq.x t s| ≤ 2 * (Fintype.card I : ℝ) * B
```

Assumptions: `E`, `hV`, `B`, and `hB`, with the types in the exact statement above.

### `stochastic_crra_equilibrium_exists`

File: `formal/StochasticFiniteCRRA.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem stochastic_crra_equilibrium_exists {E : Economy S I}
    (hV : Valid E) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ x ∈ aggregateExcessDemand E q,
      (∀ s, x s ≤ 0)
        ∧ ((∀ s, E.qmin < q.1 s) ∨ (∃ s, q.1 s ≤ E.qmin))
```

Assumptions: `E : Economy S I`; `hV : Valid E`.

### `crra_exists_unique`

File: `formal/StateContingentCRRA.lean`. Label: PROVED, from `docs/stages/477_StateContingentCRRA.md`.

Exact Lean statement:

```lean
theorem crra_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {γ S : ℝ} (hγ : 0 < γ) (hS : 0 < S) {pb x : J → ℝ} (hpb : ∀ j, 0 < pb j)
    (hx : ∀ j, 0 < x j) :
    ∃ q, MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q ∧
      ∀ q', MultiJoint θ K (cesDemand S (1 / γ) (weights γ pb x)) q' → q' = q
```

Assumptions: `hθ : ∀ j, 0 < θ j`; `hK : ∀ j, 0 < K j`; `hγ : 0 < γ`; `hS : 0 < S`; `pb x : J → ℝ`; `hpb : ∀ j, 0 < pb j`; `hx : ∀ j, 0 < x j`; `[Nonempty J]`.

## Default and failing repair

### `defaults_all_from`

File: `formal/DefaultFragility.lean`. Label: PARTIAL, principal NEGATIVE.

Exact Lean statement:

```lean
theorem defaults_all_from (c : DebtChain) (k : ℕ)
    (hslack : ∀ j, k ≤ j → slack c j ≤ 0)
    (hk : defaultsAt c k) (n : ℕ) :
    defaultsAt c (k + n)
```

Assumptions: `c : DebtChain`; `k : ℕ`; `hslack : ∀ j, k ≤ j → slack c j ≤ 0`; `hk : defaultsAt c k`; `n : ℕ`.

### `period_ok`

File: `formal/FailureBranch.lean`. Label: PROVED as accounting.

Exact Lean statement:

```lean
theorem period_ok {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {d : H → ℝ} {q r : ℝ} {s : St H} (hs : Ok (spend q (release true (deposit d s)))) :
    Ok (period false c σ d q r s)
```

Assumptions: `c`, `hc`, `σ`, `hσ`, `d`, `q`, `r`, `s`, and `hs`, with the types in the exact statement above.

### `capital_recovery_path`

File: `formal/PostShockComputeRecovery.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem capital_recovery_path (tech : TechShock S) (π : Policy S)
    (h : ℕ → S) (Kc0 Ilo Ihi δlo δhi : ℝ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ δcS tech s ∧ δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi)
    (hK0 : 0 ≤ Kc0) (hbelow : Kc0 ≤ Ilo / δhi) :
    (∀ t, 0 ≤ pathKc tech π h Kc0 t ∧
        pathKc tech π h Kc0 t ≤ Ihi / δlo ∧
        Ilo / δhi - pathKc tech π h Kc0 t
          ≤ (1 - δhi) ^ t * (Ilo / δhi - Kc0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, Ilo / δhi - ε ≤ pathKc tech π h Kc0 t ∧
        pathKc tech π h Kc0 t ≤ Ihi / δlo
```

Assumptions: `tech`, `π`, `h`, `Kc0`, `Ilo`, `Ihi`, `δlo`, `δhi`, `hδlo`, `hδle`, `hδhi`, `hδ`, `hIlo`, `hIhi`, `hI`, `hK0`, and `hbelow`, with the types in the exact statement above.

### `maintenance_raises_nextStock`

File: `formal/MachineMaintenanceAndDepreciation.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem maintenance_raises_nextStock {δ0 m m' I K : ℝ}
    (hδ : 0 < δ0) (hm : 0 ≤ m) (hmm : m < m') (hK : 0 < K) :
    nextStock δ0 m I K < nextStock δ0 m' I K
```

Assumptions: `hδ : 0 < δ0`; `hm : 0 ≤ m`; `hmm : m < m'`; `hK : 0 < K`.

### `headline`

File: `formal/MaintenanceAndReplacementProduction.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem headline (a : MaintenanceLedger)
    (freeCash obligation reserve : ℝ)
    (hlink : maintenanceTotal a =
      EscReplacementAndDistribution.topUp freeCash obligation reserve) :
    maintenanceSlack a ≤ max freeCash 0 - a.maintenanceDue
```

Assumptions: `a : MaintenanceLedger`; `freeCash obligation reserve : ℝ`; `hlink : maintenanceTotal a =
      EscReplacementAndDistribution.topUp freeCash obligation reserve`.

## Insurance and borrowing limits

### `low_states`

File: `formal/RiskTransfer.lean`. Label: PROVED, from `docs/stages/808_RiskTransfer.md`.

Exact Lean statement:

```lean
theorem low_states {α D r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (ht : r ≤ D / α) :
    α * r ≤ min D r
```

Assumptions: `hα : 0 < α`; `hα1 : α ≤ 1`; `hr : 0 ≤ r`; `ht : r ≤ D / α`.

### `pool_funds_floor_iff`

File: `formal/VoluntaryComputeRiskPool.lean`. Label: PARTIAL, from `docs/stages/1198_VoluntaryComputeRiskPool.md`.

Exact Lean statement:

```lean
theorem pool_funds_floor_iff (prem : ι → ℝ) (payout : ι → S → ℝ)
    (reserve F : ℝ) (y : ι → S → ℝ)
    (hpay : ∀ i s, payout i s = max (F - y i s) 0)
    (μ : S → ℝ) (hμnn : ∀ s, 0 ≤ μ s) (s₀ : S) (_hμ0 : 0 < μ s₀)
    (hshort : ∑ i, prem i + reserve < ∑ i, max (F - y i s₀) 0) :
    ((∀ s, ∑ i, payout i s ≤ ∑ i, prem i + reserve) ↔
      ∀ s, ∑ i, max (F - y i s) 0 ≤ ∑ i, prem i + reserve) ∧
    (∀ i s, F ≤ y i s + payout i s) ∧
    μ s₀ ≤ StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i + reserve) - ∑ i, max (F - y i s) 0) ∧
    (∀ P : Pool S ι, (∀ i s, P.payout i s = max (F - y i s) 0) →
      ∀ s, ∑ i, max (F - y i s) 0 ≤ ∑ i, P.prem i + P.reserve)
```

Assumptions: `prem`, `payout`, `reserve`, `F`, `y`, `hpay`, `μ`, `hμnn`, `s₀`, `_hμ0`, and `hshort`, with the types in the exact statement above.

### `constrained_worker_hand_to_mouth`

File: `formal/NoBorrowingComputeEquilibrium.lean`. Label: PARTIAL.

Exact Lean statement:

```lean
theorem constrained_worker_hand_to_mouth (β : ℝ) (R w a c : ℕ → ℝ)
    (hβ : 0 < β) (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t)
    (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * R (t + 1) * w t ≤ w (t + 1)) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log (w t)) ≤ 0
```

Assumptions: `R w a c : ℕ → ℝ`; `hβ : 0 < β`; `hR : ∀ t, 0 < R t`; `hw : ∀ t, 0 < w t`; `ha0 : a 0 = w 0`; `ha : ∀ t, a (t + 1`; `hc : ∀ t, 0 < c t`; `hnb : ∀ t, c t ≤ a t`; `hcond : ∀ t, β * R (t + 1`; `n : ℕ`.

### `hetero_crra_debt_traded`

File: `formal/HeteroCRRADebt.lean`. Label: PARTIAL, from `docs/stages/354_HeteroCRRADebt.md`.

Exact Lean statement:

```lean
theorem hetero_crra_debt_traded {I : Type*} (π Y : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (hY : ∀ s, 0 < Y s) (hvar : ∃ s t, 0 < π s ∧ 0 < π t ∧ Y s < Y t) (qE qB : ℝ)
    (hqB : 0 < qB) (γ : I → ℝ) (u : I → ℝ → ℝ)
    (hu : ∀ i, ∀ c > 0, HasDerivAt (u i) (c ^ (-γ i)) c)
    (θ b : I → ℝ) (hpos : ∀ i s, 0 < θ i * Y s + b i)
    (hopt : ∀ i θ' b', qE * θ' + qB * b' = qE * θ i + qB * b i → (∀ s, 0 < θ' * Y s + b') →
      ∑ s, π s * u i (θ' * Y s + b') ≤ ∑ s, π s * u i (θ i * Y s + b i))
    (hγ : ∃ i j, γ i < γ j) : ∃ i, b i ≠ 0
```

Assumptions: `I`, `π`, `Y`, `hπ`, `hY`, `hvar`, `qE`, `qB`, `hqB`, `γ`, `u`, `hu`, `θ`, `b`, `hpos`, `hopt`, and `hγ`, with the types in the exact statement above.
