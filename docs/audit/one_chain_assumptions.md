# One chain assumptions

Source branch: `closure-complete-loop-core` at `9349d15`.

Author: Shehzad Ahmed.

## Exact Lean statements

Variable context:

```lean
variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
```

Context for `household_plan_optimal`:

```lean
variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) {L : ℕ → ℝ}
  (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
  (hB : ∀ t, ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi)
include H hEq hh
```

### `one_chain_closes`

```lean
theorem one_chain_closes {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L := by
```

### `no_borrowing`

```lean
theorem no_borrowing {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
    (hσ : ∀ i j, E.σ i = E.σ j) (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ)
    (hstart : ∀ j, 0 < E.ℓ j → E.ℓ j * (1 - 1 / gmax E) ≤ E.P.x0 j) (j : I) (t : ℕ) :
    0 ≤ FjL E L j t := by
```

### `one_chain_milestone`

```lean
theorem one_chain_milestone [DecidableEq J] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hY : E.Y = outR E.P) (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L ∧ ∀ t, OneChainAt E u x0 d L t := by
```

### `household_plan_optimal`

```lean
theorem household_plan_optimal (j : I) (T : ℕ) (c F : ℕ → ℝ) (hF0 : F 0 = FjL E L j 0)
    (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = RL1 E L t * F t + E.ℓ j * WwL E L t) :
    utilC (E.σ j) (E.P.β j) c T ≤ utilC (E.σ j) (E.P.β j) (cjL E L j) T + tailJ E L j T := by
```

### `crra_plan_optimal`

```lean
theorem crra_plan_optimal {σ β k : ℝ} {R Om y Fs c F : ℕ → ℝ} (H : PathHyp σ β R k)
    (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t)
    (hbs : ∀ t, Om t / z σ β R t + Fs (t + 1) = R t * Fs t + y t)
    (hcap : ∀ t, R t * Fs t ≤ Om t)
    (T : ℕ) (hF0 : F 0 = Fs 0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t) :
    utilC σ β c T ≤ utilC σ β (fun t => Om t / z σ β R t) T
      + β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T := by
```

### `one_chain_witness`

```lean
theorem one_chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    -- the levy share stays at `1/8`, within the bound, at every date
    (∀ t, lamI uW canonicalInstitutionalState d t = 1 / 8) ∧
    -- the household with all the labour meets the start condition
    (witE d).ℓ 1 * (1 - 1 / gmax (witE d)) < (witE d).P.x0 1 ∧
    -- `one_chain_milestone` at this economy
    (∃ L : ℕ → ℝ, IsOneEq (witE d) L (1 / 262144) 256 ∧ OneProps (witE d) L ∧
      ∀ t, OneChainAt (witE d) uW canonicalInstitutionalState d L t) ∧
    -- and an equilibrium where that worker holds strictly positive claims at every date
    ∃ L : ℕ → ℝ, IsOneEq (witE d) L (1 / 262144) 256 ∧ OneProps (witE d) L ∧
      (∀ t, OneChainAt (witE d) uW canonicalInstitutionalState d L t) ∧
      ∀ t, 0 < FjL (witE d) L 1 t := by
```

## Group counts

- Primitives: 54.
- Conditions on size: 24.
- Supplied, not derived: 16.
- Defines the plan being compared: 20.
- The object the theorem is about: 7.
- Bundle, see its fields below: 7.
- Table rows: 128.

## Assumptions

| Group | Assumption | Lean name | Removed by | Theorems that use it |
| --- | --- | --- | --- | --- |
| Primitives | Household index type is given | I | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Sector index type is given | κ | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute index type is given | J | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | There are finitely many households | Fintype I | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | There are finitely many sectors | Fintype κ | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | There are finitely many compute units | Fintype J | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Equality of compute indices can be decided | DecidableEq J | stays: equality test defines the milestone statement | one_chain_milestone |
| Bundle, see its fields below | Economy data bundle holds, with fields listed below | E | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Bundle, see its fields below | Canonical primitives bundle holds, with fields listed below | E.P | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Household curvature is given for each household | E.σ | stays: preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Labour share is given for each household | E.ℓ | stays: labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Output function is given | E.Y | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Supplied, not derived | Levy share at every date is supplied as one path | E.lam | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Supplied, not derived | Saving rate cap is supplied | E.shi | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Lower capital bound is given | m | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Upper capital bound is given | M | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Lower saving factor bound is given | ρlo | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Uniform discounted factor bound is given | k | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Levy share upper bound is given | lbar | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Bundle, see its fields below | One chain conditions bundle holds, with fields listed below | H | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Patience is given for each household | E.P.β | stays: preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Productivity is given | E.P.A | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital share is given | E.P.α | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute share is given | E.P.γ | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Depreciation rate is given | E.P.δ | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Labour supply is given | E.P.Lbar | stays: labour endowment | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Starting capital is given | E.P.K0 | stays: starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Starting ownership share is given for each household | E.P.x0 | stays: starting shares | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute price is given for each sector | E.P.q | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute requirement is given for each sector | E.P.a | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute capacity is given for each compute unit | E.P.cap | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Supplied, not derived | Canonical levy parameter is supplied | E.P.lam | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Supplied, not derived | Retained earnings rate is supplied | E.P.retainedRate | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Supplied, not derived | Floor rate is supplied | E.P.floorRate | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Bundle, see its fields below | Return conditions bundle holds, with fields listed below | OHyp.r | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Bundle, see its fields below | Generic base conditions bundle holds, with fields listed below | RHyp.base | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Bundle, see its fields below | Regular primitives bundle holds, with fields listed below | GBase.reg | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Every patience is positive | Regular.β_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Productivity is positive | Regular.A_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital share is positive | Regular.α_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital share is below one | Regular.α_lt_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Depreciation is at most one | Regular.δ_le_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Starting capital is positive | Regular.K0_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Starting ownership shares are positive | Regular.x0_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Starting ownership shares sum to one | Regular.x0_sum | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Labour supply is positive | Regular.Lbar_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute share is positive | Regular.γ_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute share is below one | Regular.γ_lt_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Unit compute cost is positive | Regular.unitCost_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Compute capacities are nonnegative | Regular.cap_nonneg | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Total compute capacity is positive | Regular.cap_pos | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital income is positive at positive capital | GBase.F_pos | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital income does not fall when capital rises | GBase.F_mono | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Capital income is continuous at positive capital | GBase.F_cont | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Return per unit capital does not rise when capital rises | GBase.ret_anti | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Every household curvature is positive | GBase.σ_pos | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | No household curvature equals one | GBase.σ_ne_one | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Lower capital edge is positive | GBase.m_pos | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Lower edge is at most starting capital | GBase.m_le | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Starting capital is at most upper edge | GBase.le_M | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Lower saving factor bound is positive | GBase.ρlo_pos | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Every discounted return factor in the band is below one | GBase.hk | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Every saving factor in the band is at least the lower bound | GBase.hρ | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Uniform discount bound is below one | RHyp.k_lt_one | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Every discounted return factor in the band is at most the uniform bound | RHyp.hk | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Output is positive at positive capital | OHyp.Y_pos | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Output does not fall when capital rises | OHyp.Y_mono | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Output is continuous at positive capital | OHyp.Y_cont | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Depreciation is nonnegative | OHyp.δ_nonneg | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Labour shares are nonnegative | OHyp.ℓ_nonneg | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Primitives | Labour shares sum to one | OHyp.ℓ_sum | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Levy share is nonnegative at every date | OHyp.lam_nonneg | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Levy share at every date is at most the levy bound | OHyp.lam_le | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Capital, compute and levy bound shares sum below one | OHyp.levy | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Forces every household's saved fraction below capital's share of income | OHyp.shi_ge and OHyp.shi_lt | single chain | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Capped saving out of resources at the upper edge does not exceed the upper edge | OHyp.top | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| Conditions on size | Least capped saving out of resources at the lower edge stays above the lower edge | OHyp.bot | capital range | one_chain_closes; no_borrowing; one_chain_milestone; household_plan_optimal |
| The object the theorem is about | Capital path being tested is given | L | stays: object the theorem is about | no_borrowing; household_plan_optimal |
| The object the theorem is about | Capital path starts at starting capital | hEq.1 | stays: equilibrium path definition | no_borrowing; household_plan_optimal |
| The object the theorem is about | Capital path stays in the capital band at every date | hEq.2.1 | stays: equilibrium path definition | no_borrowing; household_plan_optimal |
| The object the theorem is about | Next capital equals the one chain saving rate times resources at every date | hEq.2.2 | stays: equilibrium path definition | no_borrowing; household_plan_optimal |
| Supplied, not derived | Human wealth over capital income is nonnegative and one plus it is at most the bound at every date | hh | stays: proved, not assumed. one_chain_exists gives it and one_chain_closes applies it | no_borrowing; household_plan_optimal |
| Supplied, not derived | All households share one curvature | hσ | no-borrowing | no_borrowing |
| Supplied, not derived | Every household with labour is most patient | hPL with PatientLabour | no-borrowing | no_borrowing |
| Conditions on size | Each household with labour starts with enough claims | hstart | no-borrowing | no_borrowing |
| The object the theorem is about | Household being tested is given | j | stays: object the theorem is about | no_borrowing |
| The object the theorem is about | Date being tested is given | t | stays: object the theorem is about | no_borrowing |
| Supplied, not derived | Levy budget unit share is supplied | u | votes and levy | one_chain_milestone |
| Primitives | Starting institutional state is given | x0 | stays: starting state | one_chain_milestone |
| Supplied, not derived | Disturbance at every date is supplied as one path | d | uncertainty | one_chain_milestone; one_chain_witness |
| Supplied, not derived | Output function equals rationed output | hY | single chain | one_chain_milestone |
| Supplied, not derived | Levy share path equals the institutional levy path | hlam | votes and levy | one_chain_milestone |
| Primitives | Starting institution is viable, with evidence, authority, appeal, revision and access | hx0 | stays: starting state | one_chain_milestone |
| Conditions on size | Wealth weighted saved fraction stays between the lower saving bound and the saved fraction cap at every date | hB | stays: proved, not assumed. one_chain_exists gives it and one_chain_closes applies it | household_plan_optimal |
| The object the theorem is about | Household whose plan is tested is given | j (household_plan_optimal) | stays: object the theorem is about | household_plan_optimal |
| Defines the plan being compared | Horizon for the rival plan is given | T (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival consumption at every date is given | c (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival claims at every date are given | F (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival plan starts with the same claims as the household plan | hF0 (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival plan can't borrow: claims are never negative | hFn (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival consumption is positive before the horizon | hc (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Defines the plan being compared | Rival consumption and next claims meet the same budget from claims and net wages | hb (household_plan_optimal) | stays: defines the plan being compared | household_plan_optimal |
| Primitives | Household curvature is given | σ (crra_plan_optimal) | stays: preferences | crra_plan_optimal |
| Primitives | Household patience is given | β (crra_plan_optimal) | stays: preferences | crra_plan_optimal |
| Conditions on size | Discounted factor bound is given | k (crra_plan_optimal) | capital range | crra_plan_optimal |
| Supplied, not derived | Return at every date is supplied as one path | R (crra_plan_optimal) | single chain | crra_plan_optimal |
| Defines the plan being compared | Total wealth in the household own plan is given at every date | Om | stays: defines the plan being compared | crra_plan_optimal |
| Supplied, not derived | Income at every date is supplied as one path | y (crra_plan_optimal) | single chain | crra_plan_optimal |
| Defines the plan being compared | Claims in the household own plan are given at every date | Fs | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival consumption at every date is given | c (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival claims at every date are given | F (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Bundle, see its fields below | Return path conditions bundle holds, with fields listed below | H (PathHyp) | stays: bundle only, fields listed below | crra_plan_optimal |
| Primitives | Curvature is positive | PathHyp.σ_pos | stays: preferences | crra_plan_optimal |
| Primitives | Curvature is not one | PathHyp.σ_ne_one | stays: preferences | crra_plan_optimal |
| Primitives | Patience is positive | PathHyp.β_pos | stays: preferences | crra_plan_optimal |
| Supplied, not derived | Return is positive at every date | PathHyp.R_pos | single chain | crra_plan_optimal |
| Conditions on size | Discounted factor bound is below one | PathHyp.k_lt_one | capital range | crra_plan_optimal |
| Conditions on size | Discounted return factor is at most the bound at every date | PathHyp.bound | capital range | crra_plan_optimal |
| Defines the plan being compared | Total wealth in the household own plan is positive at every date | hOm | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Total wealth in the household own plan grows at the saved fraction times the return | hgrow | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Consumption and next claims in the household own plan meet its budget | hbs | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Return times claims in the household own plan is at most total wealth | hcap | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Horizon for the rival plan is given | T (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival plan starts with the same claims as the household own plan | hF0 (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival plan can't borrow: claims are never negative | hFn (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival consumption is positive before the horizon | hc (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Defines the plan being compared | Rival consumption and next claims meet the same budget from claims and income | hb (crra_plan_optimal) | stays: defines the plan being compared | crra_plan_optimal |
| Supplied, not derived | No disturbance is a cost surge at any date | hd | uncertainty | one_chain_witness |

## Witness OHyp proof

Exact `witE_ohyp` statement, lines 1821 to 1822:

```lean
  have hR : RHyp (witE d).P (capI (witE d)) (witE d).σ (1 / 262144) 256 (1 / 65) (1 / 6) := by
    rw [witE_capI]
```

Proof line map:

| Field or step | Lines |
| --- | --- |
| Levy path is constant | 1823 |
| Regular primitives | 1824 |
| Capital income properties | 1826 |
| Return at upper and lower capital edges | 1827 to 1830 |
| Patience bounds | 1831 to 1832 |
| Least capital income share and human wealth bound | 1833 to 1834 |
| RHyp bundle | 1835 to 1862 |
| OHyp fields before the saving cap fields | 1863 to 1867 |
| OHyp.shi_ge | 1868 to 1873 |
| OHyp.shi_lt | 1874 |
| OHyp.top | 1875 to 1876 |
| OHyp.bot | 1877 to 1880 |

## Exact bundle definitions

### `PathHyp`

```lean
structure PathHyp (σ β : ℝ) (R : ℕ → ℝ) (k : ℝ) : Prop where
  σ_pos : 0 < σ
  σ_ne_one : σ ≠ 1
  β_pos : 0 < β
  R_pos : ∀ t, 0 < R t
  k_lt_one : k < 1
  bound : ∀ t, β * R (t + 1) ^ (1 - σ) ≤ k
```

### `IsOneEq`

```lean
/-- **An infinite-horizon equilibrium capital path.** -/
def IsOneEq (m M : ℝ) : Prop :=
  L 0 = E.P.K0 ∧ (∀ t, L t ∈ Icc m M) ∧
  ∀ t, L (t + 1) = BtL E L t / (1 + (1 - BtL E L t) * hI E L (t + 1)) * fL E L t

```

### `Econ`

```lean
/-- **The economy's data.** -/
structure Econ (I κ J : Type*) [Fintype I] [Fintype κ] [Fintype J] where
  P : CanonicalPrimitives I κ J
  σ : I → ℝ
  ℓ : I → ℝ
  Y : ℝ → ℝ
  lam : ℕ → ℝ
  shi : ℝ
```

### `OHyp`

```lean
/-- **The conditions.** -/
structure OHyp (E : Econ I κ J) (m M ρlo k lbar : ℝ) : Prop where
  r : RHyp E.P (capI E) E.σ m M ρlo k
  Y_pos : ∀ {K}, 0 < K → 0 < E.Y K
  Y_mono : ∀ {K K'}, 0 < K → K ≤ K' → E.Y K ≤ E.Y K'
  Y_cont : ContinuousOn E.Y (Ioi 0)
  δ_nonneg : 0 ≤ E.P.δ
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  levy : E.P.α + E.P.γ + lbar < 1
  shi_ge : ∀ i, k ^ (1 / E.σ i) ≤ E.shi
  shi_lt : E.shi < amin E
  top : E.shi * ((1 - E.P.γ) * E.Y M + (1 - E.P.δ) * M) ≤ M
  bot : m ≤ ρlo / (1 + ρlo) / gmax E * ((1 - E.P.γ - lbar) * E.Y m + (1 - E.P.δ) * m)
```

### `RHyp`

```lean
/-- The conditions the infinite-horizon limit uses: no band. -/
structure RHyp (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo k : ℝ) : Prop where
  base : GBase P F σ m M ρlo
  k_lt_one : k < 1
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) ≤ k
```

### `GBase`

```lean
/-- The conditions on primitives used for returns, saving fractions and
continuity (no band). -/
structure GBase (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo : ℝ) : Prop where
  reg : Regular P
  F_pos : ∀ {K}, 0 < K → 0 < F K
  F_mono : ∀ {K K'}, 0 < K → K ≤ K' → F K ≤ F K'
  F_cont : ContinuousOn F (Ioi 0)
  ret_anti : ∀ {K K'}, 0 < K → K ≤ K' → retG F K' ≤ retG F K
  σ_pos : ∀ i, 0 < σ i
  σ_ne_one : ∀ i, σ i ≠ 1
  m_pos : 0 < m
  m_le : m ≤ P.K0
  le_M : P.K0 ≤ M
  ρlo_pos : 0 < ρlo
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) < 1
  hρ : ∀ i R, retG F M ≤ R → R ≤ retG F m → ρlo ≤ rhoR P σ i R
```

### `Regular`

```lean
/-- Standing conditions on the primitives. None is an open gap. -/
structure Regular (P : CanonicalPrimitives I κ J) : Prop where
  β_pos : ∀ i, 0 < P.β i
  A_pos : 0 < P.A
  α_pos : 0 < P.α
  α_lt_one : P.α < 1
  δ_le_one : P.δ ≤ 1
  K0_pos : 0 < P.K0
  x0_pos : ∀ i, 0 < P.x0 i
  x0_sum : (∑ i, P.x0 i) = 1
  Lbar_pos : 0 < P.Lbar
  γ_pos : 0 < P.γ
  γ_lt_one : P.γ < 1
  unitCost_pos : 0 < JointComputeFactorChoice.unitCost P.q P.a
  cap_nonneg : ∀ j, 0 ≤ P.cap j
  cap_pos : 0 < ∑ j, P.cap j
```

### `Primitives`

```lean
structure Primitives (I κ J : Type*) where
  β : I → ℝ
  A : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ
  lam : ℝ
  Lbar : ℝ
  K0 : ℝ
  x0 : I → ℝ
  q : κ → ℝ
  a : κ → ℝ
  cap : J → ℝ
  retainedRate : ℝ
  floorRate : ℝ
```
