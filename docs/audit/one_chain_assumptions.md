# One chain assumptions

Source branch: `claude/project-thread-06h30o` at `01ec4fe`. This is an unfinished draft. This report does not push to that branch.

Author: Shehzad Ahmed.

## Exact Lean statements

Variable context:

```lean
variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
```

### `no_borrowing`

```lean
theorem no_borrowing {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
    (hσ : ∀ i j, E.σ i = E.σ j) (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ)
    (hstart : ∀ j, 0 < E.ℓ j → E.ℓ j * (1 - 1 / gmax E) ≤ E.P.x0 j) (j : I) (t : ℕ) :
    0 ≤ FjL E L j t := by
```

### `one_chain_closes`

```lean
theorem one_chain_closes {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L := by
```

### `one_chain_milestone`

```lean
theorem one_chain_milestone [DecidableEq J] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hY : E.Y = outR E.P) (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L ∧ ∀ t, OneChainAt E u x0 d L t := by
```

## Group counts

- Primitives: 48.
- Conditions on size: 22.
- Supplied, not derived: 12.
- Defines the plan being compared: 0.
- The object the theorem is about: 6.
- Bundle, see its fields below: 6.
- Table rows: 94.

## Assumptions

| Group | Assumption | Lean name | Removed by | Theorems that use it |
| --- | --- | --- | --- | --- |
| Primitives | Household index type is given | I | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Sector index type is given | κ | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute index type is given | J | stays: index type defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | There are finitely many households | Fintype I | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | There are finitely many sectors | Fintype κ | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | There are finitely many compute units | Fintype J | stays: finite index set defines the economy | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Equality of compute indices can be decided | DecidableEq J | stays: equality test defines the milestone statement | one_chain_milestone |
| Bundle, see its fields below | Economy data bundle holds, with fields listed below | E | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Bundle, see its fields below | Canonical primitives bundle holds, with fields listed below | E.P | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Household curvature is given for each household | E.σ | stays: preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Labour share is given for each household | E.ℓ | stays: labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Output function is given | E.Y | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Supplied, not derived | Levy share at every date is supplied as one path | E.lam | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Supplied, not derived | Saving rate cap is supplied | E.shi | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Lower capital bound is given | m | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Upper capital bound is given | M | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Lower saving factor bound is given | ρlo | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Uniform discounted factor bound is given | k | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Levy share upper bound is given | lbar | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Bundle, see its fields below | One chain conditions bundle holds, with fields listed below | H | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Patience is given for each household | E.P.β | stays: preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Productivity is given | E.P.A | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital share is given | E.P.α | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute share is given | E.P.γ | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Depreciation rate is given | E.P.δ | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Labour supply is given | E.P.Lbar | stays: labour endowment | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Starting capital is given | E.P.K0 | stays: starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Starting ownership share is given for each household | E.P.x0 | stays: starting shares | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute price is given for each sector | E.P.q | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute requirement is given for each sector | E.P.a | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute capacity is given for each compute unit | E.P.cap | stays: technology | one_chain_closes; no_borrowing; one_chain_milestone |
| Supplied, not derived | Canonical levy parameter is supplied | E.P.lam | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Supplied, not derived | Retained earnings rate is supplied | E.P.retainedRate | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Supplied, not derived | Floor rate is supplied | E.P.floorRate | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Bundle, see its fields below | Return conditions bundle holds, with fields listed below | OHyp.r | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Bundle, see its fields below | Generic base conditions bundle holds, with fields listed below | RHyp.base | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Bundle, see its fields below | Regular primitives bundle holds, with fields listed below | GBase.reg | stays: bundle only, fields listed below | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Every patience is positive | Regular.β_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Productivity is positive | Regular.A_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital share is positive | Regular.α_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital share is below one | Regular.α_lt_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Depreciation is at most one | Regular.δ_le_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Starting capital is positive | Regular.K0_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Starting ownership shares are positive | Regular.x0_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Starting ownership shares sum to one | Regular.x0_sum | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Labour supply is positive | Regular.Lbar_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute share is positive | Regular.γ_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute share is below one | Regular.γ_lt_one | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Unit compute cost is positive | Regular.unitCost_pos | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Compute capacities are nonnegative | Regular.cap_nonneg | stays: preferences, technology or starting state | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Total compute capacity is positive | Regular.cap_pos | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital income is positive at positive capital | GBase.F_pos | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital income does not fall when capital rises | GBase.F_mono | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Capital income is continuous at positive capital | GBase.F_cont | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Return per unit capital does not rise when capital rises | GBase.ret_anti | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Every household curvature is positive | GBase.σ_pos | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | No household curvature equals one | GBase.σ_ne_one | stays: technology or preferences | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Lower capital edge is positive | GBase.m_pos | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Lower edge is at most starting capital | GBase.m_le | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Starting capital is at most upper edge | GBase.le_M | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Lower saving factor bound is positive | GBase.ρlo_pos | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Every discounted return factor in the band is below one | GBase.hk | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Every saving factor in the band is at least the lower bound | GBase.hρ | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Uniform discount bound is below one | RHyp.k_lt_one | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Every discounted return factor in the band is at most the uniform bound | RHyp.hk | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Output is positive at positive capital | OHyp.Y_pos | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Output does not fall when capital rises | OHyp.Y_mono | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Output is continuous at positive capital | OHyp.Y_cont | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Depreciation is nonnegative | OHyp.δ_nonneg | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Labour shares are nonnegative | OHyp.ℓ_nonneg | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Primitives | Labour shares sum to one | OHyp.ℓ_sum | stays: technology or labour endowments | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Levy share is nonnegative at every date | OHyp.lam_nonneg | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Levy share at every date is at most the levy bound | OHyp.lam_le | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Capital, compute and levy bound shares sum below one | OHyp.levy | votes and levy | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Saving rate cap is at least each household discounted factor root | OHyp.shi_ge | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Saving rate cap is below the least capital income share | OHyp.shi_lt | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Capped saving out of resources at the upper edge does not exceed the upper edge | OHyp.top | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| Conditions on size | Least capped saving out of resources at the lower edge stays above the lower edge | OHyp.bot | capital range | one_chain_closes; no_borrowing; one_chain_milestone |
| The object the theorem is about | Capital path being tested is given | L | stays: object the theorem is about | no_borrowing |
| The object the theorem is about | Capital path starts at starting capital | hEq.1 | stays: equilibrium path definition | no_borrowing |
| The object the theorem is about | Capital path stays in the capital band at every date | hEq.2.1 | stays: equilibrium path definition | no_borrowing |
| The object the theorem is about | Next capital equals the one chain saving rate times resources at every date | hEq.2.2 | stays: equilibrium path definition | no_borrowing |
| Supplied, not derived | Human wealth over capital income is nonnegative and one plus it is at most the bound at every date | hh | single chain | no_borrowing |
| Supplied, not derived | All households share one curvature | hσ | no-borrowing | no_borrowing |
| Supplied, not derived | Every household with labour is most patient | hPL with PatientLabour | no-borrowing | no_borrowing |
| Conditions on size | Each household with labour starts with enough claims | hstart | no-borrowing | no_borrowing |
| The object the theorem is about | Household being tested is given | j | stays: object the theorem is about | no_borrowing |
| The object the theorem is about | Date being tested is given | t | stays: object the theorem is about | no_borrowing |
| Supplied, not derived | Levy budget unit share is supplied | u | votes and levy | one_chain_milestone |
| Primitives | Starting institutional state is given | x0 | stays: starting state | one_chain_milestone |
| Supplied, not derived | Disturbance at every date is supplied as one path | d | uncertainty | one_chain_milestone |
| Supplied, not derived | Output function equals rationed output | hY | single chain | one_chain_milestone |
| Supplied, not derived | Levy share path equals the institutional levy path | hlam | votes and levy | one_chain_milestone |
| Primitives | Starting institution is viable, with evidence, authority, appeal, revision and access | hx0 | stays: starting state | one_chain_milestone |

## Witness OHyp proof

The witness uses `witW` at lines 1416 to 1417 and `witE` at lines 1429 to 1435.
Regularity is proved at lines 1419 to 1424.
Output values are proved at lines 1437 to 1454.
Capital income identification is proved at lines 1456 to 1457.
Output monotonicity is proved at lines 1459 to 1464.

Exact `witE_ohyp` statement and proof, lines 1466 to 1525:

```lean
theorem witE_ohyp {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    OHyp (witE d) (1 / 262144) 256 (1 / 65) (1 / 6) (1 / 8) := by
  have hl : (witE d).lam = fun _ => 1 / 8 := witY_lamI hd
  have hP := witW_regular
  have hαγ : witW.α + witW.γ < 1 := by norm_num [witW, witY]
  obtain ⟨hpos, hmono, hcont, hanti⟩ := resR_props hP hαγ
  have hM : retG (resR witW) 256 = 3 / 2 := by
    unfold retG resR; rw [witW_outR256]; norm_num [witW, witY]
  have hm : retG (resR witW) (1 / 262144) = 1025 / 2 := by
    unfold retG resR; rw [witW_outRm]; norm_num [witW, witY]
  have hβ : ∀ i : Fin 2, 1 / 8 ≤ witW.β i ∧ witW.β i ≤ 1 / 4 := fun i => by
    fin_cases i <;> norm_num [witW]
  have hamin : amin (witE d) = 2 / 3 := by norm_num [amin, witE, witW, witY]
  have hgmax : gmax (witE d) = 3 := by rw [gmax, hamin]; norm_num [witE]
  have hR : RHyp (witE d).P (capI (witE d)) (witE d).σ (1 / 262144) 256 (1 / 65) (1 / 6) := by
    rw [witE_capI]
    refine ⟨⟨hP, hpos, hmono, hcont, hanti, fun _ => by norm_num [witE],
      fun _ => by norm_num [witE], by norm_num, by norm_num [witE, witW, witY],
      by norm_num [witE, witW, witY], by norm_num, fun i R h1 _ => ?_, fun i R h1 h2 => ?_⟩,
      by norm_num, fun i R h1 _ => ?_⟩
    · rw [hM] at h1
      show witW.β i * R ^ (1 - (2 : ℝ)) < 1
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_lt_one (by linarith)]
      linarith [(hβ i).2]
    · rw [hM] at h1
      rw [hm] at h2
      have hRp : 0 < R := by linarith
      unfold rhoR
      show (1 / 65 : ℝ) ≤ (witW.β i * R ^ (1 - (2 : ℝ))) ^ (1 / (2 : ℝ))
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      have h3 : (1 / 4225 : ℝ) ≤ witW.β i * R⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hRp]; nlinarith [(hβ i).1]
      calc (1 / 65 : ℝ) = (1 / 4225) ^ (1 / (2 : ℝ)) := by
            rw [show (1 / 4225 : ℝ) = (1 / 65) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
    · rw [hM] at h1
      show witW.β i * R ^ (1 - (2 : ℝ)) ≤ 1 / 6
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_le_iff₀ (by linarith)]
      nlinarith [(hβ i).2]
  refine ⟨hR, fun hK => outR_pos hP hK, fun hK hKK => witW_outR_mono hK hKK,
    (outY_contOn hP).inf capY_contOn, by norm_num [witE, witW, witY],
    fun j => by fin_cases j <;> norm_num [witE], by simp [witE, Fin.sum_univ_two],
    fun t => by rw [hl]; norm_num, fun t => by rw [hl], by norm_num [witE, witW, witY],
    fun i => ?_, ?_, ?_, ?_⟩
  · show (1 / 6 : ℝ) ^ (1 / (2 : ℝ)) ≤ 1 / 2
    calc (1 / 6 : ℝ) ^ (1 / (2 : ℝ)) ≤ (1 / 4) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  · rw [hamin]; norm_num [witE]
  · show (1 / 2 : ℝ) * ((1 - witW.γ) * outR witW 256 + (1 - witW.δ) * 256) ≤ 256
    rw [witW_outR256]; norm_num [witW, witY]
  · rw [hgmax]
    show (1 / 262144 : ℝ) ≤ 1 / 65 / (1 + 1 / 65) / 3 * ((1 - witW.γ - 1 / 8) * outR witW (1 / 262144)
      + (1 - witW.δ) * (1 / 262144))
    rw [witW_outRm]; norm_num [witW, witY]
```

Proof line map:

| Field or step | Lines |
| --- | --- |
| Levy path is constant | 1468 |
| Regular primitives | 1469 |
| Capital income positivity, monotonicity, continuity and return antitonicity | 1471 |
| Return at upper and lower capital edges | 1472 to 1475 |
| Patience bounds | 1476 to 1477 |
| Least capital income share and human wealth bound | 1478 to 1479 |
| RHyp bundle | 1480 to 1507 |
| GBase fields | 1482 to 1484 |
| GBase discounted factor below one | 1486 to 1490 |
| GBase saving factor lower bound | 1491 to 1502 |
| RHyp uniform discounted factor bound | 1503 to 1507 |
| OHyp fields before the saving cap fields | 1508 to 1512 |
| OHyp.shi_ge | 1513 to 1518 |
| OHyp.shi_lt | 1519 |
| OHyp.top | 1520 to 1521 |
| OHyp.bot | 1522 to 1525 |

Exact `one_chain_witness` statement, lines 1532 to 1543:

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

The witness assumption is `hd`, no disturbance is a cost surge.
Group: Supplied, not derived.
Removed by: uncertainty.
Patient labour is proved at lines 1553 to 1557.
The start condition is proved at lines 1560 to 1561.
The milestone theorem is applied at lines 1562 to 1564.

## Exact bundle definitions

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
