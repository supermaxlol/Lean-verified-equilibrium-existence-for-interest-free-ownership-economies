# Patient workers who save: the joint fixed point (reversal 5, second part)

Module: `CompleteLoopHouseholds.lean`. Label: **PROVED** when labour sits with the most patient
households; the mixed constrained case is not built. Author: Shehzad Ahmed.

Households have patience `β_j`, labour share `ℓ_j` and starting claims `x0_j K0`. They are log
savers who value their future net wages (human wealth). Human wealth depends on the capital path,
which depends on everyone's saving: a joint fixed point.

| Result | Content |
| --- | --- |
| `humanWealth_fixed_point` | Gate D for this economy: the value of the capital path solves `s = ∑ (g x0_j K0 + ℓ_j ω s)/den_j` uniquely. |
| `household_optimal` | Each household's plan beats every no-borrowing plan up to `β^T/(1-β)` at every horizon. |
| `patient_labour_no_borrowing` | If every household with labour is a most patient household, claims are never negative. |
| `households_close` | Capital from `K0`, positive, at most `K0`; claims clear; budgets; saving equals investment; goods balance with the levy; price clears; institution in K_I; consumption positive; optimality; no borrowing under `PatientLabour`. |
| `household_witness` | Worker with patience `9/10` and all the labour: claims rise from 1000 to `40500/19`. |
| `fails_without_patient_labour` | Patiences swapped: the worker borrows (claims `-3650` at date 1). |

## Assumptions

### `humanWealth_fixed_point`

#### Primitives

- The index set has the stated finite or nonempty structure [[Nonempty H]].

#### group unsure

- The household regularity and levy conditions hold [h].

### `household_optimal`

#### Primitives

- The index set has the stated finite or nonempty structure [[Nonempty H]].
- The condition `H` holds [j].
- The value `T` is given [T].
- The value `c F` is given [c F].

#### Supplied, not derived

- The condition `F 0 = Fh P ℓ u s0 j 0` holds [hF0].
- The condition `at every date, 0 ≤ F t` holds [hFn].
- The condition `at every date, t < T → 0 < c t` holds [hc].
- The condition `at every date, t < T → c t + F (t + 1) = growth P * F t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t)` holds [hb].

#### group unsure

- The household regularity and levy conditions hold [h].

### `households_close`

#### Primitives

- The index set has the stated finite or nonempty structure [[Nonempty H]].
- The starting institution is viable [hs0].

#### Conditions on size

- The condition `for every household, growth P * P.β j ≤ 1` holds [hgb].
- The condition `FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j` holds [hCap].

#### group unsure

- The household regularity and levy conditions hold [h].

### Bundled fields

#### `HReg`

##### Primitives

- Regular primitives hold, expanded under Regular [HReg.reg].
- Every patience is below one [HReg.β_lt_one].
- Labour shares are nonnegative [HReg.ℓ_nonneg].
- Labour shares sum to one [HReg.ℓ_sum].

##### Conditions on size

- Levy share fits below wage share [HReg.levy].
