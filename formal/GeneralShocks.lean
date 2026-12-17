/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# General shocks (Stage 1742)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Shocks are general in the base in the history sense:
for an arbitrary finite state space and arbitrary history
`h : ℕ → S`, factor payments exhaust output at every history and
date (`general_shocks_clearing_PARTIAL`, base
`clearing_every_history` exhaustion leg), and the saving share is
state-contingent with the dated formula
`αβ - (1-β)(1-δ) K / Y` at the realised state, regressing to the
constant `αβ` at full depreciation (`general_shocks_share_PARTIAL`,
base `saving_share_state_contingent`). No Markov, i.i.d. or
log-utility restriction is used in either leg; those are the
Stage 1118 special case, not the general claim.

**Kill criterion applied.** The shock process itself -- the
transition law, its stationary distribution, and the identification
of this stochastic tuple with the deterministic/1656 tuple -- is
supplied structure (`StochGE` fields), not derived. Deriving the law
from primitives or identifying tuples would need new supplied
fields; per the kill criterion this stage stops at PARTIAL and does
not conjoin the stochastic legs with the deterministic capstone.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `StochGE` economy: technology `A s`, paths `K L C`, parameters, shock law fields | Supplied |
| Exhaustion at every history/date; state-contingent saving-share formula; `δ = 1` regression | Derived (base legs composed) |
| Shock law derived; ergodicity; stochastic = deterministic tuple identification | Not claimed; PARTIAL residual |

**NEGATIVE.** `ownership_does_not_insure_NEGATIVE` (base
`ownership_does_not_insure_wage_risk`, transported): an assetless
worker's consumption still moves with the realised shock --
general shocks are not insured away by the ownership structure.

**Non-vacuity.** `witness_concrete`: the state-contingent share
formula at `α = β = δ = 1 / 2`, `K / Y = 1 / 3` is `1 / 6`, and at
`δ = 1` it is the constant `αβ = 1 / 4`, by computation.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies both headline legs at the concrete `Fin 1` economy `headlineWitnessEconomy` defined in this file. Strict NEGATIVE is OPEN: dropping the positivity hypotheses does not falsify the clearing identity at the concrete zero-stock variant, where both sides are `0`, and the share leg failure at zero capital rests on division by zero, which does not count. No hollow leg identified in the headline conclusions; the paths and shock objects remain supplied fields of the economy.

**Status: PARTIAL (BRIDGE). History-general clearing/share at
supplied shock structure; law derivation and tuple identification
remain open.**
-/

namespace GeneralShocks

open StochasticWorkerOwnerGEPartialDepreciation

/-- **Headline leg 1 (BRIDGE, PARTIAL).** Factor exhaustion at every
history and date for arbitrary shock histories (base
`clearing_every_history`). -/
theorem general_shocks_clearing_PARTIAL {S ι : Type*} [Fintype S]
    [Fintype ι] (E : StochGE S ι) {θ p : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    ∀ h t,
      ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.K h t
        + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
        + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
      = outPath E h t :=
  fun h t => (clearing_every_history E hθ0 hθ1 hp hK hL hC).1 h t
    |>.2.2.2

/-- **Headline leg 2.** State-contingent saving share at the realised
state, with full-depreciation regression to constant `αβ`
(base `saving_share_state_contingent`). -/
theorem general_shocks_share_PARTIAL {S ι : Type*} [Fintype S]
    [Fintype ι] (E : StochGE S ι) (h : ℕ → S) (t : ℕ)
    (hKt : 0 < E.K h t) :
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      = E.α * E.β - (1 - E.β) * (1 - E.δ) * E.K h t
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 ∧
    (E.δ = 1 →
      (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
            (E.K h t) - (1 - E.δ) * E.K h t)
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        = E.α * E.β) :=
  ⟨(saving_share_state_contingent E h t hKt).1.2.1,
    (saving_share_state_contingent E h t hKt).1.2.2⟩

/-- **NEGATIVE.** Ownership does not insure wage risk: an assetless
worker's consumption differs across histories agreeing before `t`
and differing in the realised shock at `t` (base
`ownership_does_not_insure_wage_risk`, transported). -/
theorem ownership_does_not_insure_NEGATIVE {S ι : Type*} [Fintype S]
    [Fintype ι] (E : StochGE S ι)
    (hα : 0 < E.α) (hα1 : E.α < 1) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h h' : ℕ → S) {i : ι} (hi : E.H.k0 i = 0) (hℓ : 0 < E.H.ℓ i)
    (t : ℕ) (hagree : ∀ j < t, h j = h' j)
    (hdiff : E.tech.A (h t) ≠ E.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : E.β * w < (1 - E.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u) :
    StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h E.H i t
      ≠ StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h' E.H i t :=
  (ownership_does_not_insure_wage_risk E hα hα1 hβ hK0 h h' hi hℓ t
    hagree hdiff hbelow hhtm hmove).1

/-- **Non-vacuity witness.** Share formula at `α = β = δ = 1 / 2`,
`K / Y = 1 / 3` is `1 / 6`; at `δ = 1` it is `αβ = 1 / 4`. -/
theorem witness_concrete :
    (1 / 2 : ℝ) * (1 / 2) - (1 - 1 / 2) * (1 - 1 / 2) * (1 / 3)
        = 1 / 6 ∧
      (1 / 2 : ℝ) * (1 / 2) - (1 - 1 / 2) * (1 - 1) * (1 / 3)
        = 1 / 4 := by
  norm_num


/-- Concrete `Fin 1` shock economy for the strict witness:
unit productivity and demand, `α = β = δ = 1/2`, `γ = 1/4`,
one household with unit labour and capital, and unit capital,
compute, labour and compute-service paths on every history. -/
noncomputable def headlineWitnessEconomy : StochGE (Fin 1) (Fin 1) where
  tech :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      A := fun _ => 1
      hA := fun _ => one_pos
      δw := fun _ => 0
      δr := fun _ => 0
      δo := fun _ => 0
      hδ := fun _ => ⟨le_refl 0, le_refl 0, le_refl 0, by norm_num⟩ }
  demand :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      e := fun _ => 1
      he := fun _ => one_pos }
  α := 1 / 2
  γ := 1 / 4
  β := 1 / 2
  δ := 1 / 2
  δc := 0
  K0 := 1
  H :=
    { ℓ := fun _ => 1
      k0 := fun _ => 1
      ℓ_nonneg := fun _ => by norm_num
      k0_nonneg := fun _ => by norm_num
      has := fun _ => Or.inl one_pos
      ℓ_sum := by simp
      k0_sum := by simp }
  K := fun _ _ => 1
  Kc := fun _ _ => 1
  L := fun _ _ => 1
  C := fun _ _ => 1

/-- **Strict headline witness.** Both headline legs applied at
`headlineWitnessEconomy`: clearing on every history at
`θ = 1/2`, `p = 1`, and the share leg at the constant history
and date `0`. -/
theorem headline_witness :
    (∀ h t,
      ComputeAugmentedProduction.rentC
          (headlineWitnessEconomy.tech.A (h t))
          headlineWitnessEconomy.α headlineWitnessEconomy.γ
          (headlineWitnessEconomy.K h t)
          (headlineWitnessEconomy.L h t)
          (headlineWitnessEconomy.C h t)
          * headlineWitnessEconomy.K h t
        + ComputeAugmentedProduction.wageC
            (headlineWitnessEconomy.tech.A (h t))
            headlineWitnessEconomy.α headlineWitnessEconomy.γ
            (headlineWitnessEconomy.K h t)
            (headlineWitnessEconomy.L h t)
            (headlineWitnessEconomy.C h t)
            * headlineWitnessEconomy.L h t
        + ComputeAugmentedProduction.rC
            (headlineWitnessEconomy.tech.A (h t))
            headlineWitnessEconomy.α headlineWitnessEconomy.γ
            (headlineWitnessEconomy.K h t)
            (headlineWitnessEconomy.L h t)
            (headlineWitnessEconomy.C h t)
            * headlineWitnessEconomy.C h t
      = outPath headlineWitnessEconomy h t) ∧
    ((headlineWitnessEconomy.β
          * StochasticOwnerSaving.wealth headlineWitnessEconomy.δ
              headlineWitnessEconomy.α
              (headlineWitnessEconomy.tech.A ((fun _ => 0) 0))
              (headlineWitnessEconomy.K (fun _ => 0) 0)
          - (1 - headlineWitnessEconomy.δ)
              * headlineWitnessEconomy.K (fun _ => 0) 0)
        / FactorPrices.output
            (headlineWitnessEconomy.tech.A ((fun _ => 0) 0))
            headlineWitnessEconomy.α
            (headlineWitnessEconomy.K (fun _ => 0) 0) 1
      = headlineWitnessEconomy.α * headlineWitnessEconomy.β
          - (1 - headlineWitnessEconomy.β)
              * (1 - headlineWitnessEconomy.δ)
              * headlineWitnessEconomy.K (fun _ => 0) 0
              / FactorPrices.output
                  (headlineWitnessEconomy.tech.A ((fun _ => 0) 0))
                  headlineWitnessEconomy.α
                  (headlineWitnessEconomy.K (fun _ => 0) 0) 1) := by
  refine ⟨?_, ?_⟩
  · exact general_shocks_clearing_PARTIAL (θ := 1 / 2) (p := 1)
      headlineWitnessEconomy
      (by norm_num) (by norm_num) one_pos
      (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => one_pos)
  · exact (general_shocks_share_PARTIAL headlineWitnessEconomy
      (fun _ => 0) 0 one_pos).1

end GeneralShocks

#print axioms GeneralShocks.general_shocks_clearing_PARTIAL
#print axioms GeneralShocks.general_shocks_share_PARTIAL
#print axioms GeneralShocks.ownership_does_not_insure_NEGATIVE
#print axioms GeneralShocks.witness_concrete
#print axioms GeneralShocks.headline_witness
