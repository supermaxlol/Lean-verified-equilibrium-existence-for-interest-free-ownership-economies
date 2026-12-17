/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Stochastic partial depreciation, general (Stage 1720)

Integrated in v2.34. Base is v2.33 through Stage 1666:
Stage 1118 is Markov/full-depreciation, Stage 1193 is stochastic
partial depreciation. This file composes named published base
theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage.

**Kill criterion applied.** A general stochastic joint fixed point
with `σ ≠ 1`, heterogeneous patience and history-dependent
saving/ownership successors, identified with the deterministic /
Stage 1656 tuple, would require new supplied fields the base does
not carry (the `StochGE` paths, shocks and household population are
already supplied fields). Per the kill criterion those fields are
not introduced and no unidentified tuples are conjoined: every
headline leg lives on the one supplied `StochGE` economy `E` at
general `0 < δ < 1`, and the label is PARTIAL.

**Headline.** `stochastic_partial_depreciation_general_PARTIAL`:
factor payments exhaust output at every history/date, and at the
given history/date the state-contingent saving share equals
`α * β - (1 - β) * (1 - δ) * K / output`, strictly below the
full-depreciation constant `α * β` when `β < 1`. Composes Stage
1193 `clearing_every_history` and `saving_share_state_contingent`
at general `δ`, not only the `δ = 1` regression of Stage 1699.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `StochGE` economy `E` (shocks, parameters incl. `δ`, household population, `K/Kc/L/C` paths), `θ, p`, positivity hypotheses, history `h`, date `t` | Supplied (base structure fields / hypotheses) |
| Factor exhaustion every history/date; general-`δ` share formula and its strict deviation below `α * β` | Derived in-proof from the named Stage 1193 theorems |
| Identification with the deterministic / Stage 1656 tuple; `σ ≠ 1` or heterogeneous-patience stochastic joint fixed point; derivation of the supplied paths | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The constant share `α * β` is false at general
partial depreciation: the share is strictly below it whenever
`β < 1` and `δ < 1`.

**Non-vacuity.** Concrete `α = β = δ = 1 / 2` gives deviation
factor `(1 - β) * (1 - δ) = 1 / 4 > 0`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at concrete `witnessStochGE`, history `fun _ => 0`, date `0`. `full_depreciation_drop_NEGATIVE` sets `δ = 1`, dropping `δ < 1`; the strict-below-`αβ` leg fails with equality instead. No hollow leg; `θ`, `p` occur only in hypotheses.

**Status: PARTIAL (COMPOSE). General-`δ` stochastic legs at one
supplied economy proved; joint fixed point and tuple identification
not claimed.**
-/

namespace StochasticPartialDepreciationGeneral

open StochasticWorkerOwnerGEPartialDepreciation

/-- **Headline (COMPOSE, PARTIAL).** Factor exhaustion at every
history/date and the general-`δ` state-contingent saving share,
strictly below `α * β`, at one supplied stochastic economy. -/
theorem stochastic_partial_depreciation_general_PARTIAL
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) (h : ℕ → S) (t : ℕ) :
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = outPath E h t) ∧
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      = E.α * E.β - (1 - E.β) * (1 - E.δ) * E.K h t
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 ∧
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      < E.α * E.β := by
  have hshare := (saving_share_state_contingent E h t (hK h t)).1.2.1
  have hout : 0 < FactorPrices.output (E.tech.A (h t)) E.α
      (E.K h t) 1 := by
    unfold FactorPrices.output
    have hA := E.tech.hA (h t)
    have hKt := hK h t
    positivity
  refine ⟨fun h t =>
      (clearing_every_history E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2,
    hshare, ?_⟩
  rw [hshare]
  have hdev : 0 < (1 - E.β) * (1 - E.δ) * E.K h t
      / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hδ1)) (hK h t)) hout
  linarith

/-- **NEGATIVE.** Constant share `α * β` fails at general partial
depreciation with `β < 1`. -/
theorem constant_share_false_general_NEGATIVE
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (hK : ∀ h t, 0 < E.K h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) (h : ℕ → S) (t : ℕ) :
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      ≠ E.α * E.β := by
  have hshare := (saving_share_state_contingent E h t (hK h t)).1.2.1
  have hout : 0 < FactorPrices.output (E.tech.A (h t)) E.α
      (E.K h t) 1 := by
    unfold FactorPrices.output
    have hA := E.tech.hA (h t)
    have hKt := hK h t
    positivity
  rw [hshare]
  have hdev : 0 < (1 - E.β) * (1 - E.δ) * E.K h t
      / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hδ1)) (hK h t)) hout
  intro heq
  linarith

/-- **Non-vacuity witness.** Concrete partial-depreciation
parameters with positive deviation factor. -/
theorem witness_concrete :
    ∃ α β δ : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      0 < δ ∧ δ < 1 ∧ (1 - β) * (1 - δ) = 1 / 4 := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete stochastic economy for the strict witness: one
shock state, one household type, unit stocks, `α = β = δ = 1/2`,
`γ = δc = 1/4`. -/
noncomputable def witnessStochGE : StochGE (Fin 1) (Fin 1) where
  tech :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      A := fun _ => 1
      hA := fun _ => by norm_num
      δw := fun _ => 1 / 4
      δr := fun _ => 0
      δo := fun _ => 0
      hδ := fun _ => by norm_num }
  demand :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      e := fun _ => 1
      he := fun _ => by norm_num }
  α := 1 / 2
  γ := 1 / 4
  β := 1 / 2
  δ := 1 / 2
  δc := 1 / 4
  K0 := 1
  H :=
    { ℓ := fun _ => 1
      k0 := fun _ => 1
      ℓ_nonneg := fun _ => by norm_num
      k0_nonneg := fun _ => by norm_num
      has := fun _ => Or.inl (by norm_num)
      ℓ_sum := by simp
      k0_sum := by simp }
  K := fun _ _ => 1
  Kc := fun _ _ => 1
  L := fun _ _ => 1
  C := fun _ _ => 1

/-- **Strict witness.** The headline at `witnessStochGE`,
history `fun _ => 0`, date `0`, `θ = 1/2`, `p = 1`. -/
theorem headline_witness :
    (∀ h t,
        ComputeAugmentedProduction.rentC
            (witnessStochGE.tech.A (h t)) witnessStochGE.α
            witnessStochGE.γ (witnessStochGE.K h t)
            (witnessStochGE.L h t) (witnessStochGE.C h t)
          * witnessStochGE.K h t
        + ComputeAugmentedProduction.wageC
            (witnessStochGE.tech.A (h t)) witnessStochGE.α
            witnessStochGE.γ (witnessStochGE.K h t)
            (witnessStochGE.L h t) (witnessStochGE.C h t)
          * witnessStochGE.L h t
        + ComputeAugmentedProduction.rC
            (witnessStochGE.tech.A (h t)) witnessStochGE.α
            witnessStochGE.γ (witnessStochGE.K h t)
            (witnessStochGE.L h t) (witnessStochGE.C h t)
          * witnessStochGE.C h t
        = outPath witnessStochGE h t) ∧
    (witnessStochGE.β * StochasticOwnerSaving.wealth
          witnessStochGE.δ witnessStochGE.α
          (witnessStochGE.tech.A ((fun _ : ℕ => (0 : Fin 1)) 0))
          (witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0)
        - (1 - witnessStochGE.δ)
          * witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0)
      / FactorPrices.output
          (witnessStochGE.tech.A ((fun _ : ℕ => (0 : Fin 1)) 0))
          witnessStochGE.α
          (witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0) 1
      = witnessStochGE.α * witnessStochGE.β
        - (1 - witnessStochGE.β) * (1 - witnessStochGE.δ)
          * witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0
          / FactorPrices.output
              (witnessStochGE.tech.A
                ((fun _ : ℕ => (0 : Fin 1)) 0))
              witnessStochGE.α
              (witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0) 1 ∧
    (witnessStochGE.β * StochasticOwnerSaving.wealth
          witnessStochGE.δ witnessStochGE.α
          (witnessStochGE.tech.A ((fun _ : ℕ => (0 : Fin 1)) 0))
          (witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0)
        - (1 - witnessStochGE.δ)
          * witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0)
      / FactorPrices.output
          (witnessStochGE.tech.A ((fun _ : ℕ => (0 : Fin 1)) 0))
          witnessStochGE.α
          (witnessStochGE.K (fun _ : ℕ => (0 : Fin 1)) 0) 1
      < witnessStochGE.α * witnessStochGE.β :=
  stochastic_partial_depreciation_general_PARTIAL witnessStochGE
    (θ := 1 / 2) (p := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ => by norm_num [witnessStochGE])
    (fun _ _ => by norm_num [witnessStochGE])
    (fun _ _ => by norm_num [witnessStochGE])
    (by norm_num [witnessStochGE])
    (by norm_num [witnessStochGE]) (fun _ => 0) 0

/-- **Strict NEGATIVE.** Depreciation hypothesis `δ < 1`
dropped at `δ = 1` in the same economy: the saving share
equals `α * β`, so the strict-below leg is false. -/
theorem full_depreciation_drop_NEGATIVE :
    ¬ ({ witnessStochGE with δ := 1 }.δ < 1) ∧
      ¬ (({ witnessStochGE with δ := 1 }.β
            * StochasticOwnerSaving.wealth
              { witnessStochGE with δ := 1 }.δ
              { witnessStochGE with δ := 1 }.α
              ({ witnessStochGE with δ := 1 }.tech.A
                ((fun _ : ℕ => (0 : Fin 1)) 0))
              ({ witnessStochGE with δ := 1 }.K
                (fun _ : ℕ => (0 : Fin 1)) 0)
            - (1 - { witnessStochGE with δ := 1 }.δ)
              * { witnessStochGE with δ := 1 }.K
                (fun _ : ℕ => (0 : Fin 1)) 0)
          / FactorPrices.output
              ({ witnessStochGE with δ := 1 }.tech.A
                ((fun _ : ℕ => (0 : Fin 1)) 0))
              { witnessStochGE with δ := 1 }.α
              ({ witnessStochGE with δ := 1 }.K
                (fun _ : ℕ => (0 : Fin 1)) 0) 1
        < { witnessStochGE with δ := 1 }.α
          * { witnessStochGE with δ := 1 }.β) := by
  have hshare := (saving_share_state_contingent
    { witnessStochGE with δ := 1 } (fun _ => 0) 0
    (by norm_num [witnessStochGE])).1.2.1
  refine ⟨by norm_num [witnessStochGE], ?_⟩
  rw [hshare]
  norm_num [witnessStochGE]


end StochasticPartialDepreciationGeneral

#print axioms
  StochasticPartialDepreciationGeneral.stochastic_partial_depreciation_general_PARTIAL
#print axioms
  StochasticPartialDepreciationGeneral.constant_share_false_general_NEGATIVE
#print axioms StochasticPartialDepreciationGeneral.witness_concrete
#print axioms StochasticPartialDepreciationGeneral.witnessStochGE
#print axioms StochasticPartialDepreciationGeneral.headline_witness
#print axioms StochasticPartialDepreciationGeneral.full_depreciation_drop_NEGATIVE
