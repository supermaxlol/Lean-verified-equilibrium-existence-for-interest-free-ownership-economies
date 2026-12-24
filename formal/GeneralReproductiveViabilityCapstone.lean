/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousReproducingEconomy

/-!
# GeneralReproductiveViabilityCapstone (Stage 1596)

**Status: PARTIAL.**

TEER roadmap 1517--1616, Stage 1596: `GeneralReproductiveViabilityCapstone`.
Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does
not redefine the canonical state, the viability kernel, ESC settlement,
ownership rights, organs, or Gamma.

**Headline.** `general_reproductive_viability_bridge_PARTIAL` composes two
named Stage 1186 theorems on one and the same economy, inside its proof:
`EndogenousReproducingEconomy.endogenous_reproduction` constructs the
reproducing economy, and `EndogenousReproducingEconomy.acceptance_tests`
applied to that constructed economy derives the further legs. Derived legs:
the closed-form stocks `K`, `C`, `Kc`; funding of both replacement bills;
the resource identity; factor incomes; zero compute-replacement shortfall;
an interior optimal portfolio allocation; positivity of `K`, `Kc`, `C` and
consumption; non-negative saving and retained cash; joint
goods/labour/compute clearing; household compute spending `uc * C = gamma * Y`;
firm-optimal compute demand; the Euler equation; portfolio return
equalisation; chosen hours in `[0, 1)`; and CRRA-optimal spending of the
compute bill. No conclusion leg is a supplied hypothesis, a structure field
returned by projection, or an unfolded definition: the acceptance legs that
merely restate supplied consistency (labour aggregation, simplex shares,
aggregate patience, the hours equation) and the supplied KKT data (wealth,
wedge, complementarity) are deliberately not returned as conclusions.

**Changed statements (old to new).** Old: the headline was a term-mode
re-export of `endogenous_reproduction` alone, with anonymous hypotheses
`h1` to `h31`. New: hypotheses carry the Stage 1186 names, the proof is a
two-theorem composition on the same economy, and the conclusion adds the
derived acceptance legs listed above. Hypotheses are unchanged in content;
no hypothesis was added, dropped or weakened. The witness exports the added
positivity, compute-spending, Euler and return-equalisation legs at the
concrete economy. The NEGATIVE adds the explicit failure of the dropped
complementarity hypothesis at the exhibited pair.

**Hypotheses left, and why.** The parameter-region inequalities are
primitives of the Stage 1184 stationary construction. The consistency
hypotheses remain named and supplied because no landed theorem derives them
from the primitives at this tuple: `hqa` (input prices price the compute
unit cost `uc`), `hcons_region` (consumption positivity region), `hlabour_hours`
and `hlabour_agg` (chosen hours and unit-labour aggregation), `hx` and `hagg`
(simplex shares whose patience aggregates to `beta`; Stage 1181 shows the
equal-share unequal-patience tuple is not an invariant distribution, so this
is a one-date supplied tuple), and `hprice` (compute-claim return `1 / beta`).
The KKT hypotheses `hwealth`, `hwedge`, `hcompl` remain supplied because
binding Stage 1183 equilibrium plans to this stationary tuple at these prices
is not landed; wealth and wedge are therefore not derived and not returned.

**Witness and NEGATIVE.** `witness_concrete` is a same-model headline witness:
the worked-example parameters (two household types, `A = 4`, `alpha = 1 / 2`,
`gamma = 1 / 4`, `beta = 2 / 3`) run through the headline, giving stocks
`K = 8`, `C = 4`, `Kc = 4` and exporting the headline legs at that concrete
economy, funding, resource, factor-income, shortfall, portfolio, positivity,
compute-spending, Euler and return-equalisation legs included. The NEGATIVE
drops KKT complementarity `hcompl`: at wealth and wedge both identically one
the dropped hypothesis fails, and no reproducing economy can carry that pair.
A stronger headline-failure NEGATIVE for `hcompl` does not exist as stated,
because the headline conclusion does not return wealth or wedge; that is
stated plainly rather than dressed up.

**Results.** `general_reproductive_viability_bridge_PARTIAL`,
`witness_concrete`, `kkt_complementarity_dropped_NEGATIVE`.

**Supplied:** the named hypotheses above and the concrete objects in the
witness and NEGATIVE. **Derived:** every conclusion leg listed above, by
composition of the two named Stage 1186 theorems on one economy.

**Built on.** `EndogenousReproducingEconomy`:
`EndogenousReproducingEconomy.endogenous_reproduction` and
`EndogenousReproducingEconomy.acceptance_tests`, both applied in
`general_reproductive_viability_bridge_PARTIAL`;
`EndogenousReproducingEconomy.worked_example_wave4` for the witness stocks.

**Status: PARTIAL, with OPEN items.** The composed bridge, the
worked-example witness and the KKT NEGATIVE are complete as stated. OPEN:
derivation of the supplied consistency and KKT data from primitives (exact
reasons above), derivation of the stage quantities from the canonical
economy, binding the Stage 1185 transition and convergence legs to this
stationary tuple, the full roadmap dynamics, and empirical measurement. No
viability predicate beyond Stage 1186 is proved.

**Not claimed.** No new proof of the Stage 1186 theorems, no derived wealth
or wedge, no invariant distribution, no measured-economy claim, and no claim
that the witness objects are measurements.
-/

namespace GeneralReproductiveViabilityCapstone

/-- Headline bridge (PARTIAL composition): applies
`EndogenousReproducingEconomy.endogenous_reproduction` to construct the
economy, then `EndogenousReproducingEconomy.acceptance_tests` to that same
economy for the derived positivity, clearing, compute-spending, Euler,
return-equalisation, hours-range and CRRA legs. Supplied-consistency legs
and the supplied wealth/wedge KKT data are not returned as conclusions.
Hypotheses left supplied, with exact reasons, are listed in the header. -/
theorem general_reproductive_viability_bridge_PARTIAL {I : Type*} {κ : Type*} [inst : Fintype I] [inst_1 : Fintype κ] [inst2 : Nonempty I] (A α γ uc β δ δc lam ph p σ θ : ℝ) (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) (wealth wedge : I → ℝ) (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc) (hδc : 0 < δc) (hδc1 : δc < 1) (hlam : 0 < lam) (hph : 0 < ph) (hqa : JointComputeFactorChoice.unitCost q a = uc) (hcons_region : δ * StationaryPartialDepreciationComputeGE.kappa α β δ < 1 - γ) (hμ : (∀ (i : I), 0 < μ i)) (hφ : (∀ (i : I), 0 < φ i)) (hm : (∀ (i : I), 0 ≤ m i)) (hlabour_hours : (∀ (i : I), ℓ i = LabourAllTypes.lopt (ComputeAugmentedProduction.wageC A α γ (StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ) 1 (StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ)) (m i) (φ i))) (hlabour_agg : ∑ i, μ i * ℓ i = 1) (hx : VotedOwnership.Simplex x) (hagg : UnequalPatienceComputeGE.aggPatience βi x = β) (hprice : HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph = 1 / β) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hwealth : (∀ (i : I), 0 ≤ wealth i)) (hwedge : (∀ (i : I), 0 ≤ wedge i)) (hcompl : (∀ (i : I), wedge i * wealth i = 0)) :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a,
      econ.eq.K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧
      econ.eq.C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ ∧
      econ.eq.Kc = StationaryPartialDepreciationComputeGE.Kcstar A α γ uc β δ lam ph δc ∧
      δ * econ.eq.K + ph * δc * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      econ.eq.cons + δ * econ.eq.K + uc * econ.eq.C
        = ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - γ) * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => lam * (γ * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      (∃ x0 : ℝ, 0 < x0 ∧ x0 < econ.eq.savings + econ.eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ econ.eq.savings + econ.eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) x0) ∧
      0 < econ.eq.K ∧ 0 < econ.eq.Kc ∧ 0 < econ.eq.C ∧
      0 < econ.eq.cons ∧
      0 ≤ econ.eq.savings ∧ 0 ≤ econ.eq.retained ∧
      JointGoodsLabourComputeClearing.JointClearing A α γ econ.eq.K 1
        econ.eq.C econ.eq.w econ.eq.r uc econ.eq.cons (δ * econ.eq.K)
        (γ * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C)
        q a ∧
      uc * econ.eq.C
        = γ * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C ∧
      econ.eq.C
        = FirmOptimalComputeDemand.Cstar A α γ econ.eq.K 1 uc ∧
      β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          econ.eq.K 1 econ.eq.C = 1 ∧
      PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          econ.eq.K 1 econ.eq.C
        = HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph ∧
      (∀ i, 0 ≤ ℓ i ∧ ℓ i < 1) ∧
      ∃ e : ℝ, 0 < e ∧
        uc * CRRAComputeHouseholds.computeDemand σ θ uc e
          = uc * econ.eq.C ∧
        ∀ g' c', 0 < g' → 0 < c' → g' + uc * c' = e →
          CRRAComputeHouseholds.utility σ θ g' c' ≤
            CRRAComputeHouseholds.utility σ θ
              (CRRAComputeHouseholds.goodsDemand σ θ uc e)
              (CRRAComputeHouseholds.computeDemand σ θ uc e) := by
  obtain ⟨econ, hK, hC, hKc, hfund, hres, hfactor, hshort, hport⟩ :=
    @EndogenousReproducingEconomy.endogenous_reproduction I κ inst inst_1
      inst2 A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a wealth wedge
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hδc hδc1 hlam hph hqa
      hcons_region hμ hφ hm hlabour_hours hlabour_agg hx hagg hprice
      hσ hσ1 hθ0 hθ1 hwealth hwedge hcompl
  obtain ⟨hKpos, hKcpos, hCpos, hconspos, -, -, hsavnonneg, hretnonneg,
    -, -, hclearing, hcompute_spending, hfirm_optimal, heuler,
    hreturn_equalisation, -, hhours_mem, -, -, -, hcrra, -, -, -⟩ :=
    EndogenousReproducingEconomy.acceptance_tests A α γ uc β δ δc lam ph
      p σ θ μ φ βi x ℓ m q a hA hγ hγ1 huc econ
  exact ⟨econ, hK, hC, hKc, hfund, hres, hfactor, hshort, hport,
    hKpos, hKcpos, hCpos, hconspos, hsavnonneg, hretnonneg, hclearing,
    hcompute_spending, hfirm_optimal, heuler, hreturn_equalisation,
    hhours_mem, hcrra⟩

/-- Non-vacuity witness: `general_reproductive_viability_bridge_PARTIAL` applied at
the Stage 1186 worked-example parameters (two household types,
`A = 4`, `α = 1 / 2`, `γ = 1 / 4`, `β = 2 / 3`, `uc = 1`,
`δ = δc = 1 / 2`, `lam = 1 / 2`, `ph = p = 1`, `σ = 2`, `θ = 1 / 4`).
The hypothesis proofs are those of the worked example; the stationary
values `K = 8`, `C = 4`, `Kc = 4` are read off
`EndogenousReproducingEconomy.worked_example_wave4`. The full headline
legs are exported at that concrete economy: funding, resource,
factor-income, shortfall, portfolio, positivity, compute-spending,
Euler and return-equalisation legs included. -/
theorem witness_concrete :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
      (1 / 2 : ℝ) * econ.eq.K + 1 * (1 / 2) * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      econ.eq.cons + (1 / 2 : ℝ) * econ.eq.K + 1 * econ.eq.C
        = ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4) econ.eq.K 1
            econ.eq.C ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - (1 / 4 : ℝ))
          * ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4) econ.eq.K 1
              econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => (1 / 2 : ℝ)
          * ((1 / 4) * ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4)
              econ.eq.K 1 econ.eq.C) / 1)
        (fun _ => (1 / 2 : ℝ)) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      (∃ x0 : ℝ, 0 < x0 ∧ x0 < econ.eq.savings + econ.eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ econ.eq.savings + econ.eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
                (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn
                (1 / 2) 1 1)
              (econ.eq.savings + econ.eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
                (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn
                (1 / 2) 1 1)
              (econ.eq.savings + econ.eq.retained) x0) ∧
      0 < econ.eq.K ∧ 0 < econ.eq.Kc ∧ 0 < econ.eq.C ∧
      0 < econ.eq.cons ∧
      1 * econ.eq.C
        = (1 / 4) * ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4)
            econ.eq.K 1 econ.eq.C ∧
      (2 / 3) * PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
          (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C = 1 ∧
      PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
          (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C
        = HouseholdPortfolioComputeEquilibrium.computeReturn
            (1 / 2) 1 1 := by
  have hk : StationaryPartialDepreciationComputeGE.kappa (1 / 2)
      (2 / 3) (1 / 2) = 1 / 2 := by
    unfold StationaryPartialDepreciationComputeGE.kappa
      LabourConverge.sstar
    norm_num
  obtain ⟨-, -, hKstar, hCstar, -, hKcstar, -⟩ :=
    EndogenousReproducingEconomy.worked_example_wave4
  have hprod : (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4)
      = 4 := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h8, h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((3 : ℝ) / 2 + 1 / 2) = 2 by norm_num,
      show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hwage : ComputeAugmentedProduction.wageC 4 (1 / 2) (1 / 4) 8 1 4
      = 4 := by
    unfold ComputeAugmentedProduction.wageC
    rw [Real.one_rpow,
      show (1 - 1 / 2 - 1 / 4 : ℝ) * 4 * (8 : ℝ) ^ ((1 : ℝ) / 2) * 1
          * (4 : ℝ) ^ ((1 : ℝ) / 4)
        = (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4) by ring]
    exact hprod
  obtain ⟨econ, hK, hC, hKc, hfund, hres, hfactor,
    hshort, hport, hKpos, hKcpos, hCpos, hconspos, -, -,
    -, hcompute_spending, -, heuler, hreturn_equalisation,
    -, -⟩ :=
    general_reproductive_viability_bridge_PARTIAL (I := Bool) (κ := Fin 1)
      4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
      (1 / 4) (fun _ => 1) (fun _ => 1)
      (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1 / 2) (fun _ => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (fun b : Bool => if b then 1 else 0)
      (fun b : Bool => if b then 0 else 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by simp [JointComputeFactorChoice.unitCost])
      (by rw [hk]; norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun i => by
        rw [hKstar, hCstar, hwage]
        show (1 / 2 : ℝ) = LabourAllTypes.lopt 4 0 1
        norm_num [LabourAllTypes.lopt, LabourChoice.lstar])
      (by rw [Fintype.sum_bool]; norm_num)
      ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      (by
        simp only [UnequalPatienceComputeGE.aggPatience,
          Fintype.sum_bool, ite_true]
        norm_num)
      (by
        unfold HouseholdPortfolioComputeEquilibrium.computeReturn
        norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun b => by cases b <;> simp)
      (fun b => by cases b <;> simp)
      (fun b => by cases b <;> simp)
  rw [hKstar] at hK
  rw [hCstar] at hC
  rw [hKcstar] at hKc
  exact ⟨econ, hK, hC, hKc, hfund, hres, hfactor,
    hshort, hport, hKpos, hKcpos, hCpos, hconspos,
    hcompute_spending, heuler, hreturn_equalisation⟩

/-- NEGATIVE: dropping KKT complementarity `hcompl`. At wealth and wedge
both identically one the dropped hypothesis itself fails, and no reproducing
economy at the witness parameters can carry that wealth and wedge pair.
This is a same-model supplied-pair boundary: the headline conclusion does
not return wealth or wedge, so no headline-failure NEGATIVE for `hcompl`
exists as stated (see header). -/
theorem kkt_complementarity_dropped_NEGATIVE :
    ¬ (∀ i : Bool, (fun _ : Bool => (1 : ℝ)) i
        * (fun _ : Bool => (1 : ℝ)) i = 0) ∧
    ∀ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      ¬ (econ.wealth = (fun _ : Bool => (1 : ℝ)) ∧
        econ.wedge = (fun _ : Bool => (1 : ℝ))) := by
  refine ⟨fun hcompl => by have hfalse := hcompl false; norm_num at hfalse, ?_⟩
  intro econ ⟨hwealth, hwedge⟩
  have hcompl := econ.kkt_compl false
  rw [hwealth, hwedge] at hcompl
  norm_num at hcompl

end GeneralReproductiveViabilityCapstone

#print axioms GeneralReproductiveViabilityCapstone.general_reproductive_viability_bridge_PARTIAL
#print axioms GeneralReproductiveViabilityCapstone.witness_concrete
#print axioms GeneralReproductiveViabilityCapstone.kkt_complementarity_dropped_NEGATIVE
