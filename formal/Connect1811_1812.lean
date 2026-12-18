/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProductionSavingDecision1811
import GovernmentPolicyConditioned1812
import FirmEntryContestability1805

/-!
# Connecting Stages 1811 and 1812 into the Stage 1803 dated
# economy on one path (connect bridge, not a numbered stage)

Status: PARTIAL. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL. No label is upgraded.

What this bridge does. Stage 1811 juxtaposed the Stage 1167
Cobb-Douglas technology with the Stage 1803 linear dated
economy: no theorem identified Cobb-Douglas output, wage or
factor payments with Stage 1803 income, saving, claim price
or successor coordinates. Stage 1812 conditioned disposable
income, saving and the public budget on a specified policy,
but proved its `Policy.floorRule` inert
(`floorRule_inert_NEGATIVE`): no definition read it. This
module performs the migration those two stages left open,
on the Stage 1803 state type `DatedState` and primitives
type `DatedPrimitives`, reusing both by import:

* Production is Stage 1167 Cobb-Douglas in productive
  capital `z.K`, labour `card I * hours` and compute capital
  `z.Kc`, scaled by the dated shock. `A` is `base.techA`
  and the capital exponent is `base.alpha`; the compute
  exponent `gamma` and per-head `hours` are the two new
  primitive fields. Semantic revision, disclosed: in
  Stage 1803 `alpha` was a stipulated profit share and
  `techA` a linear capital coefficient; here `alpha` is the
  capital exponent (capital share under marginal-product
  payment) and `techA` is Cobb-Douglas productivity. The
  profit pool is no longer `alpha * output`: it is capital
  plus compute rents, `(alpha + gamma) * output`, and the
  wage bill is `(1 - alpha - gamma) * output`. Factor
  prices are the Stage 1167 marginal products (shock-scaled),
  payments exhaust output by Stage 1167 `euler_augmented`,
  and the wage rate is the labour derivative by Stage 1167
  `hasDerivAt_L`. `base.techAc` and `base.floorRule` are
  read by nothing here and remain inert, proved below; the
  operational floor is Stage 1812 `Policy.floorRule`. The
  name collision between the two `floorRule` fields is
  therefore narrowed, not removed: one is now operational,
  the other is still a declared-but-unused field.
* Income, disposable income, saving, consumption, aggregate
  saving, investment, claim price, sector allocation,
  activity and successor are all defined functions of the
  same primitives, policy, date and state. No outcome field
  is supplied. Saving is the derived log-regime rate of
  Stage 1803 applied to Stage 1812 disposable income, and
  the household optimum composes Stage 1786 `log_optimum`
  at Cobb-Douglas income. Goods and fiscal accounting close
  together: consumption plus investment plus public
  investment plus public balance equals Cobb-Douglas output
  plus endowments, at the same date and state. The public
  successor and the Stage 1398 fiscal bridge are restated at
  the Cobb-Douglas tax base, composing Stage 1398
  `budget_balance_identity`; the bridge remains the lossy
  partial translation Stage 1812 audited (aggregate
  transfers only, compliance and costs fixed).
* The floor rule is operationalised in the successor:
  `Policy.floorRule` is the minimum equal-grant share of
  new issuance. The effective saving-weighted mixing
  fraction is `lamEff = min base.lam (1 - floorRule)`, so
  the equal-grant share `1 - lamEff` is at least the floor.
  When the floor does not bind (`floorRule ≤ 1 - base.lam`)
  the Stage 1803 mixing is recovered exactly; when it binds
  successor shares move, proved at the witness
  (`27 / 38` with floor `3 / 4` against `55 / 76` with a
  non-binding floor, same economy otherwise). The earned
  contestability floor is at least
  `floorRule * (1 - 1 / card I) * S / (V + S)` and every
  successor share is at most `1 - earnedFloorCD`, composing
  Stage 1801 `postIssuance_bound`. The floor acts only
  through issuance allocation: it does not change disposable
  income, saving amounts, tax revenue or the public
  balance, and at zero aggregate saving it creates nothing
  (successor shares are unchanged whatever the floor),
  proved as a NEGATIVE. A declared floor is still not
  evidence of enforcement capacity, recognition or
  legitimacy; it is now a mechanism with a proved successor
  invariant inside this model, nothing more.
* One path: `pathCD` iterates the Cobb-Douglas successor
  and public successor together from an initial state, and
  successor shares stay on the simplex along the path under
  explicit per-date domains, as in Stage 1810.

Supplied versus derived. Supplied primitives: patience,
endowment process, productivity, exponents, depreciation,
mixing cap `lam`, retained share, shock process, entry
data, capacities, investment split, `gamma`, `hours`, and
the whole Model A policy vector including the floor.
Derived: output, factor prices and payments, wage income,
profit pool, retained earnings, dividends, income,
disposable income, saving, consumption, aggregate saving,
investment, claim price, sector allocation, activity, tax
revenue, public balance, both successors, earned floor.
Labour supply `hours` is supplied, not chosen: firm
quantity choice (capital, compute, labour), entry
optimisation, endogenous policy choice, Euler pricing,
infinite-horizon optimisation and general Strong existence
remain OPEN. Essential compute is inherited from
Cobb-Douglas: at zero compute capital output and wage
income are zero however much productive capital and labour
are present, proved as a same-model NEGATIVE dropping the
positive-compute hypothesis. That exclusion is a modelling
commitment of the restated production ontology, not a
material claim. Material, epistemic, institutional and
normative validity are not collapsed: every result here is
epistemic-formal inside the stated domain.

Kill criterion for this migration: it fails, and should be
withdrawn to juxtaposition, if any headline leg needs a
supplied outcome field beyond the primitives and policy
named above, if the binding-floor witness successor share
does not move, or if goods-plus-fiscal accounting does not
close at Cobb-Douglas output. None of those occurs in the
proofs below; the remaining supplied objects are exactly
the primitives and policy.
-/

namespace Connect1811_1812

open ConstructiveDatedEconomy1803
open GovernmentPolicyConditioned1812

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]

/-- Cobb-Douglas primitives: Stage 1803 primitives plus the
compute exponent and per-head labour supply. `base.techA`
is productivity, `base.alpha` the capital exponent. -/
structure CDParams (I J : Type*) where
  base : DatedPrimitives I J
  gamma : ℝ
  hours : ℝ

variable (p : CDParams I J) (g : Policy I) (t : ℕ)
  (z : DatedState I) (pub : PublicState)

/-- Aggregate labour input: headcount times supplied hours. -/
noncomputable def labourCD : ℝ := (Fintype.card I : ℝ) * p.hours

/-- Cobb-Douglas output at the dated state, shock-scaled
Stage 1167 `Y` in `z.K`, labour and `z.Kc`. -/
noncomputable def outputCD : ℝ :=
  p.base.shock t * ComputeAugmentedProduction.Y p.base.techA
    p.base.alpha p.gamma z.K (labourCD p) z.Kc

/-- Wage rate per unit labour: shock-scaled Stage 1167
marginal product of labour. -/
noncomputable def wageRateCD : ℝ :=
  p.base.shock t * ComputeAugmentedProduction.wageC p.base.techA
    p.base.alpha p.gamma z.K (labourCD p) z.Kc

/-- Rent on productive capital: shock-scaled marginal
product of capital. -/
noncomputable def rentKCD : ℝ :=
  p.base.shock t * ComputeAugmentedProduction.rentC p.base.techA
    p.base.alpha p.gamma z.K (labourCD p) z.Kc

/-- Rent on compute capital: shock-scaled marginal product
of compute. -/
noncomputable def rentCCD : ℝ :=
  p.base.shock t * ComputeAugmentedProduction.rC p.base.techA
    p.base.alpha p.gamma z.K (labourCD p) z.Kc

/-- Per-head wage income. -/
noncomputable def wageIncomeCD : ℝ := wageRateCD p t z * p.hours

/-- Profit pool: capital plus compute rents. Not
`alpha * output` as in Stage 1803. -/
noncomputable def profitCD : ℝ :=
  rentKCD p t z * z.K + rentCCD p t z * z.Kc

noncomputable def retainedCD : ℝ :=
  p.base.retainedShare * profitCD p t z

noncomputable def dividendCD : ℝ :=
  profitCD p t z - retainedCD p t z

/-- Household income at Cobb-Douglas factor payments:
wage income plus dividend share plus endowment. -/
noncomputable def incomeCD (i : I) : ℝ :=
  wageIncomeCD p t z + dividendCD p t z * z.x i
    + p.base.endowment t i

/-- Disposable income: Stage 1812 tax and transfer applied
to Cobb-Douglas income. -/
noncomputable def disposableCD (i : I) : ℝ :=
  (1 - g.taxRate) * incomeCD p t z i + g.transfer i

/-- Saving: derived Stage 1803 log-regime rate applied to
disposable income. -/
noncomputable def savingCD (i : I) : ℝ :=
  saveRate p.base i * disposableCD p g t z i

noncomputable def consumptionCD (i : I) : ℝ :=
  disposableCD p g t z i - savingCD p g t z i

noncomputable def aggregateSavingCD : ℝ :=
  ∑ i, savingCD p g t z i

noncomputable def investmentCD : ℝ :=
  aggregateSavingCD p g t z + retainedCD p t z

noncomputable def invKCD : ℝ :=
  p.base.invShareK * investmentCD p g t z

noncomputable def invCCD : ℝ :=
  (1 - p.base.invShareK) * investmentCD p g t z

/-- Claim price: accounting ratio of aggregate saving to
investment, as in Stage 1803, now at Cobb-Douglas saving. -/
noncomputable def claimPriceCD : ℝ :=
  aggregateSavingCD p g t z / investmentCD p g t z

/-- Sector activity at the Cobb-Douglas claim price;
allocation itself is Stage 1803 `sector` unchanged. -/
noncomputable def activeCD (j : J) : Bool :=
  decide (0 < p.base.capacity j ∧
    p.base.entryCost j ≤ claimPriceCD p g t z * p.base.sectorTech j)

/-- Legacy base in the successor share rule: depreciated
legacy value plus Cobb-Douglas retained earnings. -/
noncomputable def legacyBaseCD : ℝ :=
  legacyValue p.base z + retainedCD p t z

/-- Effective mixing fraction under the floor rule: the
equal-grant share `1 - lamEff` is at least `g.floorRule`. -/
noncomputable def lamEff : ℝ :=
  min p.base.lam (1 - g.floorRule)

/-- Earned contestability floor of one Cobb-Douglas step
under the operational floor rule. -/
noncomputable def earnedFloorCD : ℝ :=
  (1 - lamEff p g) * (1 - 1 / (Fintype.card I : ℝ))
    * aggregateSavingCD p g t z
    / (legacyBaseCD p t z + aggregateSavingCD p g t z)

/-- Cobb-Douglas successor: capital coordinates accumulate
Cobb-Douglas investment; shares are Stage 1803
post-issuance shares at Cobb-Douglas saving amounts with
the floor-adjusted mixing fraction. -/
noncomputable def successorCD : DatedState I where
  K := (1 - p.base.delta) * z.K + invKCD p g t z
  Kc := (1 - p.base.deltaC) * z.Kc + invCCD p g t z
  x := CanonicalJointTuple.postIssuanceShares
    (legacyBaseCD p t z) (lamEff p g) (savingCD p g t z) z.x

noncomputable def taxRevenueCD : ℝ :=
  g.taxRate * ∑ i, incomeCD p t z i

noncomputable def publicBalanceCD : ℝ :=
  taxRevenueCD p g t z - (∑ i, g.transfer i)
    - g.publicInvestment

/-- Public successor at the Cobb-Douglas tax base. -/
noncomputable def publicSuccessorCD (deltaG : ℝ) :
    PublicState where
  Kg := (1 - deltaG) * pub.Kg + g.publicInvestment
  Rg := pub.Rg + publicBalanceCD p g t z

/-- One path: iterate the Cobb-Douglas and public
successors together under a fixed specified policy. -/
noncomputable def pathCD (p : CDParams I J) (g : Policy I)
    (deltaG : ℝ)
    (z0 : DatedState I) (pub0 : PublicState) :
    ℕ → DatedState I × PublicState
  | 0 => (z0, pub0)
  | t + 1 => (successorCD p g t (pathCD p g deltaG z0 pub0 t).1,
      publicSuccessorCD p g t (pathCD p g deltaG z0 pub0 t).1
        (pathCD p g deltaG z0 pub0 t).2 deltaG)

/-! ## Factor payments at the dated state -/

omit [Fintype J] [Nonempty I] in
/-- Factor shares at the dated state, composing Stage 1167
`factor_shares`: capital rents are the `alpha` share of
Cobb-Douglas output, the wage bill the labour share, and
compute rents the `gamma` share. -/
theorem factor_sharesCD (hK : 0 < z.K) (hL : 0 < labourCD p)
    (hKc : 0 < z.Kc) :
    rentKCD p t z * z.K = p.base.alpha * outputCD p t z
      ∧ wageRateCD p t z * labourCD p
          = (1 - p.base.alpha - p.gamma) * outputCD p t z
      ∧ rentCCD p t z * z.Kc = p.gamma * outputCD p t z := by
  obtain ⟨h1, h2, h3⟩ := ComputeAugmentedProduction.factor_shares
    p.base.techA p.base.alpha p.gamma z.K (labourCD p) z.Kc
    hK hL hKc
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [rentKCD, wageRateCD, rentCCD, outputCD] <;>
    linarith [h1, h2, h3, congrArg (p.base.shock t * ·) h1,
      congrArg (p.base.shock t * ·) h2,
      congrArg (p.base.shock t * ·) h3]

omit [Fintype J] [Nonempty I] in
/-- Factor payments exhaust Cobb-Douglas output at the
dated state, composing Stage 1167 `euler_augmented`. -/
theorem factor_exhaustionCD (hK : 0 < z.K)
    (hL : 0 < labourCD p) (hKc : 0 < z.Kc) :
    rentKCD p t z * z.K + wageRateCD p t z * labourCD p
        + rentCCD p t z * z.Kc
      = outputCD p t z := by
  obtain ⟨h1, h2, h3⟩ := factor_sharesCD p t z hK hL hKc
  rw [h1, h2, h3]; ring

omit [Fintype J] [Nonempty I] in
/-- Profit pool share: capital plus compute rents are the
`alpha + gamma` share of output. This replaces the
Stage 1803 stipulated `alpha` profit share. -/
theorem profitCD_eq (hK : 0 < z.K) (hL : 0 < labourCD p)
    (hKc : 0 < z.Kc) :
    profitCD p t z
      = (p.base.alpha + p.gamma) * outputCD p t z := by
  obtain ⟨h1, -, h3⟩ := factor_sharesCD p t z hK hL hKc
  simp only [profitCD, h1, h3]; ring

omit [Fintype J] [Nonempty I] in
/-- Positive output and factor prices in the interior
domain, composing Stage 1167 `output_pos` and
`prices_pos`. -/
theorem prices_posCD (halpha : 0 < p.base.alpha)
    (hgamma : 0 < p.gamma)
    (hsum : p.base.alpha + p.gamma < 1)
    (hA : 0 < p.base.techA) (hshock : 0 < p.base.shock t)
    (hK : 0 < z.K) (hL : 0 < labourCD p) (hKc : 0 < z.Kc) :
    0 < outputCD p t z ∧ 0 < rentKCD p t z
      ∧ 0 < wageRateCD p t z ∧ 0 < rentCCD p t z := by
  have hY := ComputeAugmentedProduction.output_pos p.base.techA
    p.base.alpha p.gamma z.K (labourCD p) z.Kc hA hK hL hKc
  obtain ⟨h1, h2, h3⟩ := ComputeAugmentedProduction.prices_pos
    p.base.techA p.base.alpha p.gamma z.K (labourCD p) z.Kc
    halpha hgamma hsum hA hK hL hKc
  exact ⟨mul_pos hshock hY, mul_pos hshock h1,
    mul_pos hshock h2, mul_pos hshock h3⟩

omit [Fintype J] [Nonempty I] in
/-- The wage rate is the labour derivative of Cobb-Douglas
output at the dated state, composing Stage 1167
`hasDerivAt_L`. Labour quantity itself is supplied. -/
theorem wage_derivativeCD (hL : 0 < labourCD p) :
    HasDerivAt
      (fun L => p.base.shock t
        * ComputeAugmentedProduction.Y p.base.techA p.base.alpha
            p.gamma z.K L z.Kc)
      (wageRateCD p t z) (labourCD p) := by
  have h := (ComputeAugmentedProduction.hasDerivAt_L
    p.base.techA p.base.alpha p.gamma z.K (labourCD p) z.Kc
    hL).const_mul (p.base.shock t)
  exact h

/-! ## Budgets, optimum, accounting -/

omit [Fintype J] [Nonempty I] in
theorem budgetCD (i : I) :
    consumptionCD p g t z i + savingCD p g t z i
      = disposableCD p g t z i := by
  simp [consumptionCD]

omit [Fintype J] [Nonempty I] in
/-- Household log optimum at Cobb-Douglas disposable
income, composing Stage 1786 `log_optimum` through the
Stage 1803 saving rate. -/
theorem household_optimumCD (i : I) (hbeta : 0 < p.base.beta i)
    (hy : 0 < disposableCD p g t z i) {R c a : ℝ}
    (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (hbud : c + a = disposableCD p g t z i) :
    Real.log c + p.base.beta i * Real.log (R * a)
      ≤ Real.log (consumptionCD p g t z i)
        + p.base.beta i
          * Real.log (R * savingCD p g t z i) := by
  have hopt := HouseholdOptimalityDerived.log_optimum
    hbeta hy hR hc ha hbud
  have hcEq : consumptionCD p g t z i
      = disposableCD p g t z i / (1 + p.base.beta i) := by
    simp [consumptionCD, savingCD, saveRate]
    field_simp
    ring
  have haEq : savingCD p g t z i
      = p.base.beta i * disposableCD p g t z i
        / (1 + p.base.beta i) := by
    simp [savingCD, saveRate]; ring
  rw [hcEq, haEq]
  exact hopt

omit [Fintype J] [Nonempty I] in
/-- Aggregate Cobb-Douglas income is output less retained
earnings plus endowments: the wage bill and dividend
exhaust output net of retention by factor exhaustion. -/
theorem aggregate_incomeCD (hx : ∑ i, z.x i = 1)
    (hK : 0 < z.K) (hL : 0 < labourCD p) (hKc : 0 < z.Kc) :
    ∑ i, incomeCD p t z i
      = outputCD p t z - retainedCD p t z
        + ∑ i, p.base.endowment t i := by
  have hwage : ∑ i : I, wageIncomeCD p t z
      = wageRateCD p t z * labourCD p := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [wageIncomeCD, labourCD]
    ring
  have hsum : ∑ i, incomeCD p t z i
      = wageRateCD p t z * labourCD p + dividendCD p t z
        + ∑ i, p.base.endowment t i := by
    simp [incomeCD, Finset.sum_add_distrib, hwage,
      ← Finset.mul_sum, hx]
  obtain ⟨-, h2, -⟩ := factor_sharesCD p t z hK hL hKc
  have hprof := profitCD_eq p t z hK hL hKc
  rw [hsum, h2]
  simp only [dividendCD, retainedCD, hprof]
  ring

omit [Fintype J] [Nonempty I] in
/-- Goods and fiscal accounting close together at
Cobb-Douglas output: consumption plus investment plus
public investment plus public balance equals output plus
endowments, same date, same state, same policy. -/
theorem goods_fiscal_accountingCD (hx : ∑ i, z.x i = 1)
    (hK : 0 < z.K) (hL : 0 < labourCD p) (hKc : 0 < z.Kc) :
    (∑ i, consumptionCD p g t z i) + investmentCD p g t z
        + g.publicInvestment + publicBalanceCD p g t z
      = outputCD p t z + ∑ i, p.base.endowment t i := by
  have hagg := aggregate_incomeCD p t z hx hK hL hKc
  have hcons : ∑ i, consumptionCD p g t z i
      = (∑ i, disposableCD p g t z i)
        - aggregateSavingCD p g t z := by
    simp [consumptionCD, aggregateSavingCD,
      Finset.sum_sub_distrib]
  have hdisp : ∑ i, disposableCD p g t z i
      = (∑ i, incomeCD p t z i) - taxRevenueCD p g t z
        + ∑ i, g.transfer i := by
    simp [disposableCD, taxRevenueCD, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hcons, hdisp, hagg]
  simp only [investmentCD, publicBalanceCD]
  ring

omit [Fintype J] [Nonempty I] in
theorem investment_splitCD :
    invKCD p g t z + invCCD p g t z
      = investmentCD p g t z := by
  simp [invKCD, invCCD]; ring

omit [Fintype J] [Nonempty I] in
theorem claimPrice_clearingCD
    (hI : investmentCD p g t z ≠ 0) :
    claimPriceCD p g t z * investmentCD p g t z
      = aggregateSavingCD p g t z := by
  simp [claimPriceCD, div_mul_cancel₀ _ hI]

omit [Fintype J] [Nonempty I] in
theorem claimPrice_lt_oneCD
    (hS : 0 < aggregateSavingCD p g t z)
    (hR : 0 < retainedCD p t z) :
    claimPriceCD p g t z < 1 := by
  have hI : 0 < investmentCD p g t z := by
    simp only [investmentCD]; linarith
  rw [claimPriceCD, div_lt_one hI]
  simp only [investmentCD]; linarith

omit [Fintype J] [Nonempty I] in
/-- Fiscal composition at the Cobb-Douglas tax base: the
Stage 1398 budget balance at the corresponding fixed
parameter values is the public balance here. Composition
with Stage 1398 `budget_balance_identity`; the translation
loss Stage 1812 audited is unchanged. -/
theorem fiscal_balance_bridgeCD :
    EndogenousFiscalAndLevySystem.budgetBalance
        { taxBase := ∑ i, incomeCD p t z i
          levyRate := g.taxRate
          transfers := ∑ i, g.transfer i
          infrastructureSpending := g.publicInvestment
          publicUpkeep := 0
          reserveStock := pub.Rg
          reserveTarget := pub.Rg
          income1 := 0
          income2 := 0
          exemption := 0
          surchargeBase := 0
          surchargeRate := 0
          output := outputCD p t z
          spendingCapRate := 0
          complianceRate := 1
          collectionCostRate := 0
          shockSize := 0
          baseErosionRate := 0
          minimumReserve := 0
          transferCommitment := ∑ i, g.transfer i }
      = publicBalanceCD p g t z := by
  have h := (EndogenousFiscalAndLevySystem.budget_balance_identity
    { taxBase := ∑ i, incomeCD p t z i
      levyRate := g.taxRate
      transfers := ∑ i, g.transfer i
      infrastructureSpending := g.publicInvestment
      publicUpkeep := 0
      reserveStock := pub.Rg
      reserveTarget := pub.Rg
      income1 := 0
      income2 := 0
      exemption := 0
      surchargeBase := 0
      surchargeRate := 0
      output := outputCD p t z
      spendingCapRate := 0
      complianceRate := 1
      collectionCostRate := 0
      shockSize := 0
      baseErosionRate := 0
      minimumReserve := 0
      transferCommitment := ∑ i, g.transfer i }).1
  rw [h]
  simp [EndogenousFiscalAndLevySystem.netRevenue,
    EndogenousFiscalAndLevySystem.netRevenueOf,
    publicBalanceCD, taxRevenueCD]

omit [Fintype J] [Nonempty I] in
theorem public_successor_accountingCD (deltaG : ℝ) :
    (publicSuccessorCD p g t z pub deltaG).Rg - pub.Rg
        = publicBalanceCD p g t z
      ∧ (publicSuccessorCD p g t z pub deltaG).Kg - pub.Kg
          = g.publicInvestment - deltaG * pub.Kg := by
  constructor <;> simp only [publicSuccessorCD] <;> ring

/-! ## Successor shares and the operational floor -/

omit [Fintype I] [Fintype J] [Nonempty I] in
/-- The equal-grant share of new issuance is at least the
policy floor, by construction of `lamEff`. -/
theorem floor_grant_ge : g.floorRule ≤ 1 - lamEff p g := by
  simp only [lamEff]
  have h := min_le_right p.base.lam (1 - g.floorRule)
  linarith

omit [Fintype I] [Fintype J] [Nonempty I] in
theorem lamEff_le_lam : lamEff p g ≤ p.base.lam :=
  min_le_left _ _

omit [Fintype I] [Fintype J] [Nonempty I] in
/-- Non-binding floor recovers Stage 1803 mixing exactly. -/
theorem lamEff_of_nonbinding
    (h : g.floorRule ≤ 1 - p.base.lam) :
    lamEff p g = p.base.lam := by
  simp only [lamEff]
  exact min_eq_left (by linarith)

omit [Fintype I] [Fintype J] [Nonempty I] in
/-- Binding floor sets the mixing fraction to
`1 - floorRule`. -/
theorem lamEff_of_binding
    (h : 1 - g.floorRule ≤ p.base.lam) :
    lamEff p g = 1 - g.floorRule :=
  min_eq_right h

omit [Fintype J] in
/-- Successor shares sum to one under the simplex domain
and a nonzero post-issuance base, at Cobb-Douglas saving
amounts and floor-adjusted mixing. Same algebra as
Stage 1805 `successor_sum`, restated because the saving
amounts and mixing fraction are the connected ones. -/
theorem successor_x_sumCD (hx : ∑ i, z.x i = 1)
    (hden : legacyBaseCD p t z
      + aggregateSavingCD p g t z ≠ 0) :
    ∑ i, (successorCD p g t z).x i = 1 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hden' : legacyBaseCD p t z
      + ∑ j, savingCD p g t z j ≠ 0 := hden
  simp only [successorCD,
    CanonicalJointTuple.postIssuanceShares, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, hx,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hden']
  ring

omit [Fintype J] in
/-- Successor shares are nonnegative under the explicit
domain, including `lamEff ∈ [0, 1]`, which the floor must
respect: a floor above one would drive `lamEff` negative
and is excluded here, not repaired. -/
theorem successor_x_nonnegCD (i : I)
    (hV : 0 ≤ legacyBaseCD p t z)
    (ha : ∀ j, 0 ≤ savingCD p g t z j)
    (hx : ∀ j, 0 ≤ z.x j)
    (hlam0 : 0 ≤ lamEff p g) (hlam1 : lamEff p g ≤ 1)
    (hden : 0 < legacyBaseCD p t z
      + aggregateSavingCD p g t z) :
    0 ≤ (successorCD p g t z).x i := by
  have hS : 0 ≤ aggregateSavingCD p g t z :=
    Finset.sum_nonneg fun j _ => ha j
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  show 0 ≤ (legacyBaseCD p t z * z.x i
      + lamEff p g * savingCD p g t z i
      + (1 - lamEff p g) * aggregateSavingCD p g t z
        / (Fintype.card I : ℝ))
    / (legacyBaseCD p t z + aggregateSavingCD p g t z)
  apply div_nonneg _ hden.le
  have h1 : 0 ≤ legacyBaseCD p t z * z.x i :=
    mul_nonneg hV (hx i)
  have h2 : 0 ≤ lamEff p g * savingCD p g t z i :=
    mul_nonneg hlam0 (ha i)
  have h3 : 0 ≤ (1 - lamEff p g)
        * aggregateSavingCD p g t z / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hS) hcard.le
  linarith

omit [Fintype J] in
/-- Floor bound: every successor share is at most
`1 - earnedFloorCD`, the earned floor is positive, and it
is at least the floor-derived quantity
`floorRule * (1 - 1 / card I) * S / (V + S)`. Composition
with Stage 1801 `postIssuance_bound` at the connected
saving amounts and `lamEff`. -/
theorem floor_boundCD (i : I)
    (hV : 0 ≤ legacyBaseCD p t z)
    (hlam0 : 0 ≤ lamEff p g) (hlam : lamEff p g < 1)
    (ha : ∀ j, 0 ≤ savingCD p g t z j)
    (hx : z.x i ≤ 1)
    (hS : 0 < aggregateSavingCD p g t z)
    (hn : 2 ≤ Fintype.card I) :
    (successorCD p g t z).x i ≤ 1 - earnedFloorCD p g t z
      ∧ 0 < earnedFloorCD p g t z
      ∧ g.floorRule * (1 - 1 / (Fintype.card I : ℝ))
            * aggregateSavingCD p g t z
            / (legacyBaseCD p t z + aggregateSavingCD p g t z)
          ≤ earnedFloorCD p g t z := by
  have hbound := EntryContestabilityStrong1801.postIssuance_bound
    (V := legacyBaseCD p t z) (lam := lamEff p g)
    (a := savingCD p g t z) (x := z.x) i hV hlam0 hlam ha hx
    hS hn
  have hden : (0 : ℝ) < legacyBaseCD p t z
      + aggregateSavingCD p g t z := by linarith
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hfrac : (0 : ℝ) < 1 - 1 / (Fintype.card I : ℝ) := by
    have h1 : (1 : ℝ) / (Fintype.card I : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hnR
    linarith
  have hgrant := floor_grant_ge p g
  refine ⟨?_, ?_, ?_⟩
  · calc (successorCD p g t z).x i
        ≤ (legacyBaseCD p t z
              + lamEff p g * aggregateSavingCD p g t z
              + (1 - lamEff p g) * aggregateSavingCD p g t z
                  / (Fintype.card I : ℝ))
            / (legacyBaseCD p t z
                + aggregateSavingCD p g t z) := hbound.1
      _ = 1 - earnedFloorCD p g t z := by
          unfold earnedFloorCD
          field_simp
          ring
  · unfold earnedFloorCD
    apply div_pos _ hden
    exact mul_pos (mul_pos (by linarith) hfrac) hS
  · unfold earnedFloorCD
    apply div_le_div_of_nonneg_right _ hden.le
    have hcoef : g.floorRule * (1 - 1 / (Fintype.card I : ℝ))
        ≤ (1 - lamEff p g)
          * (1 - 1 / (Fintype.card I : ℝ)) :=
      mul_le_mul_of_nonneg_right hgrant hfrac.le
    exact mul_le_mul_of_nonneg_right hcoef hS.le

omit [Fintype J] in
/-- Simplex preservation along the one path under explicit
per-date domains. The per-date domain is named, not
derived from primitives, as in Stage 1810. -/
theorem path_simplexCD (deltaG : ℝ) (z0 : DatedState I)
    (pub0 : PublicState)
    (hx0 : ∀ i, 0 ≤ z0.x i) (hsum0 : ∑ i, z0.x i = 1)
    (hV : ∀ t, 0 ≤ legacyBaseCD p t (pathCD p g deltaG z0 pub0 t).1)
    (ha : ∀ t j, 0 ≤ savingCD p g t
      (pathCD p g deltaG z0 pub0 t).1 j)
    (hlam0 : 0 ≤ lamEff p g) (hlam1 : lamEff p g ≤ 1)
    (hden : ∀ t, 0 < legacyBaseCD p t
        (pathCD p g deltaG z0 pub0 t).1
      + aggregateSavingCD p g t (pathCD p g deltaG z0 pub0 t).1) :
    ∀ t, (∀ i, 0 ≤ (pathCD p g deltaG z0 pub0 t).1.x i)
      ∧ ∑ i, (pathCD p g deltaG z0 pub0 t).1.x i = 1 := by
  intro t
  induction t with
  | zero => exact ⟨hx0, hsum0⟩
  | succ t ih =>
    have hstep : (pathCD p g deltaG z0 pub0 (t + 1)).1
        = successorCD p g t (pathCD p g deltaG z0 pub0 t).1 :=
      rfl
    rw [hstep]
    exact ⟨fun i => successor_x_nonnegCD p g t
        (pathCD p g deltaG z0 pub0 t).1 i (hV t) (ha t) ih.1
        hlam0 hlam1 (hden t),
      successor_x_sumCD p g t (pathCD p g deltaG z0 pub0 t).1
        ih.2 (ne_of_gt (hden t))⟩

/-! ## Headline -/

/-- Headline PARTIAL connected step: at one primitives
record, one policy, one date and one state, Cobb-Douglas
factor payments exhaust output with positive prices and
the wage as labour derivative; household budgets and the
log optimum hold at disposable income; goods and fiscal
accounting close at Cobb-Douglas output; the claim price
clears and is below one; sector allocations exhaust
capital (Stage 1803 `sector_sum`); successor capital
accumulates Cobb-Douglas investment; successor shares are
a simplex obeying the operational floor bound; and the
public successor obeys its accounting. Firm quantity
choice, entry optimisation, endogenous policy, Euler
pricing and general Strong existence are not claimed. -/
theorem headline_PARTIAL (deltaG : ℝ)
    (halpha : 0 < p.base.alpha) (hgamma : 0 < p.gamma)
    (hsum : p.base.alpha + p.gamma < 1)
    (hA : 0 < p.base.techA) (hshock : 0 < p.base.shock t)
    (hK : 0 < z.K) (hL : 0 < labourCD p) (hKc : 0 < z.Kc)
    (hx_nonneg : ∀ i, 0 ≤ z.x i) (hx_sum : ∑ i, z.x i = 1)
    (hbeta : ∀ i, 0 < p.base.beta i)
    (hy : ∀ i, 0 < disposableCD p g t z i)
    (hcap : ∑ j, p.base.capacity j ≠ 0)
    (hS : 0 < aggregateSavingCD p g t z)
    (hR : 0 < retainedCD p t z)
    (hV : 0 ≤ legacyBaseCD p t z)
    (ha : ∀ j, 0 ≤ savingCD p g t z j)
    (hlam0 : 0 ≤ lamEff p g) (hlam : lamEff p g < 1)
    (hn : 2 ≤ Fintype.card I) :
    (rentKCD p t z * z.K + wageRateCD p t z * labourCD p
        + rentCCD p t z * z.Kc = outputCD p t z)
      ∧ (0 < outputCD p t z ∧ 0 < wageRateCD p t z)
      ∧ HasDerivAt
          (fun L => p.base.shock t
            * ComputeAugmentedProduction.Y p.base.techA
                p.base.alpha p.gamma z.K L z.Kc)
          (wageRateCD p t z) (labourCD p)
      ∧ (∀ i, consumptionCD p g t z i + savingCD p g t z i
            = disposableCD p g t z i)
      ∧ (∀ i, ∀ R c a : ℝ, 0 < R → 0 < c → 0 < a →
            c + a = disposableCD p g t z i →
            Real.log c + p.base.beta i * Real.log (R * a)
              ≤ Real.log (consumptionCD p g t z i)
                + p.base.beta i
                  * Real.log (R * savingCD p g t z i))
      ∧ (∑ i, consumptionCD p g t z i) + investmentCD p g t z
            + g.publicInvestment + publicBalanceCD p g t z
          = outputCD p t z + ∑ i, p.base.endowment t i
      ∧ claimPriceCD p g t z * investmentCD p g t z
          = aggregateSavingCD p g t z
      ∧ claimPriceCD p g t z < 1
      ∧ ∑ j, sector p.base z j = z.K
      ∧ (successorCD p g t z).K
          = (1 - p.base.delta) * z.K + invKCD p g t z
      ∧ (successorCD p g t z).Kc
          = (1 - p.base.deltaC) * z.Kc + invCCD p g t z
      ∧ (∀ i, 0 ≤ (successorCD p g t z).x i)
      ∧ ∑ i, (successorCD p g t z).x i = 1
      ∧ (∀ i, (successorCD p g t z).x i
            ≤ 1 - earnedFloorCD p g t z)
      ∧ 0 < earnedFloorCD p g t z
      ∧ g.floorRule * (1 - 1 / (Fintype.card I : ℝ))
            * aggregateSavingCD p g t z
            / (legacyBaseCD p t z + aggregateSavingCD p g t z)
          ≤ earnedFloorCD p g t z
      ∧ (publicSuccessorCD p g t z pub deltaG).Rg - pub.Rg
          = publicBalanceCD p g t z := by
  have hI : investmentCD p g t z ≠ 0 := by
    have : 0 < investmentCD p g t z := by
      simp only [investmentCD]; linarith
    exact ne_of_gt this
  have hx_le : ∀ i, z.x i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum
      (fun k _ => hx_nonneg k) (Finset.mem_univ i)
    rw [hx_sum] at h
    exact h
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hfloor := fun i => floor_boundCD p g t z i hV hlam0
    hlam ha (hx_le i) hS hn
  refine ⟨factor_exhaustionCD p t z hK hL hKc,
    ⟨(prices_posCD p t z halpha hgamma hsum hA hshock hK hL
        hKc).1,
      (prices_posCD p t z halpha hgamma hsum hA hshock hK hL
        hKc).2.2.1⟩,
    wage_derivativeCD p t z hL,
    budgetCD p g t z,
    fun i _R _c _a hR' hc ha' hbud =>
      household_optimumCD p g t z i (hbeta i) (hy i) hR' hc
        ha' hbud,
    goods_fiscal_accountingCD p g t z hx_sum hK hL hKc,
    claimPrice_clearingCD p g t z hI,
    claimPrice_lt_oneCD p g t z hS hR,
    sector_sum p.base z hcap,
    rfl, rfl,
    fun i => successor_x_nonnegCD p g t z i hV ha hx_nonneg
      hlam0 hlam.le (by linarith),
    successor_x_sumCD p g t z hx_sum (by
      exact ne_of_gt (by linarith)),
    fun i => (hfloor i).1,
    (hfloor i0).2.1,
    (hfloor i0).2.2,
    (public_successor_accountingCD p g t z pub deltaG).1⟩

/-! ## Witness -/

/-- Heterogeneous witness primitives: two holders with
patience `1 / 2` and `1 / 4`, capital exponent `1 / 2`,
compute exponent `1 / 4`, eight hours each so labour is
`16`, retained share `1 / 3`, mixing cap `1 / 2`. -/
noncomputable def witnessCD : CDParams (Fin 2) (Fin 2) where
  base :=
    { beta := ![1 / 2, 1 / 4]
      endowment := fun _ _ => 0
      techA := 1
      techAc := 1
      delta := 1 / 2
      deltaC := 1 / 2
      lam := 1 / 2
      retainedShare := 1 / 3
      floorRule := 1 / 8
      shock := fun _ => 1
      entryCost := fun _ => 0
      sectorTech := fun _ => 1
      capacity := ![1, 2]
      alpha := 1 / 2
      invShareK := 1 / 2 }
  gamma := 1 / 4
  hours := 8

noncomputable def witnessStateCD : DatedState (Fin 2) where
  K := 1
  Kc := 1
  x := ![3 / 4, 1 / 4]

/-- Witness policy with a binding floor: tax `1 / 5`,
transfers `1 / 10` each, public investment `1 / 4`, floor
`3 / 4`, which exceeds the non-binding threshold
`1 - lam = 1 / 2`. -/
noncomputable def witnessPolicyCD : Policy (Fin 2) where
  taxRate := 1 / 5
  transfer := fun _ => 1 / 10
  publicInvestment := 1 / 4
  floorRule := 3 / 4

/-- Witness applying the headline itself, with exact
connected values. Output `2`, wage income `1 / 4` each,
profit pool `3 / 2`, retained `1 / 2`, dividend `1`,
incomes `1` and `1 / 2`, disposable incomes `9 / 10` and
`1 / 2`, saving `3 / 10` and `1 / 10`, aggregate saving
`2 / 5`, investment `9 / 10`, claim price `4 / 9`,
successor capital `19 / 20` in both coordinates, earned
floor `3 / 38`, public balance `-3 / 20`. The binding
floor moves holder `0` successor share to `27 / 38`,
against `55 / 76` under the non-binding floor `1 / 8` in
the same economy: the floor rule is operational, in
contrast to Stage 1812 `floorRule_inert_NEGATIVE`. -/
theorem headline_witness :
    outputCD witnessCD 0 witnessStateCD = 2
      ∧ incomeCD witnessCD 0 witnessStateCD 0 = 1
      ∧ incomeCD witnessCD 0 witnessStateCD 1 = 1 / 2
      ∧ aggregateSavingCD witnessCD witnessPolicyCD 0
          witnessStateCD = 2 / 5
      ∧ claimPriceCD witnessCD witnessPolicyCD 0
          witnessStateCD = 4 / 9
      ∧ (successorCD witnessCD witnessPolicyCD 0
            witnessStateCD).K = 19 / 20
      ∧ (successorCD witnessCD witnessPolicyCD 0
            witnessStateCD).x 0 = 27 / 38
      ∧ (successorCD witnessCD
            { witnessPolicyCD with floorRule := 1 / 8 } 0
            witnessStateCD).x 0 = 55 / 76
      ∧ (successorCD witnessCD witnessPolicyCD 0
            witnessStateCD).x 0
          ≠ (successorCD witnessCD
              { witnessPolicyCD with floorRule := 1 / 8 } 0
              witnessStateCD).x 0
      ∧ earnedFloorCD witnessCD witnessPolicyCD 0
          witnessStateCD = 3 / 38
      ∧ publicBalanceCD witnessCD witnessPolicyCD 0
          witnessStateCD = -3 / 20
      ∧ (∀ i, consumptionCD witnessCD witnessPolicyCD 0
              witnessStateCD i
            + savingCD witnessCD witnessPolicyCD 0
                witnessStateCD i
          = disposableCD witnessCD witnessPolicyCD 0
              witnessStateCD i)
      ∧ ∑ i, (successorCD witnessCD witnessPolicyCD 0
            witnessStateCD).x i = 1
      ∧ (∀ i, (successorCD witnessCD witnessPolicyCD 0
              witnessStateCD).x i
            ≤ 1 - earnedFloorCD witnessCD witnessPolicyCD 0
                witnessStateCD) := by
  have h := headline_PARTIAL witnessCD witnessPolicyCD 0
    witnessStateCD witnessPublic (1 / 2)
    (by norm_num [witnessCD])
    (by norm_num [witnessCD])
    (by norm_num [witnessCD])
    (by norm_num [witnessCD])
    (by norm_num [witnessCD])
    (by norm_num [witnessStateCD])
    (by norm_num [labourCD, witnessCD])
    (by norm_num [witnessStateCD])
    (by intro i; fin_cases i <;> norm_num [witnessStateCD])
    (by norm_num [Fin.sum_univ_two, witnessStateCD])
    (by intro i; fin_cases i <;> norm_num [witnessCD])
    (by intro i; fin_cases i <;>
      norm_num [disposableCD, incomeCD, wageIncomeCD,
        wageRateCD, dividendCD, retainedCD, profitCD, rentKCD,
        rentCCD, labourCD, ComputeAugmentedProduction.wageC,
        ComputeAugmentedProduction.rentC,
        ComputeAugmentedProduction.rC, Fin.sum_univ_two,
        witnessCD, witnessStateCD, witnessPolicyCD])
    (by norm_num [Fin.sum_univ_two, witnessCD])
    (by norm_num [aggregateSavingCD, savingCD, disposableCD,
        incomeCD, wageIncomeCD, wageRateCD, dividendCD,
        retainedCD, profitCD, rentKCD, rentCCD, labourCD,
        saveRate, ComputeAugmentedProduction.wageC,
        ComputeAugmentedProduction.rentC,
        ComputeAugmentedProduction.rC, Fin.sum_univ_two,
        witnessCD, witnessStateCD, witnessPolicyCD])
    (by norm_num [retainedCD, profitCD, rentKCD, rentCCD,
        labourCD, ComputeAugmentedProduction.rentC,
        ComputeAugmentedProduction.rC, witnessCD,
        witnessStateCD])
    (by norm_num [legacyBaseCD, legacyValue, retainedCD,
        profitCD, rentKCD, rentCCD, labourCD,
        ComputeAugmentedProduction.rentC,
        ComputeAugmentedProduction.rC, witnessCD,
        witnessStateCD])
    (by intro j; fin_cases j <;>
      norm_num [savingCD, disposableCD, incomeCD, wageIncomeCD,
        wageRateCD, dividendCD, retainedCD, profitCD, rentKCD,
        rentCCD, labourCD, saveRate,
        ComputeAugmentedProduction.wageC,
        ComputeAugmentedProduction.rentC,
        ComputeAugmentedProduction.rC, witnessCD,
        witnessStateCD, witnessPolicyCD])
    (by norm_num [lamEff, witnessCD, witnessPolicyCD])
    (by norm_num [lamEff, witnessCD, witnessPolicyCD])
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ <;>
    norm_num [outputCD, incomeCD, wageIncomeCD, wageRateCD,
      dividendCD, retainedCD, profitCD, rentKCD, rentCCD,
      labourCD, aggregateSavingCD, savingCD, disposableCD,
      claimPriceCD, investmentCD, invKCD, successorCD,
      earnedFloorCD, lamEff, legacyBaseCD, legacyValue,
      publicBalanceCD, taxRevenueCD, saveRate,
      CanonicalJointTuple.postIssuanceShares,
      ComputeAugmentedProduction.Y,
      ComputeAugmentedProduction.wageC,
      ComputeAugmentedProduction.rentC,
      ComputeAugmentedProduction.rC, Fin.sum_univ_two,
      witnessCD, witnessStateCD, witnessPolicyCD]

/-! ## NEGATIVEs, same connected model -/

/-- NEGATIVE, essential compute, dropping the
positive-compute hypothesis in the same connected model:
at zero compute capital, output and wage income are zero
at the witness primitives despite unit productive capital
and labour `16`. The Cobb-Douglas restatement excludes
zero-compute production; it is not a reinterpretation of
Stage 1803 linear output, which is positive there. -/
theorem essential_compute_NEGATIVE :
    outputCD witnessCD 0 { witnessStateCD with Kc := 0 } = 0
      ∧ wageIncomeCD witnessCD 0
          { witnessStateCD with Kc := 0 } = 0
      ∧ ¬ 0 < outputCD witnessCD 0
          { witnessStateCD with Kc := 0 } := by
  have h := ComputeAugmentedProduction.no_compute_no_output
    1 (1 / 2) (1 / 4) 1 16 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [outputCD, wageIncomeCD, wageRateCD, labourCD,
      ComputeAugmentedProduction.Y,
      ComputeAugmentedProduction.wageC, witnessCD,
      witnessStateCD]

omit [Fintype J] [Nonempty I] in
/-- NEGATIVE, floor at zero issuance, dropping positive
aggregate saving: if every saving amount is zero, successor
shares are unchanged whatever the floor, and the earned
floor is zero. The floor allocates new issuance; it cannot
create contestability where there is no issuance. -/
theorem floor_zero_saving_NEGATIVE
    (ha0 : ∀ i, savingCD p g t z i = 0)
    (hV : legacyBaseCD p t z ≠ 0) :
    (successorCD p g t z).x = z.x
      ∧ earnedFloorCD p g t z = 0 := by
  have hS : aggregateSavingCD p g t z = 0 := by
    simp [aggregateSavingCD, ha0]
  constructor
  · funext i
    simp only [successorCD, ha0, Finset.sum_const_zero,
      CanonicalJointTuple.postIssuanceShares]
    simp [hV]
  · simp [earnedFloorCD, hS]

omit [Fintype J] in
/-- NEGATIVE, single holder, dropping `2 ≤ card I`: the
sole holder's successor share is `1`, so no positive floor
bound `x' ≤ 1 - floorRule` can hold. Contestability floors
need at least two holders; the earned floor formula
correctly collapses to zero at `card I = 1`. -/
theorem floor_single_holder_NEGATIVE
    (hcard : Fintype.card I = 1) (i : I)
    (hx : ∑ j, z.x j = 1)
    (hden : legacyBaseCD p t z
      + aggregateSavingCD p g t z ≠ 0)
    (hf : 0 < g.floorRule) :
    (successorCD p g t z).x i = 1
      ∧ ¬ (successorCD p g t z).x i ≤ 1 - g.floorRule := by
  have hsum := successor_x_sumCD p g t z hx hden
  have hone : ∑ j, (successorCD p g t z).x j
      = (successorCD p g t z).x i := by
    rw [Finset.sum_eq_single i]
    · intro b _ hb
      exfalso
      have : Subsingleton I :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hb (Subsingleton.elim b i)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hx1 : (successorCD p g t z).x i = 1 := by
    rw [← hsum, hone]
  exact ⟨hx1, by rw [hx1]; linarith⟩

omit [Fintype J] [Nonempty I] in
/-- NEGATIVE, residual inert fields: `base.floorRule` and
`base.techAc` are still read by nothing in the connected
economy. Changing either changes no output, income, saving
or successor. The operational floor is
`Policy.floorRule`; the Stage 1803 field of the same name
remains declared-but-unused registry debt. -/
theorem base_floor_techAc_inert_NEGATIVE (r s : ℝ) :
    outputCD { p with base :=
        { p.base with floorRule := r, techAc := s } } t z
      = outputCD p t z
    ∧ (∀ i, incomeCD { p with base :=
          { p.base with floorRule := r, techAc := s } } t z i
        = incomeCD p t z i)
    ∧ successorCD { p with base :=
          { p.base with floorRule := r, techAc := s } } g t z
        = successorCD p g t z := by
  exact ⟨rfl, fun _ => rfl, rfl⟩

end Connect1811_1812

#print axioms Connect1811_1812.headline_PARTIAL
#print axioms Connect1811_1812.headline_witness
#print axioms Connect1811_1812.floor_boundCD
#print axioms Connect1811_1812.goods_fiscal_accountingCD
#print axioms Connect1811_1812.path_simplexCD
#print axioms Connect1811_1812.essential_compute_NEGATIVE
#print axioms Connect1811_1812.floor_zero_saving_NEGATIVE
#print axioms Connect1811_1812.floor_single_holder_NEGATIVE
#print axioms Connect1811_1812.base_floor_techAc_inert_NEGATIVE
#print axioms Connect1811_1812.fiscal_balance_bridgeCD
