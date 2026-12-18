/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernmentPolicyConditioned1812
import KappaCompatibilityAudit

/-!
# Connect bridge: Stage 1812 policy fed into ownership, investment
# and goods accounting on the same dated state (PARTIAL)

Stage 1812 (`GovernmentPolicyConditioned1812`) conditions
household disposable income, saving and consumption on a
specified policy and balances the public budget, but states
plainly that policy "does not yet feed back into Stage 1803
production, prices, sector entry or ownership successor", and
that `Policy.floorRule` is inert. The Stage 1810 ownership
successor therefore still allocates new shares by pre-policy
saving amounts, while Stage 1812 households save out of
disposable income: two different saving vectors at the same
state, unjoined.

This file implements the missing join as an explicit proposed
successor, labelled PARTIAL because adopting it is a modelling
decision for the programme, not a theorem about the existing
Stage 1803 successor:

* `policySuccessor` is the Stage 1803 successor with exactly
  one change: saving amounts are the Stage 1812 derived
  policy saving amounts (log-regime optimum on disposable
  income), so aggregate policy saving funds policy investment
  `policyInvestment = aggregatePolicySaving + retained`, the
  claim price is `policyClaimPrice = aggregatePolicySaving /
  policyInvestment`, capital successors split policy investment
  by `invShareK`, and ownership successor shares are
  `postIssuanceShares (legacyValue + retained) lam
  (policySaving) x`;
* at zero tax and zero transfers the join recovers the Stage
  1803 successor exactly (`policySuccessor_no_policy`), so the
  proposal is a conservative extension, not a new economy;
* successor shares are nonnegative and sum to one under the
  named domain, composing Stage 1791
  `KappaCompatibilityAudit.postIssuanceShares_sum`; simplex
  preservation iterates along a dated policy path;
* goods accounting closes with the public budget at the same
  state: private policy consumption plus policy investment
  plus public investment equals output plus endowments minus
  the public balance, composing Stage 1803 `goods_accounting`
  and Stage 1812 `aggregate_disposable` / `policy_budget`. At
  a balanced public budget (`publicBalance = 0`, as at the
  Stage 1812 witness) private plus public uses exhaust output
  plus endowments exactly. The fiscal leg and the goods leg
  are the same identity, not conjoined tuples.

Supplied vs derived. Supplied: the policy vector itself
(Model A specified policy; endogenous policy choice remains
OPEN), public state and depreciation, and the named domain
hypotheses (nonnegative disposable incomes, shares, legacy
base; mixing in `[0,1]`; positive post-issuance base).
Derived at the same state: disposable income, policy saving
and consumption (Stage 1812 log optimum), aggregate policy
saving, policy investment, claim price and its clearing,
successor capitals and shares, goods/public-budget identity.
Not claimed: endogenous policy choice, firm response, sector
entry or production feedback (output and wage are still the
Stage 1803 functions of the pre-policy state), contestability
enforcement by `floorRule` (still inert, proved below for the
policy successor too), general equilibrium existence under
policy, Euler pricing. Counts unchanged: 0 closed-conditional,
2 NEGATIVE-bounded, 10 PARTIAL.

Four tests. Witness: `witness_concrete` at the Stage
1810/1812 heterogeneous witness: aggregate policy saving
`43/75`, policy investment `397/300`, claim price `172/397`,
successor capital `697/600`, successor share of holder `0`
equal to `2007/2788`, public balance `0`, goods identity
exhausting output `3`. NEGATIVE: `policy_feedback_NEGATIVE`
shows the pre-policy Stage 1803 successor share `23/32`
differs from the policy successor share `2007/2788`, so
quoting Stage 1812 saving with Stage 1810 shares mixes two
saving vectors; `floorRule_still_inert_NEGATIVE` drops no
hypothesis and shows the floor field still changes nothing.
Composition: Stage 1812 `policy_budget`,
`aggregate_disposable`, `headline_witness`; Stage 1803
`goods_accounting`; Stage 1791 `postIssuanceShares_sum`.
Hollow: every derived coordinate is a named function of
primitives, state and policy; the only new definitions are
the aggregate, investment, price and successor displayed
above, and the no-policy recovery theorem pins them to the
existing successor.
-/

namespace Join1812PolicyOwnership

open ConstructiveDatedEconomy1803
open GovernmentPolicyConditioned1812
open JointMarketOwnershipBalance1810

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
variable (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
  (g : Policy I)

/-- Aggregate derived policy saving at the dated state. -/
noncomputable def aggregatePolicySaving : ℝ :=
  ∑ i, policySaving par t z g i

/-- Policy investment: aggregate policy saving plus retained
earnings, the Stage 1803 investment formula at policy saving. -/
noncomputable def policyInvestment : ℝ :=
  aggregatePolicySaving par t z g + retained par t z

/-- Policy claim price: aggregate policy saving over policy
investment, positive regime only. -/
noncomputable def policyClaimPrice : ℝ :=
  aggregatePolicySaving par t z g / policyInvestment par t z g

/-- Proposed policy successor: Stage 1803 successor with
policy saving amounts in investment and share allocation. -/
noncomputable def policySuccessor : DatedState I where
  K := (1 - par.delta) * z.K
    + par.invShareK * policyInvestment par t z g
  Kc := (1 - par.deltaC) * z.Kc
    + (1 - par.invShareK) * policyInvestment par t z g
  x := CanonicalJointTuple.postIssuanceShares
    (legacyValue par z + retained par t z) par.lam
    (policySaving par t z g) z.x

omit [Fintype J] [Nonempty I] in
/-- No-policy recovery: zero tax and zero transfers give the
Stage 1803 saving amounts and successor exactly. -/
theorem policySaving_no_policy (i : I) :
    policySaving par t z
        { g with taxRate := 0, transfer := fun _ => 0 } i
      = savingAmount par t z i := by
  simp [policySaving, disposableIncome, savingAmount]

omit [Fintype J] [Nonempty I] in
theorem policySuccessor_no_policy :
    policySuccessor par t z
        { g with taxRate := 0, transfer := fun _ => 0 }
      = successor par t z := by
  have hsave : policySaving par t z
        { g with taxRate := 0, transfer := fun _ => 0 }
      = savingAmount par t z :=
    funext fun i => policySaving_no_policy par t z g i
  have hagg : aggregatePolicySaving par t z
        { g with taxRate := 0, transfer := fun _ => 0 }
      = aggregateSaving par t z := by
    simp [aggregatePolicySaving, aggregateSaving, hsave]
  simp only [policySuccessor, successor, policyInvestment,
    investment, invK, invC, hagg, hsave]

omit [Fintype J] [Nonempty I] in
/-- Policy saving is nonnegative on the named domain:
nonnegative patience and disposable income. -/
theorem policySaving_nonneg (i : I)
    (hbeta : 0 ≤ par.beta i)
    (hy : 0 ≤ disposableIncome par t z g i) :
    0 ≤ policySaving par t z g i := by
  unfold policySaving saveRate
  apply mul_nonneg _ hy
  apply div_nonneg hbeta
  linarith

omit [Fintype J] in
/-- Successor shares nonnegative on the named domain. -/
theorem policySuccessor_x_nonneg (i : I)
    (hV : 0 ≤ legacyValue par z + retained par t z)
    (ha : ∀ j, 0 ≤ policySaving par t z g j)
    (hx : ∀ j, 0 ≤ z.x j)
    (hlam0 : 0 ≤ par.lam) (hlam1 : par.lam ≤ 1)
    (hden : 0 < legacyValue par z + retained par t z
      + aggregatePolicySaving par t z g) :
    0 ≤ (policySuccessor par t z g).x i := by
  have hS : 0 ≤ aggregatePolicySaving par t z g :=
    Finset.sum_nonneg fun j _ => ha j
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  show 0 ≤ ((legacyValue par z + retained par t z) * z.x i
      + par.lam * policySaving par t z g i
      + (1 - par.lam) * aggregatePolicySaving par t z g
        / (Fintype.card I : ℝ))
    / (legacyValue par z + retained par t z
      + aggregatePolicySaving par t z g)
  apply div_nonneg _ hden.le
  have h1 : 0 ≤ (legacyValue par z + retained par t z) * z.x i :=
    mul_nonneg hV (hx i)
  have h2 : 0 ≤ par.lam * policySaving par t z g i :=
    mul_nonneg hlam0 (ha i)
  have h3 : 0 ≤ (1 - par.lam)
        * aggregatePolicySaving par t z g
        / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hS) hcard.le
  linarith

omit [Fintype J] in
/-- Successor shares sum to one, composing Stage 1791
`postIssuanceShares_sum`. -/
theorem policySuccessor_x_sum (hx : ∑ i, z.x i = 1)
    (hden : legacyValue par z + retained par t z
      + aggregatePolicySaving par t z g ≠ 0) :
    ∑ i, (policySuccessor par t z g).x i = 1 :=
  KappaCompatibilityAudit.postIssuanceShares_sum hx hden

omit [Fintype J] [Nonempty I] in
/-- Claim price clearing and bound in the positive regime. -/
theorem policyClaimPrice_clearing
    (hI : policyInvestment par t z g ≠ 0) :
    policyClaimPrice par t z g * policyInvestment par t z g
      = aggregatePolicySaving par t z g := by
  simp [policyClaimPrice, div_mul_cancel₀ _ hI]

omit [Fintype J] [Nonempty I] in
theorem policyClaimPrice_lt_one
    (hS : 0 < aggregatePolicySaving par t z g)
    (hR : 0 < retained par t z) :
    policyClaimPrice par t z g < 1 := by
  have hI : 0 < policyInvestment par t z g := by
    simp [policyInvestment]; linarith
  rw [policyClaimPrice, div_lt_one hI]
  simp only [policyInvestment]; linarith

omit [Fintype J] in
/-- **Goods and public budget are one identity at the same
state.** Private policy consumption plus policy investment
plus public investment equals output plus endowments minus
the public balance. Composes Stage 1803 `goods_accounting`
with Stage 1812 `aggregate_disposable` and `policy_budget`. -/
theorem goods_public_identity (hx : ∑ i, z.x i = 1) :
    (∑ i, policyConsumption par t z g i)
      + policyInvestment par t z g + g.publicInvestment
      = output par t z + ∑ i, par.endowment t i
        - publicBalance par t z g := by
  have hgoods := goods_accounting par t z hx
  have hagg := aggregate_disposable par t z g
  have hcons : ∑ i, policyConsumption par t z g i
      = ∑ i, disposableIncome par t z g i
        - aggregatePolicySaving par t z g := by
    simp only [aggregatePolicySaving, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := policy_budget par t z g i
    linarith [h]
  have hcons0 : ∑ i, consumption par t z i
      = ∑ i, income par t z i - aggregateSaving par t z := by
    simp [consumption, aggregateSaving, Finset.sum_sub_distrib]
  simp only [policyInvestment, investment, publicBalance] at *
  linarith [hgoods, hagg, hcons, hcons0]

omit [Fintype J] in
/-- Balanced-budget corollary: at `publicBalance = 0`, private
plus public uses exhaust output plus endowments. -/
theorem goods_exhaustion_of_balanced (hx : ∑ i, z.x i = 1)
    (hbal : publicBalance par t z g = 0) :
    (∑ i, policyConsumption par t z g i)
      + policyInvestment par t z g + g.publicInvestment
      = output par t z + ∑ i, par.endowment t i := by
  rw [goods_public_identity par t z g hx, hbal, sub_zero]

/-- Dated policy path: iterate the policy successor under a
dated policy sequence. -/
noncomputable def policyPath (par : DatedPrimitives I J)
    (g : ℕ → Policy I) (z0 : DatedState I) : ℕ → DatedState I
  | 0 => z0
  | t + 1 => policySuccessor par t (policyPath par g z0 t) (g t)

omit [Fintype J] [Nonempty I] in
theorem policyPath_zero (par : DatedPrimitives I J)
    (g : ℕ → Policy I) (z0 : DatedState I) :
    policyPath par g z0 0 = z0 := rfl

omit [Fintype J] [Nonempty I] in
theorem policyPath_succ (par : DatedPrimitives I J)
    (g : ℕ → Policy I) (z0 : DatedState I) (t : ℕ) :
    policyPath par g z0 (t + 1)
      = policySuccessor par t (policyPath par g z0 t) (g t) := rfl

omit [Fintype J] in
/-- Simplex preservation along the dated policy path under the
named per-date domain. -/
theorem policyPath_simplex (par : DatedPrimitives I J)
    (g : ℕ → Policy I) (z0 : DatedState I)
    (hx0 : ∀ i, 0 ≤ z0.x i) (hsum0 : ∑ i, z0.x i = 1)
    (hV : ∀ t, 0 ≤ legacyValue par (policyPath par g z0 t)
      + retained par t (policyPath par g z0 t))
    (ha : ∀ t j, 0 ≤ policySaving par t
      (policyPath par g z0 t) (g t) j)
    (hlam0 : 0 ≤ par.lam) (hlam1 : par.lam ≤ 1)
    (hden : ∀ t, 0 < legacyValue par (policyPath par g z0 t)
      + retained par t (policyPath par g z0 t)
      + aggregatePolicySaving par t (policyPath par g z0 t)
          (g t)) :
    ∀ t, (∀ i, 0 ≤ (policyPath par g z0 t).x i)
      ∧ ∑ i, (policyPath par g z0 t).x i = 1 := by
  intro t
  induction t with
  | zero => exact ⟨hx0, hsum0⟩
  | succ t ih =>
    rw [policyPath_succ]
    refine ⟨fun i => policySuccessor_x_nonneg par t
        (policyPath par g z0 t) (g t) i (hV t) (ha t) ih.1
        hlam0 hlam1 (hden t), ?_⟩
    exact policySuccessor_x_sum par t (policyPath par g z0 t)
      (g t) ih.2 (ne_of_gt (hden t))

/-- **Witness.** Stage 1810/1812 heterogeneous witness under
the Stage 1812 witness policy, exact values, with the public
balance zero leg composed from Stage 1812
`headline_witness` and goods exhaustion at output `3`. -/
theorem witness_concrete :
    aggregatePolicySaving witnessPar1810 0 witnessState1810
        witnessPolicy = 43 / 75
    ∧ policyInvestment witnessPar1810 0 witnessState1810
        witnessPolicy = 397 / 300
    ∧ policyClaimPrice witnessPar1810 0 witnessState1810
        witnessPolicy = 172 / 397
    ∧ (policySuccessor witnessPar1810 0 witnessState1810
        witnessPolicy).K = 697 / 600
    ∧ (policySuccessor witnessPar1810 0 witnessState1810
        witnessPolicy).x 0 = 2007 / 2788
    ∧ publicBalance witnessPar1810 0 witnessState1810
        witnessPolicy = 0
    ∧ (∑ i, policyConsumption witnessPar1810 0
          witnessState1810 witnessPolicy i)
        + policyInvestment witnessPar1810 0 witnessState1810
            witnessPolicy + witnessPolicy.publicInvestment
        = 3 := by
  have hbal := GovernmentPolicyConditioned1812.headline_witness
    |>.2.2.1
  have hgoods := goods_exhaustion_of_balanced witnessPar1810 0
    witnessState1810 witnessPolicy
    (by norm_num [Fin.sum_univ_two, witnessState1810]) hbal
  refine ⟨?_, ?_, ?_, ?_, ?_, hbal, ?_⟩ <;>
    norm_num [aggregatePolicySaving, policyInvestment,
      policyClaimPrice, policySuccessor, policySaving,
      disposableIncome, saveRate, income, nonLabourIncome, wage,
      labour, dividend, retained, profit, output, legacyValue,
      CanonicalJointTuple.postIssuanceShares, Fin.sum_univ_two,
      witnessPar1810, witnessState1810, witnessPolicy] at hgoods ⊢
  · linarith [hgoods]

/-- **NEGATIVE: two saving vectors, two successors.** At the
witness the pre-policy Stage 1803 successor share of holder
`0` is `23/32`, the policy successor share is `2007/2788`.
Stage 1812 saving quoted with Stage 1810 shares is a mixed
tuple; the join above is the correction, and adopting it is
a modelling decision. -/
theorem policy_feedback_NEGATIVE :
    (successor witnessPar1810 0 witnessState1810).x 0 = 23 / 32
    ∧ (policySuccessor witnessPar1810 0 witnessState1810
        witnessPolicy).x 0 = 2007 / 2788
    ∧ (successor witnessPar1810 0 witnessState1810).x 0
        ≠ (policySuccessor witnessPar1810 0 witnessState1810
            witnessPolicy).x 0 := by
  have hpol := witness_concrete.2.2.2.2.1
  have hpre : (successor witnessPar1810 0 witnessState1810).x 0
      = 23 / 32 := by
    norm_num [successor, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained, profit,
      output, legacyValue, aggregateSaving,
      CanonicalJointTuple.postIssuanceShares, Fin.sum_univ_two,
      witnessPar1810, witnessState1810]
  exact ⟨hpre, hpol, by rw [hpre, hpol]; norm_num⟩

omit [Fintype J] [Nonempty I] in
/-- **NEGATIVE: floor rule still inert.** Replacing
`floorRule` changes neither the policy successor nor the
policy claim price. A declared floor is not contestability
enforcement in this join either. -/
theorem floorRule_still_inert_NEGATIVE (r : ℝ) :
    policySuccessor par t z { g with floorRule := r }
      = policySuccessor par t z g
    ∧ policyClaimPrice par t z { g with floorRule := r }
      = policyClaimPrice par t z g :=
  ⟨rfl, rfl⟩

end Join1812PolicyOwnership

#print axioms Join1812PolicyOwnership.policySuccessor_no_policy
#print axioms Join1812PolicyOwnership.policySuccessor_x_nonneg
#print axioms Join1812PolicyOwnership.policySuccessor_x_sum
#print axioms Join1812PolicyOwnership.goods_public_identity
#print axioms Join1812PolicyOwnership.policyPath_simplex
#print axioms Join1812PolicyOwnership.witness_concrete
#print axioms Join1812PolicyOwnership.policy_feedback_NEGATIVE
#print axioms Join1812PolicyOwnership.floorRule_still_inert_NEGATIVE
