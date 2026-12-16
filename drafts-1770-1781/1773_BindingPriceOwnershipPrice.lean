/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares
import EndogenousFactorPriceClearing
import TransversalityNoBubble

/-!
# Binding price and ownership price in the tuple (Stage 1773)

Separate draft in `drafts-1770-residual-closure/`; not integrated
into the formal library and not published. This stage attacks
residual 3 of `RESIDUAL_FEASIBILITY_AUDIT.md` (binding price in
tuple plus ownership-price level, class A with a class C
sub-boundary), with residual 2's `κ` wording folded in as the
roadmap directs. Stage 1770 is being drafted in parallel, so this
file carries the audit's canonical specification itself, in its
own namespace: `Primitives` supplied only (including the `κ`
normalisation level, a named primitive), every outcome (`s`,
`kappa`, `m`, `p`, `w`, `ph`, shares, ballot, retained, floor,
ESC, sector) a `JointState` coordinate constrained by
`JointEquilibrium`, never a primitive field. In particular `ph`
is not a parameter field anywhere in this file.

**Results.** `binding_price_in_tuple_PARTIAL`: at any canonical
state with positive capital, the price/wage/compute/sector
coordinates can be taken to be the Stage 1320 endogenous clearing
tuple at that capital — price floored at unit cost, slack-or-
binding regime disjunction with rent sign — composing
`endogenous_clearing_exists`, `clearing_price_floor` and
`clearing_regimes`, with all other coordinates unchanged.
`price_unique_in_tuple`: two states at the same capital satisfying
the price leg have identical price coordinates and compute
quantities, composing `clearing_price_unique`; the binding price
in the tuple is therefore determined, not chosen.
`ph_clearing_yield`: the ownership price coordinate clears the
claim market, `ph * newClaims = lam * (s * output)`, aggregate
non-labour income equals the dividend pool, and dividend yield is
the pool over `ph`. `kappa_mod_scale_normalised`: the `kappa`
coordinate is patience ratios times the normalisation level, and
rescaling `kappa` leaves the ownership successor unchanged.

**Built on.** Stage 1320 `EndogenousFactorPriceClearing`:
`endogenous_clearing_exists`, `clearing_price_floor`,
`clearing_regimes`, `clearing_price_unique`, `witness_clearing`,
`witness_unit_cost` (signatures as composed in Stages
1687/1688/1693); Stage 1272
`TransversalityNoBubble.bubble_without_tvc` (NEGATIVE, as in
Stages 1684/1694); Stage 909 `ConstrainedShares.saveStep` with
the Stage 1677 scale-invariance argument; Stages 1678/1679
normalisation discipline for the `kappa` leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience, technology `A α γ`, depreciation, rule parameters, endowments, compute technology `q a`, capacity `cap`, `kappaNorm` level | Supplied primitives only |
| Binding/slack clearing price `p`, wage `w`, compute `Kc`, sector allocation at a state | Derived, composing Stage 1320; uniqueness derived |
| `ph`, claim-market clearing, dividend yield, aggregate `m` | Derived from the legs |
| `kappa` ratios; `kappa` level given `kappaNorm` | Derived; level itself is the named normalisation primitive |
| `kappa` level from successor shares alone; `ph` from dividends alone | Not derived; NEGATIVE boundaries below |
| Price path along a full equilibrium path; identification with Stage 1770/1771 modules | Not claimed; integration |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: patience
profiles `(1, 2)` and `(2, 4)` give the identical saving step, so
successor shares never pin the `kappa` level (residual 2, class
C). `dividends_not_pin_ph_NEGATIVE`: a positive zero-dividend
bubble price satisfies the pricing recursion and violates
transversality (Stage 1272), so dividends alone do not pin `ph`;
claim clearing plus the fundamental leg in this tuple does.

**Non-vacuity.** `witness_concrete`: Stage 1320 binding clearing
at price `2` strictly above unit cost `1`, rent `1/4` — the pin
is not the general price, inside this stage's price leg.

**Status: PARTIAL.** The binding price is in the tuple at a state,
unique there, and `ph`/`kappa` have exactly the derived-or-
normalised status the audit requires. What remains is carrying
the price leg along a whole dated equilibrium path (existence is
Stage 1771 with the slack leg; replacing that leg pathwise is
integration work), the fundamental `ph` leg is stated at total
claims normalised to one rather than derived from a pricing
recursion with transversality on this tuple, and the
specification must still be identified with Stage 1770's module.

**Not claimed.** Binding price at every date of the Stage 1771
path; bubble-free valuation on this tuple; `kappa` level or `ph`
level beyond the stated normalisation/fundamental legs.

**Kill criterion.** If `ph` or the clearing price has to enter as
a parameter field of the tuple rather than a clearing output, or
the normalisation level is presented as derived from shares, this
stage is not closed and stays PARTIAL.
-/

namespace BindingPriceOwnershipPrice

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty κ]

/-- Supplied primitives only: patience, technology, depreciation,
institutional rule parameters, endowments, compute technology and
capacity. No outcome coordinate (`s`, `kappa`, `m`, `p`, `w`, `ph`,
successor shares, ballot, retained, floor, ESC balances, sector
allocations) is a field of this record. -/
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
  kappaNorm : ℝ

/-- Canonical dated joint state. Every outcome is a coordinate
here, constrained by `JointEquilibrium`, never supplied through
`Primitives`. -/
structure JointState (I κ J : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ
  s : ℝ
  kappa : I → ℝ
  m : I → ℝ
  p : κ → ℝ
  w : ℝ
  ph : ℝ
  retained : ℝ
  floor : ℝ
  ballot : I → ℝ
  esc : I → ℝ
  sector : J → ℝ

/-- Distribution-weighted aggregate patience at shares `x`. -/
def aggPatience (par : Primitives I κ J) (x : I → ℝ) : ℝ :=
  ∑ i, x i * par.β i

/-- The dated derived aggregate saving share: the Stage 1117/1177
share form at aggregate patience. A function of the current
distribution and capital, not a supplied constant. -/
noncomputable def sOf (par : Primitives I κ J) (K : ℝ) (x : I → ℝ) : ℝ :=
  par.α * aggPatience par x
    - (1 - aggPatience par x) * (1 - par.δ) * K / (par.A * K)

/-- Dividend pool at capital `K`: the capital share of output,
distributed by ownership shares into the `m` coordinate. -/
def dividendPool (par : Primitives I κ J) (K : ℝ) : ℝ :=
  par.α * (par.A * K)

/-- Binding-price leg: the price coordinate is the Stage 1320
clearing price at this state's capital, with wage, compute
quantity and sector allocation read off the same clearing tuple.
The unit-cost pin is only its slack cell. -/
def PriceLeg (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  ∃ P w r C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
    (∀ k, z.p k = P) ∧
    EndogenousFactorPriceClearing.FactorPriceClearing par.A par.α
      par.γ z.K par.Lbar par.q par.a par.cap w r P C cons invG
      Mh alloc ∧
    z.w = w ∧ z.Kc = C ∧ z.sector = alloc

/-- State legs at one date: every outcome coordinate is pinned by
primitives and the current `(K, x)`. The `kappa` leg states
residual 2 exactly: fractions are proportional to patience
(ratios derived) with level fixed only by the normalisation
primitive `kappaNorm`. -/
def StateLegs (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  0 < z.K ∧
  (∀ i, 0 < z.x i) ∧
  (∑ i, z.x i) = 1 ∧
  z.ballot = z.x ∧
  (∃ c : ℝ, 0 < c ∧ ∀ i, z.kappa i = c * par.β i) ∧
  (∑ i, z.kappa i) = par.kappaNorm ∧
  z.s = sOf par z.K z.x ∧
  (∀ i, z.m i = z.x i * dividendPool par z.K) ∧
  PriceLeg par z ∧
  z.ph = dividendPool par z.K ∧
  z.retained = par.retainedRate * dividendPool par z.K ∧
  z.floor = par.floorRate * (par.A * z.K) ∧
  (∀ i, z.esc i = z.x i * z.retained)

/-- Canonical dated joint equilibrium: state legs at every date,
capital accumulation at the dated derived share, ownership
successor by the saving step at the derived fractions, and the
primitive endowment as initial state. -/
def JointEquilibrium (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) : Prop :=
  (∀ t, StateLegs par (z t)) ∧
  (∀ t, (z (t + 1)).K
    = (1 - par.δ) * (z t).K + (z t).s * (par.A * (z t).K)) ∧
  (∀ t, (z (t + 1)).x
    = ConstrainedShares.saveStep (z t).kappa (z t).x) ∧
  (z 0).K = par.K0 ∧
  (z 0).x = par.x0


/-- New ownership claims issued at the state: issuance-financed
saving over the claim price. A derived quantity, not a coordinate
anyone supplies. -/
noncomputable def newClaims (par : Primitives I κ J)
    (z : JointState I κ J) : ℝ :=
  par.lam * (z.s * (par.A * z.K)) / z.ph

/-- Dividend yield at the ownership price coordinate. -/
noncomputable def dividendYield (par : Primitives I κ J)
    (z : JointState I κ J) : ℝ :=
  dividendPool par z.K / z.ph

omit [Fintype I] [Nonempty I] in
open EndogenousFactorPriceClearing in
/-- **Headline (PARTIAL).** The binding clearing price is in the
tuple: at positive capital the price, wage, compute and sector
coordinates are the Stage 1320 clearing tuple at that capital,
floored at unit cost, in the slack or binding regime, all other
coordinates unchanged. -/
theorem binding_price_in_tuple_PARTIAL (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hLbar : 0 < par.Lbar)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hcap : ∀ j, 0 ≤ par.cap j) (hcapPos : 0 < ∑ j, par.cap j)
    (z : JointState I κ J) (hK : 0 < z.K) :
    ∃ z' : JointState I κ J,
      z'.K = z.K ∧ z'.x = z.x ∧ z'.s = z.s ∧ z'.kappa = z.kappa
      ∧ z'.m = z.m ∧ z'.ballot = z.ballot ∧ z'.ph = z.ph
      ∧ z'.retained = z.retained ∧ z'.floor = z.floor
      ∧ z'.esc = z.esc ∧ PriceLeg par z'
      ∧ JointComputeFactorChoice.unitCost par.q par.a
          ≤ z'.p (Classical.arbitrary κ)
      ∧ ((z'.p (Classical.arbitrary κ)
            = JointComputeFactorChoice.unitCost par.q par.a
          ∧ (z'.p (Classical.arbitrary κ)
              - JointComputeFactorChoice.unitCost par.q par.a)
              * z'.Kc = 0
          ∧ z'.Kc ≤ ∑ j, par.cap j)
        ∨ (JointComputeFactorChoice.unitCost par.q par.a
            < z'.p (Classical.arbitrary κ)
          ∧ (∀ j, z'.sector j = par.cap j)
          ∧ z'.Kc = ∑ j, par.cap j
          ∧ 0 < (z'.p (Classical.arbitrary κ)
              - JointComputeFactorChoice.unitCost par.q par.a)
              * z'.Kc)) := by
  obtain ⟨w, r, P, C, cons, invG, Mh, alloc, hclear, -, -⟩ :=
    endogenous_clearing_exists par.A par.α par.γ z.K par.Lbar
      par.q par.a par.cap hA hK hLbar hγ hγ1 huc hcap hcapPos
  refine ⟨{ z with p := fun _ => P, w := w, Kc := C, sector := alloc },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨P, w, r, C, cons, invG, Mh, alloc, fun k => rfl,
      hclear, rfl, rfl, rfl⟩,
    clearing_price_floor par.A par.α par.γ z.K par.Lbar par.q
      par.a par.cap w r P C cons invG Mh alloc hA hK hLbar hγ
      hclear, ?_⟩
  rcases clearing_regimes par.A par.α par.γ z.K par.Lbar par.q
      par.a par.cap w r P C cons invG Mh alloc hA hK hLbar hγ
      hclear with ⟨hP, hrent, hCle⟩ | ⟨hP, halloc, hCeq, hrent⟩
  · exact Or.inl ⟨hP, hrent, hCle⟩
  · exact Or.inr ⟨hP, halloc, hCeq, hrent⟩

omit [Fintype I] [Nonempty I] [Nonempty κ] in
open EndogenousFactorPriceClearing in
/-- **Price uniqueness in the tuple.** Two states at the same
capital satisfying the price leg have the same price coordinate
and compute quantity (Stage 1320 composed): the binding price is
determined by primitives and capital, not chosen. -/
theorem price_unique_in_tuple (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hLbar : 0 < par.Lbar)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    {z z' : JointState I κ J} (hK : 0 < z.K) (hKeq : z'.K = z.K)
    (hz : PriceLeg par z) (hz' : PriceLeg par z') :
    z.p = z'.p ∧ z.Kc = z'.Kc := by
  obtain ⟨P, w, r, C, cons, invG, Mh, alloc, hp, hclear, -, hKc,
    -⟩ := hz
  obtain ⟨P', w', r', C', cons', invG', Mh', alloc', hp', hclear',
    -, hKc', -⟩ := hz'
  rw [hKeq] at hclear'
  obtain ⟨hP, hC, -⟩ := clearing_price_unique par.A par.α par.γ
    z.K par.Lbar par.q par.a par.cap w r P C cons invG Mh alloc
    w' r' P' C' cons' invG' Mh' alloc' hA hK hLbar hγ hγ1 huc
    hclear hclear'
  exact ⟨funext fun k => by rw [hp k, hp' k, hP],
    by rw [hKc, hKc', hC]⟩

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Ownership price clearing and yield.** At a state satisfying
the legs, `ph` is positive, clears the claim market against
issuance-financed derived saving, aggregate non-labour income is
the dividend pool, and yield is pool over price. -/
theorem ph_clearing_yield (par : Primitives I κ J)
    (hA : 0 < par.A) (hα : 0 < par.α)
    {z : JointState I κ J} (hz : StateLegs par z) :
    0 < z.ph ∧ z.ph * newClaims par z
        = par.lam * (z.s * (par.A * z.K))
      ∧ (∑ i, z.m i) = dividendPool par z.K
      ∧ dividendYield par z = 1 := by
  obtain ⟨hK, -, hxsum, -, -, -, -, hm, -, hph, -, -, -⟩ := hz
  have hphpos : 0 < z.ph := by
    rw [hph]
    unfold dividendPool
    exact mul_pos hα (mul_pos hA hK)
  refine ⟨hphpos, ?_, ?_, ?_⟩
  · unfold newClaims
    exact mul_div_cancel₀ _ hphpos.ne'
  · calc (∑ i, z.m i) = ∑ i, z.x i * dividendPool par z.K :=
          Finset.sum_congr rfl fun i _ => hm i
      _ = (∑ i, z.x i) * dividendPool par z.K := by rw [Finset.sum_mul]
      _ = dividendPool par z.K := by rw [hxsum, one_mul]
  · unfold dividendYield
    rw [← hph]
    exact div_self hphpos.ne'

omit [Nonempty I] [Nonempty κ] [DecidableEq J] in
/-- **`κ` modulo scale, level by normalisation.** The fractions
are patience ratios at the normalisation level, and rescaling
them leaves the ownership successor unchanged: ratios are
derived, the level is exactly the named primitive. -/
theorem kappa_mod_scale_normalised (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z)
    (hβsum : (∑ i, par.β i) ≠ 0) :
    (∀ i, z.kappa i
      = par.kappaNorm * par.β i / (∑ j, par.β j))
    ∧ ∀ c : ℝ, c ≠ 0 →
        ConstrainedShares.saveStep (fun i => c * z.kappa i) z.x
          = ConstrainedShares.saveStep z.kappa z.x := by
  obtain ⟨-, -, -, -, ⟨c, -, hkappa⟩, hsum, -, -, -, -, -, -, -⟩ :=
    hz
  have hc : c = par.kappaNorm / (∑ j, par.β j) := by
    have hcsum : c * (∑ i, par.β i) = par.kappaNorm := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hkappa i).symm
    field_simp
    linarith [hcsum]
  refine ⟨fun i => by rw [hkappa i, hc]; ring, fun c hc => ?_⟩
  funext i
  unfold ConstrainedShares.saveStep
  have hden : (∑ j, c * z.kappa j * z.x j)
      = c * ∑ j, z.kappa j * z.x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hden]
  field_simp

/-- **NEGATIVE (residual 2).** Distinct patience levels `(1, 2)`
and `(2, 4)` give the identical saving step at equal shares:
successor shares do not identify the `kappa` level. -/
theorem kappa_level_not_identified_NEGATIVE :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
      ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 1 else 2)
        (fun _ => 1 / 2)
      = ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 2 else 4)
          (fun _ => 1 / 2) := by
  refine ⟨fun h => by
    have := congrFun h 0
    norm_num at this, ?_⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- **NEGATIVE.** Dividends alone do not pin `ph`: a positive
zero-dividend bubble satisfies the pricing recursion and violates
transversality (Stage 1272 composed). -/
theorem dividends_not_pin_ph_NEGATIVE :
    FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) := by
  obtain ⟨h1, h2, -, -⟩ := TransversalityNoBubble.bubble_without_tvc
    (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨h1, h2⟩

/-- **Non-vacuity witness.** Binding clearing at price `2` above
unit cost `1`, rent `1/4` (Stage 1320): the pin is not general. -/
theorem witness_concrete :
    EndogenousFactorPriceClearing.FactorPriceClearing 2 (1 / 4)
        (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ))
      ∧ JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) < 2
      ∧ (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4) = 1 / 4 :=
  ⟨EndogenousFactorPriceClearing.witness_clearing.1,
    by rw [EndogenousFactorPriceClearing.witness_unit_cost]
       norm_num,
    EndogenousFactorPriceClearing.witness_clearing.2.2.1⟩

end BindingPriceOwnershipPrice

#print axioms BindingPriceOwnershipPrice.binding_price_in_tuple_PARTIAL
#print axioms BindingPriceOwnershipPrice.price_unique_in_tuple
#print axioms BindingPriceOwnershipPrice.ph_clearing_yield
#print axioms BindingPriceOwnershipPrice.kappa_mod_scale_normalised
#print axioms
  BindingPriceOwnershipPrice.kappa_level_not_identified_NEGATIVE
#print axioms BindingPriceOwnershipPrice.dividends_not_pin_ph_NEGATIVE
#print axioms BindingPriceOwnershipPrice.witness_concrete
