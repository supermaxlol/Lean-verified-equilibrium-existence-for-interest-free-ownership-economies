/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGrowth

/-!
# Growth that people choose from a menu

`CoreGrowth` proves the loop for a growing economy, and records as a limit:
"Growth is given. Nobody chooses it and no research makes it." This file takes
the first half of that limit. People are offered a menu of skill-growth
factors and choose the fastest on it. The chosen factor is then the growth of
the economy, and the loop is proved at the chosen rate.

The reason the fastest choice is safe is in `CoreGrowth` already, in the
patience condition of `GrowOK`: household `j` needs
`β j * w j * Γ ^ (1 - σ j) < 1`, and `σ j > 1`, so the exponent is negative
and a faster `Γ` makes patience smaller, never larger (`patient_mono`).
The condition on owners who never work does not involve `Γ` at all
(`CoreGrowth.idle_owner_cond`), so it is unchanged by the choice. Everything
else in `GrowOK` is the same economy. So `CoreGrowth.growing_loop` applies
at any chosen factor at least the given one (`chosen_loop`), and at the
fastest factor on any nonempty finite menu (`menu_loop`).

## PROVED

- `patient_mono`: faster skill growth lowers `β j * w j * Γ ^ (1 - σ j)`
  when `σ j > 1` and `β j * w j` is not negative.
- `chosen_ok`: if `E` meets `GrowOK` and the chosen factor is at least
  `E.Γ`, the same economy at the chosen factor meets `GrowOK`.
- `chosen_loop`: the complete loop with no last date at the chosen factor,
  by `CoreGrowth.growing_loop` applied to the chosen economy. Capital and
  capacity keep up with the chosen growth, in the bands of `growing_loop`.
- `menu_choice`: a nonempty finite menu has a fastest factor on it.
- `menu_loop`: the loop at the fastest factor on the menu, when every
  factor on the menu is at least the given one.
- `chosen_witness`: yearly numbers. The menu is skill growth of 2% or 6% a
  year; people choose 6%, families grow 1%, and the loop holds at the chosen
  rate with capital passing every bound. It rests on
  `CoreGrowth.yearGrow_ok` and `chosen_loop`.

## NEGATIVE

- `too_slow_NEGATIVE`: choose skill growth too slow and patience fails.
  There is a positive factor at which `1 ≤ β j * w j * Γ ^ (1 - σ j)`, and
  at any such factor `CoreGrowth.too_fast_NEGATIVE` applies: the value of
  every plan that keeps to the economy's size falls below any number once
  the tree is long enough. So the choice cannot be made freely downward;
  the patience condition that `chosen_ok` keeps is the one that binds.

## Limits

- PARTIAL. The choice is among steady factors on a menu, and the rule is
  the fastest on the menu. No research makes the growth: nothing is spent
  to get a faster factor, no household weighs eating today against skill
  tomorrow, and no vote between households with unlike tastes over growth
  is modelled. That tradeoff is OPEN.
- Growth is still steady once chosen, the same for all, and family growth
  `H` is not chosen here. The other limits of `CoreGrowth` stay: hours are
  fixed, the levy and least capacity grow with the economy, and members
  share the family's claims equally.
- `too_slow_NEGATIVE` is about values, as in `CoreGrowth`, not about the
  absence of an equilibrium at the slow factor.
-/

namespace CoreGrowthChosen

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreGrowth
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The same economy at a chosen skill-growth factor.** Only `Γ` changes:
technology, wear, patience, family growth and the weights are the given ones. -/
def withΓ (E : Grow I κ J) (Γ' : ℝ) : Grow I κ J := { E with Γ := Γ' }

theorem withΓ_D (E : Grow I κ J) (Γ' : ℝ) : (withΓ E Γ').D = E.D := rfl

theorem withΓ_H (E : Grow I κ J) (Γ' : ℝ) : (withΓ E Γ').H = E.H := rfl

theorem withΓ_w (E : Grow I κ J) (Γ' : ℝ) : (withΓ E Γ').w = E.w := rfl

theorem withΓ_Γ (E : Grow I κ J) (Γ' : ℝ) : (withΓ E Γ').Γ = Γ' := rfl

/-- **Faster skill growth makes patience smaller (PROVED).** With `σ > 1`
the exponent `1 - σ` is negative, so `Γ ^ (1 - σ)` falls as `Γ` rises. -/
theorem patient_mono {βw Γ Γ' σ : ℝ} (hβw : 0 ≤ βw) (hΓ : 0 < Γ) (hΓ' : Γ ≤ Γ')
    (hσ : 1 < σ) : βw * Γ' ^ (1 - σ) ≤ βw * Γ ^ (1 - σ) :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hΓ hΓ' (by linarith)) hβw

/-- **A chosen factor at least the given one keeps every condition
(PROVED).** Patience only falls (`patient_mono`); the economy does not
shrink by more; the rest is unchanged. -/
theorem chosen_ok {E : Grow I κ J} (h : GrowOK E) (hσ : ∀ j, 1 < E.D.σ j)
    (hβw : ∀ j, 0 ≤ E.D.P.β j * E.w j) {Γ' : ℝ} (hΓ' : E.Γ ≤ Γ') :
    GrowOK (withΓ E Γ') where
  prod := h.prod
  work := h.work
  skill := h.skill.trans_le hΓ'
  heads := h.heads
  weight := h.weight
  up := h.up.trans (mul_le_mul_of_nonneg_right hΓ' h.heads.le)
  patient := fun j =>
    (patient_mono (hβw j) h.skill hΓ' (hσ j)).trans_lt (h.patient j)

/-- **The complete loop at the chosen growth factor (PROVED).** This is
`CoreGrowth.growing_loop` for the chosen economy, whose conditions are
`chosen_ok`. The vote base and the condition on idle owners are the given
ones, because neither involves `Γ`. -/
theorem chosen_loop [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J]
    {E : Grow I κ J} (h : GrowOK E) (hσ : ∀ j, 1 < E.D.σ j)
    (hβw : ∀ j, 0 ≤ E.D.P.β j * E.w j) {Γ' : ℝ} (hΓ' : E.Γ ≤ Γ')
    {lbar u : ℝ} (b : VoteBase E.D lbar)
    (hj : ∀ j, 0 < E.D.ℓ j ∨
      E.D.P.β j * (1 - E.D.P.δ) ^ (1 - E.D.σ j) * (E.w j * E.H ^ (E.D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P (withΓ E Γ').det u cT z a ∧
      GrowEq (withΓ E Γ') (fun n => levyAt e x0 f (ihl n) * u)
        (fun n => switchAt e x0 f (ihl n))
        (fun n => histProb P (ihl n)) cT (levZ (withΓ E Γ') z) (levA (withΓ E Γ') a) ∧
      (∀ n, m0 * (withΓ E Γ').G ^ n.1 ≤ levZ (withΓ E Γ') z n 0 ∧
        levZ (withΓ E Γ') z n 0 ≤ M * (withΓ E Γ').G ^ n.1) ∧
      (∀ n, cT * (withΓ E Γ').G ^ n.1 ≤ levZ (withΓ E Γ') z n 1 ∧
        levZ (withΓ E Γ') z n 1 ≤ ch * (withΓ E Γ').G ^ n.1) :=
  growing_loop (chosen_ok h hσ hβw hΓ') b hj hu hx0 hP hP1 hlev hrow

/-- **A nonempty finite menu has a fastest factor on it (PROVED).** -/
theorem menu_choice {menu : Finset ℝ} (hne : menu.Nonempty) :
    ∃ Γ' ∈ menu, ∀ Γ ∈ menu, Γ ≤ Γ' := by
  obtain ⟨Γ', hΓ'mem, hΓ'max⟩ := menu.exists_max_image id hne
  exact ⟨Γ', hΓ'mem, fun Γ hΓ => hΓ'max Γ hΓ⟩

/-- **The loop at the growth people choose from the menu (PROVED).** Every
factor on the menu is at least the given one; people choose the fastest;
the loop holds at the chosen factor, by `chosen_loop`. -/
theorem menu_loop [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J]
    {E : Grow I κ J} (h : GrowOK E) (hσ : ∀ j, 1 < E.D.σ j)
    (hβw : ∀ j, 0 ≤ E.D.P.β j * E.w j) {menu : Finset ℝ} (hne : menu.Nonempty)
    (hmenu : ∀ Γ ∈ menu, E.Γ ≤ Γ)
    {lbar u : ℝ} (b : VoteBase E.D lbar)
    (hj : ∀ j, 0 < E.D.ℓ j ∨
      E.D.P.β j * (1 - E.D.P.δ) ^ (1 - E.D.σ j) * (E.w j * E.H ^ (E.D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ Γ' ∈ menu, (∀ Γ ∈ menu, Γ ≤ Γ') ∧
      ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
        Complete e x0 f P (withΓ E Γ').det u cT z a ∧
        GrowEq (withΓ E Γ') (fun n => levyAt e x0 f (ihl n) * u)
          (fun n => switchAt e x0 f (ihl n))
          (fun n => histProb P (ihl n)) cT (levZ (withΓ E Γ') z) (levA (withΓ E Γ') a) ∧
        (∀ n, m0 * (withΓ E Γ').G ^ n.1 ≤ levZ (withΓ E Γ') z n 0 ∧
          levZ (withΓ E Γ') z n 0 ≤ M * (withΓ E Γ').G ^ n.1) ∧
        (∀ n, cT * (withΓ E Γ').G ^ n.1 ≤ levZ (withΓ E Γ') z n 1 ∧
          levZ (withΓ E Γ') z n 1 ≤ ch * (withΓ E Γ').G ^ n.1) := by
  obtain ⟨Γ', hΓ'mem, hΓ'max⟩ := menu_choice hne
  exact ⟨Γ', hΓ'mem, hΓ'max,
    chosen_loop h hσ hβw (hmenu Γ' hΓ'mem) b hj hu hx0 hP hP1 hlev hrow⟩

/-! ## NEGATIVE -/

/-- **Choosing skill growth too slow breaks patience (PROVED).** For any
household with `σ j > 1` and `β j * w j > 0` there is a positive factor at
which `1 ≤ β j * w j * Γ' ^ (1 - σ j)`: take `Γ'` with
`Γ' ^ (σ j - 1) = β j * w j`. At that factor the patience condition of
`GrowOK` fails, so `chosen_ok` cannot be had downward for free. -/
theorem slow_breaks_patient {E : Grow I κ J} {j : I} (hσ : 1 < E.D.σ j)
    (hβw : 0 < E.D.P.β j * E.w j) :
    ∃ Γ' : ℝ, 0 < Γ' ∧ 1 ≤ E.D.P.β j * E.w j * Γ' ^ (1 - E.D.σ j) := by
  refine ⟨(E.D.P.β j * E.w j) ^ ((E.D.σ j - 1)⁻¹), Real.rpow_pos_of_pos hβw _, ?_⟩
  have h1 : ((E.D.P.β j * E.w j) ^ ((E.D.σ j - 1)⁻¹)) ^ (1 - E.D.σ j)
      = (E.D.P.β j * E.w j)⁻¹ := by
    rw [← Real.rpow_mul hβw.le]
    have h2 : (E.D.σ j - 1)⁻¹ * (1 - E.D.σ j) = -1 := by
      have hne : E.D.σ j - 1 ≠ 0 := (sub_pos.2 hσ).ne'
      field_simp
      ring
    rw [h2, Real.rpow_neg_one]
  rw [h1, mul_inv_cancel₀ hβw.ne']

/-- **NEGATIVE: at a too-slow chosen factor, values do not settle
(PROVED).** Drop the patience condition at the chosen factor. Then
`CoreGrowth.too_fast_NEGATIVE`, applied to the chosen economy, says the
value of every plan that eats at most `X` times the economy's size a member
falls below any number once the tree is long enough. The named hypothesis
dropped is `GrowOK.patient` at the chosen factor, and
`slow_breaks_patient` shows such factors exist. -/
theorem too_slow_NEGATIVE [Fintype S] {E : Grow I κ J} {j : I} {Γ' : ℝ}
    (hΓ' : 0 < Γ') (hH : 0 < E.H) (hβw : 0 < E.D.P.β j * E.w j) (hσ : 1 < E.D.σ j)
    (hslow : 1 ≤ E.D.P.β j * E.w j * Γ' ^ (1 - E.D.σ j))
    {kp pr : IHist S → ℝ}
    (hpr : CompleteLoopTreeRangeInfinite.IChance (S := S) kp pr 1) {r : IHist S → ℝ}
    {y : I → IHist S → ℝ} {b : IHist S → ℝ} {X : ℝ}
    (h0 : ∀ n, 0 < eatL (withΓ E Γ') r y j b n)
    (hX : ∀ n, eatL (withΓ E Γ') r y j b n ≤ X * (withΓ E Γ').G ^ n.1) (V : ℝ) :
    ∃ N, ∀ T, N ≤ T → valL (withΓ E Γ') pr r y j b T
      - dsum T (fun n => (E.D.P.β j * E.w j) ^ n.1 * pr n * (1 / (E.D.σ j - 1))) < V :=
  too_fast_NEGATIVE (E := withΓ E Γ') hΓ' hH hβw hσ hslow hpr h0 hX V

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- **Witness (PROVED).** Yearly numbers: the menu is skill growth of 2% or
6% a year and people choose the fastest, 6%; families grow 1% a year, as in
`CoreGrowth.yearGrow`. There is an equilibrium with no last date at the
chosen rate, capital keeps up with the chosen growth and passes every
bound, and the first cut closes financing. -/
theorem chosen_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (withΓ yearGrow (53 / 50)).det (1 / 10000) cT z a ∧
      GrowEq (withΓ yearGrow (53 / 50)) (fun n => levyAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n) * (1 / 10000))
        (fun n => switchAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n))
        (fun n => histProb cutP (ihl n)) cT (levZ (withΓ yearGrow (53 / 50)) z)
        (levA (withΓ yearGrow (53 / 50)) a) ∧
      (∀ n, m0 * (withΓ yearGrow (53 / 50)).G ^ n.1 ≤ levZ (withΓ yearGrow (53 / 50)) z n 0 ∧
        levZ (withΓ yearGrow (53 / 50)) z n 0 ≤ M * (withΓ yearGrow (53 / 50)).G ^ n.1) ∧
      (∀ n, cT * (withΓ yearGrow (53 / 50)).G ^ n.1 ≤ levZ (withΓ yearGrow (53 / 50)) z n 1 ∧
        levZ (withΓ yearGrow (53 / 50)) z n 1 ≤ ch * (withΓ yearGrow (53 / 50)).G ^ n.1) ∧
      (∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 → X < levZ (withΓ yearGrow (53 / 50)) z n 0) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ := chosen_loop (S := Bool)
    (E := yearGrow) (Γ' := 53 / 50) yearGrow_ok yearD_base.σ_gt_one
    (fun j => mul_nonneg (yearD_base.reg.β_pos j).le (by norm_num [yearGrow]))
    (by norm_num [yearGrow]) yearD_base
    (fun j => Or.inl (by show 0 < yearD.ℓ j; fin_cases j <;> norm_num [yearD])) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, ?_, first_cut_inf⟩
  exact capital_passes (by norm_num [Grow.G, withΓ, yearGrow]) h1 fun n => (h5 n).1

end Witness

end CoreGrowthChosen

#print axioms CoreGrowthChosen.patient_mono
#print axioms CoreGrowthChosen.chosen_ok
#print axioms CoreGrowthChosen.chosen_loop
#print axioms CoreGrowthChosen.menu_loop
#print axioms CoreGrowthChosen.slow_breaks_patient
#print axioms CoreGrowthChosen.too_slow_NEGATIVE
#print axioms CoreGrowthChosen.chosen_witness
