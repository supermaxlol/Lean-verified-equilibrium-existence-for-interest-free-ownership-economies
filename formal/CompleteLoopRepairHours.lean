/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairInfinite
import CompleteLoopHoursInfinite

/-!
# The complete chain with chosen hours and no last date

**Status: PROVED.**

`CompleteLoopRepairInfinite` has the milestone chain on the tree with no last
date, with labour fixed. `CompleteLoopHoursInfinite` lets households choose
their hours there, for a levy and closures that are given. This file puts the
institution in that economy. Votes are the one part of the chain that is not
here.

## Results

- `HoursOn`: the links at a node. The labour and compute markets clear at the
  hours households choose. Everyone with some ability works. What each
  household owes, on its wages and by labour share, adds up to the levy. Wages
  cover the levy and the cost of work. The next repair works exactly when the
  dues collected at the node pay for it (`paid`). Claims, income, saving,
  ownership and goods add up, with actual consumption.
- `chain_hours_on` (**PROVED**): these links, the event and the institution's
  links at a node of a tree of any size, for feasible plans that clear the
  market. Nothing about the best plan enters.
- `HoursEquilibrium`: every household's joint plan of claims and hours catches
  up with every feasible joint plan that always consumes more than its work
  costs, and the chain holds at every node.
- `hours_tight` (**PROVED**): existence with the levy that leaves nothing over,
  one administration while financing is open and two after a failure. Nothing is
  asked of how likely a failure is. The institution's stock never exceeds one
  administration, and goods balance with the levy split by use (`SplitH`).
- `hours_react`, `hours_bounded` (**PROVED**): the same for any levy that covers
  the next shock after a failure, and for any rule with few closures in a row.
- `hours_rare` (**PROVED**): any levy rule, when failures are rare enough for
  `ClosureRare`. The equilibrium is that of `hours_infinite`.
- `joint_of_claims` (**PROVED**): the last step of `hours_infinite`, for any
  capital path and any closures.

## Is the repair still paid for when hours move?

Yes. The levy is a share of the output that chosen hours make, and a unit costs
a share of that same output. So the dues buy exactly the units the rule sets.
The part on wages is at a constant rate. The rise after a failure is paid by
labour share, and does not change hours.

## Witnesses

- `often_hours_witness`: yearly numbers and a cut three dates out of four. The
  levy is `0.75%` of output, all on wages, and `1.5%` after a failure. The
  condition on the odds fails, both households work at every node, nothing is
  left over, and the equilibrium exists.
- `flat_hours_witness`: a flat levy and a cut with chance `1/4`. This levy
  leaves a surplus that piles up (`CompleteLoopRepairLedger.levy_150_NEGATIVE`).

## NEGATIVE

- `hours_levy_NEGATIVE`: drop only the room in pay. For every economy,
  institution and flat levy there is a unit cost at which some household has no
  feasible joint plan.
- `planned_levy_NEGATIVE`, `planned_year_NEGATIVE`: reckon the levy at the old
  hours. A higher rate on wages lowers hours, so it collects less than planned.
  A repair that costs what was planned fails.

## Remaining gaps

- **The rate on wages is the same at every node.** Only the part of the levy
  paid by labour share reacts. A rate that reacts would make output differ by
  node at the same capital.
- **Compute capacity is free.** It is the same at every node, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
- **The levy is a share of output.** A levy at a fixed cost in goods is proved
  on finite trees with fixed labour only.
- **Votes do not set the levy yet.**
- `hours_tight` leaves out a surge in costs. Every shock has a positive chance
  after every history.
- Every household has some ability. Curvature is above one, and depreciation
  is strictly between zero and one. Wealth does not change hours.
- Best means catching up. Uniqueness is not claimed. The numbers are an example
  and are not fitted to data.
-/

namespace CompleteLoopRepairHours

open Finset Filter Topology
open InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopVoteEconomy CompleteLoopHours CompleteLoopHoursMarket
  CompleteLoopHoursTree CompleteLoopRepairRisk CrraGeneralSigma
open CompleteLoopOneChain (Econ)
open CompleteLoopTree (cnsA Feasible)
open CompleteLoopTreeEconomy (prodTree Plans plan_ain_total plan_goods_node plan_closed_capital)
open CompleteLoopTreeRange (runBefore lowK)
open CompleteLoopTreeInf (IHist itree dsum dsum_mono' dsum_congr)
open CompleteLoopTreeRangeInfinite (IChance ILevy ClosureRare crraE crraE_eq)
open CompleteLoopRepairTree (shareCost levyAt switchAt Follows EventOn InstAt event_on instAt_iff
  viable_iff_open)
open CompleteLoopRepairEquilibrium (raise_runBefore_on)
open CompleteLoopRepairTree (raiseRule)
open CompleteLoopRepairLedger (paidAdmin cutLoss levy_split tightRule tight_stock canonical_tight)
open CompleteLoopRepairInfinite (ihl infinite_follows inst_chance few_closures fail_le_one)
open CompleteLoopHoursInfinite (valH levy_hours hours_infinite)

universe w'

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The chain at a node, with chosen hours -/

section Chain

variable [DecidableEq J] {St Nd : Type*} (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St)
  (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ)

/-- **The levy at a node, in goods.** The rule sets it in units, from the
history and the institution's state. A unit costs the share `u` of output, and
output is what the households' chosen hours make. -/
noncomputable def levyH (E : HEcon I κ J) (u : ℝ) (n : Nd) (K : ℝ) : ℝ :=
  levyAt e x0 f (hl n) * shareCost (treeE E) u K

/-- **The economy's links at a node, at chosen hours.** -/
structure HoursOn (E : HEcon I κ J) (u : ℝ) (S : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) : Prop where
  /-- Capital is owned: the claims brought in add up to it. -/
  owned : 0 < KN E tr S n ∧ ∑ j, inN E tr j (a j) n = KN E tr S n
  /-- Production: the labour and compute markets clear at the hours households
  choose, and wages and rent are what those markets give. -/
  market : MarketProps E (KN E tr S n) (capTot E.P) E.τ
  /-- Everyone with some ability works. -/
  works : ∀ j, 0 < E.e j → 0 < hN E tr S j n
  /-- Contracts: what each owes, on its wages and by labour share, adding up to
  the levy. -/
  dues : (∀ j, 0 ≤ duesN E tr (levyH hl e x0 f E u) S j n) ∧
    ∑ j, duesN E tr (levyH hl e x0 f E u) S j n = levyH hl e x0 f E u n (KN E tr S n)
  /-- Wages cover the levy and the cost of the hours worked. -/
  covers : levyH hl e x0 f E u n (KN E tr S n) + ∑ j, cost E.ψ (E.χ j) (hN E tr S j n)
    < (1 - E.P.α - E.P.γ) * YH E (KN E tr S n)
  /-- Financing: the next repair works exactly when the dues collected here
  pay for it, whatever the shock is. -/
  paid : 0 < u → ∀ s, FinancingOpen (stateAt e x0 f (s :: hl n)) ↔
    repairCost (stateAt e x0 f (hl n)) (e s) * shareCost (treeE E) u (KN E tr S n)
      ≤ ∑ j, duesN E tr (levyH hl e x0 f E u) S j n
  /-- Income: claims earn capital's share, what is left of capital, and the
  rent, all of it. -/
  income : ∑ j, retH E (KN E tr S n) * inN E tr j (a j) n
    = E.P.α * YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n + rentH E (KN E tr S n)
  /-- Saving: no debt, and consumption is at least the cost of work. -/
  saving : ∀ j, 0 ≤ a j n ∧ cost E.ψ (E.χ j) (hN E tr S j n)
    ≤ consN E tr (levyH hl e x0 f E u) S j (a j) (hN E tr S j) n
  /-- Ownership passes on: capital carried out is the claims carried out. -/
  carried : S n = ∑ j, a j n
  /-- Settlement: goods balance with actual consumption, and compute uses up
  its running cost. -/
  goods : ∑ j, consN E tr (levyH hl e x0 f E u) S j (a j) (hN E tr S j) n + S n
      + levyH hl e x0 f E u n (KN E tr S n)
      + uc E.P * min (computeAt (atL E.P (LN E (KN E tr S n))) (KN E tr S n)) (capTot E.P)
    = YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n

/-- **What a failed repair leaves, at chosen hours.** The institution is
outside its viable set. No household carries out more than the worn part of
what it brought in, and capital wears out. -/
def ClosedH (E : HEcon I κ J) (S : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) : Prop :=
  ¬ InstitutionalViability (stateAt e x0 f (hl n)) ∧
  (∀ j, a j n ≤ (1 - E.P.δ) * inN E tr j (a j) n) ∧ S n ≤ (1 - E.P.δ) * KN E tr S n

/-- The tree economy at chosen hours, with the institution's levy, switch and
chances in it. -/
noncomputable def instH (E : HEcon I κ J) (u : ℝ) (ut : I → ℝ → ℝ) :
    CompleteLoopTree.TreeEcon Nd I :=
  hoursTree E tr (levyH hl e x0 f E u) (fun n => switchAt e x0 f (hl n))
    (fun n => histProb P (hl n)) ut

variable {tr hl e x0 f P}

section Goods

variable {E : HEcon I κ J} (H : HReg E) {Tx : Nd → ℝ → ℝ} {kap pr : Nd → ℝ} {ut : I → ℝ → ℝ}
  {S : Nd → ℝ} {a : I → Nd → ℝ}
include H

omit [DecidableEq J] in
/-- Consumption in the tree economy is consumption net of the cost of work. -/
theorem cns_eq (j : I) (b : Nd → ℝ) (n : Nd) (hK : 0 < KN E tr S n) :
    cnsA (hoursTree E tr Tx kap pr ut) S j b n
      = consN E tr Tx S j b (hN E tr S j) n - cost E.ψ (E.χ j) (hN E tr S j n) := by
  unfold cnsA
  rw [VA_eq H ut j b n hK]
  unfold resN; ring

omit [DecidableEq J] in
/-- The cost of all hours worked at a node. -/
theorem work_total (n : Nd) (hK : 0 < KN E tr S n) :
    ∑ j, cost E.ψ (E.χ j) (hN E tr S j n) = workShare E * YH E (KN E tr S n) := by
  have : ∀ j, cost E.ψ (E.χ j) (hN E tr S j n)
      = ell E j * (workShare E * YH E (KN E tr S n)) := fun j => by
    refine (cost_share H hK j).trans ?_
    unfold workShare; ring
  simp only [this]
  rw [← sum_mul, ell_sum H, one_mul]

omit [DecidableEq J] in
/-- A household owes its labour share of the levy, on its wages and by share
together. -/
theorem due_ell (j : I) (n : Nd) (hK : 0 < KN E tr S n) :
    duesN E tr Tx S j n = ell E j * Tx n (KN E tr S n) := by
  have hN0 := (LN_pos H hK).ne'
  have hag := (one_sub_ag_pos H).ne'
  have hs : E.e j * hN E tr S j n = ell E j * LN E (KN E tr S n) := ehours_share H hK j
  have hg : grossW E (KN E tr S n) (LN E (KN E tr S n))
      = (1 - E.P.α - E.P.γ) * YH E (KN E tr S n) / LN E (KN E tr S n) := rfl
  unfold duesN headN
  rw [mul_assoc, hs, hg]
  field_simp
  ring

omit [DecidableEq J] in
/-- **Goods balance with actual consumption (PROVED)**, for any feasible plans
that clear the market. -/
theorem goods_hours (h : Plans (hoursTree E tr Tx kap pr ut) S a) (n : Nd)
    (hK : 0 < KN E tr S n) :
    ∑ j, consN E tr Tx S j (a j) (hN E tr S j) n + S n + Tx n (KN E tr S n)
        + uc E.P * min (computeAt (atL E.P (LN E (KN E tr S n))) (KN E tr S n)) (capTot E.P)
      = YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n := by
  have hg : ∑ j, cnsA (hoursTree E tr Tx kap pr ut) S j (a j) n + S n
      + (Tx n (KN E tr S n) + workShare E * YH E (KN E tr S n))
      + (E.P.γ * YH E (KN E tr S n) - rentH E (KN E tr S n))
      = YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n :=
    plan_goods_node (E := treeE E) H.reg.x0_sum (ell_sum H) h n hK
  simp only [cns_eq H _ _ n hK] at hg
  rw [sum_sub_distrib, work_total H n hK, rentH_eq H] at hg
  linarith

end Goods

/-- **The chain at every node, with chosen hours, on a tree of any size
(PROVED).** It needs feasible plans that clear the market, capital above zero,
and a levy that leaves room in pay. Nothing about the best plan enters. -/
theorem chain_hours_on (hf : Follows tr hl P) {E : HEcon I κ J} (H : HReg E)
    (hx0 : InstitutionalViability x0) {u : ℝ} (hu : 0 ≤ u) {ut : I → ℝ → ℝ} {S : Nd → ℝ}
    {a : I → Nd → ℝ} (h : Plans (instH tr hl e x0 f P E u ut) S a) {n : Nd}
    (hK : 0 < KN E tr S n) (hroom : levyAt e x0 f (hl n) * u - E.τ < nu E / (1 + E.ψ)) :
    HoursOn tr hl e x0 f E u S a n ∧ EventOn tr hl e x0 f P n ∧
      (FinancingOpen (stateAt e x0 f (hl n)) ↔ InstAt x0 (stateAt e x0 f (hl n))) ∧
      (¬ FinancingOpen (stateAt e x0 f (hl n)) → ClosedH tr hl e x0 f E S a n) := by
  have hY := YH_pos H hK
  have hin : ∑ j, inN E tr j (a j) n = KN E tr S n :=
    plan_ain_total (E := treeE E) H.reg.x0_sum h n
  have hT : levyH hl e x0 f E u n (KN E tr S n)
      = levyAt e x0 f (hl n) * u * YH E (KN E tr S n) := (mul_assoc _ _ _).symm
  have hT0 : 0 ≤ levyH hl e x0 f E u n (KN E tr S n) := by
    rw [hT]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) hY.le
  have hsum : ∑ j, duesN E tr (levyH hl e x0 f E u) S j n
      = levyH hl e x0 f E u n (KN E tr S n) := by
    simp only [due_ell H _ n hK]
    rw [← sum_mul, ell_sum H, one_mul]
  refine ⟨⟨⟨hK, hin⟩, market_clears H hK (capTot_pos H.reg) H.τ_nonneg H.wage_room,
    fun j hj => ?_, ⟨fun j => ?_, hsum⟩, ?_, fun hu0 s => ?_, ?_, fun j => ⟨(h.feas j n).1, ?_⟩,
    h.clear n, goods_hours H h n hK⟩, event_on hf hx0 n, (instAt_iff hx0 _).symm,
    fun hn => ⟨fun hv => hn ((viable_iff_open hx0 _).1 hv), fun j => ?_, ?_⟩⟩
  · exact Real.rpow_pos_of_pos (div_pos (mul_pos (wK_pos H hK) hj) (H.χ_pos j)) _
  · rw [due_ell H j n hK]; exact mul_nonneg (ell_nonneg H j) hT0
  · rw [work_total H n hK, hT, ← add_mul]
    refine mul_lt_mul_of_pos_right ?_ hY
    rw [← workShare_eq H] at hroom
    unfold nu at hroom
    linarith
  · rw [hsum, (viable_cons_iff hx0 _ s).2]
    have hc : 0 < shareCost (treeE E) u (KN E tr S n) := mul_pos hu0 hY
    unfold levyH Covered
    rw [mul_le_mul_iff_left₀ hc]
    exact Nat.cast_le.symm
  · rw [← mul_sum, hin]
    unfold retH
    exact div_mul_cancel₀ _ hK.ne'
  · have h1 : 0 ≤ cnsA (instH tr hl e x0 f P E u ut) S j (a j) n :=
      sub_nonneg.2 ((h.feas j n).2.trans (min_le_right _ _))
    unfold instH at h1
    rw [cns_eq H j _ n hK] at h1
    linarith
  · exact claims_of_closed (h.feas j) (ite_eq_right hn)
  · exact plan_closed_capital (E := treeE E) H.reg.x0_sum h (ite_eq_right hn)

variable (tr hl e x0 f) in
/-- **Settlement at `m` with the levy split by use, at chosen hours**, when `n`
comes next: actual consumption, capital carried out, compute's running cost,
administration paid at `n`, the stock carried on to `n` and what the shock
destroyed use up output, the capital that is left and the stock brought in. -/
def SplitH (E : HEcon I κ J) (u : ℝ) (S : Nd → ℝ) (a : I → Nd → ℝ) (m n : Nd) : Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, consN E tr (levyH hl e x0 f E u) S j (a j) (hN E tr S j) m + S m
        + uc E.P * min (computeAt (atL E.P (LN E (KN E tr S m))) (KN E tr S m)) (capTot E.P)
        + paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s)
            * shareCost (treeE E) u (KN E tr S m)
        + (stateAt e x0 f (hl n)).budget * shareCost (treeE E) u (KN E tr S m)
        + cutLoss (stateAt e x0 f (hl m)) (e s) * shareCost (treeE E) u (KN E tr S m)
      = YH E (KN E tr S m) + (1 - E.P.δ) * KN E tr S m
        + (stateAt e x0 f (hl m)).budget * shareCost (treeE E) u (KN E tr S m)

omit [DecidableEq J] in
/-- **The split settlement at chosen hours (PROVED)**, at every node of a tree
of any size and whichever child comes next. -/
theorem split_hours_on (hf : Follows tr hl P) {E : HEcon I κ J} (H : HReg E) {u : ℝ}
    {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}
    (h : Plans (instH tr hl e x0 f P E u ut) S a) {m n : Nd} (hp : tr.par n = some m)
    (hK : 0 < KN E tr S m) : SplitH tr hl e x0 f E u S a m n := by
  obtain ⟨s, hs, h1⟩ := levy_split (e := e) (x0 := x0) (f := f) hf
    (shareCost (treeE E) u (KN E tr S m)) hp
  have h2 := goods_hours H h m hK
  unfold levyH at h2
  exact ⟨s, hs, by unfold levyH; linarith⟩

end Chain

/-! ## From the tree's equilibrium to joint plans of claims and hours -/

section Join

variable {S : Type*} [Fintype S] {E : HEcon I κ J} (H : HReg E) {Tx : IHist S → ℝ → ℝ}
  {kap pr : IHist S → ℝ} {X : IHist S → ℝ}
include H

/-- **From claims to claims and hours (PROVED).** A plan of claims that is
feasible, always leaves something and catches up in the tree economy is, with
the best hours, a joint plan that does so among all joint plans. This is the
last step of `CompleteLoopHoursInfinite.hours_infinite`, for any capital path
and any closures. -/
theorem joint_of_claims (hσ : ∀ j, 1 < E.σ j) (hkap : ∀ n, 0 ≤ kap n) (hpr : ∀ n, 0 < pr n)
    (hKp : ∀ n, 0 < KN E (itree S) X n) (j : I) {a : IHist S → ℝ}
    (hF : Feasible (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j a)
    (hpos : ∀ n, 0 < cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j a n)
    (hC : ∀ b, Feasible (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b →
      (∀ n, 0 < cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        CompleteLoopTreeInf.valN (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b N
          ≤ CompleteLoopTreeInf.valN (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j))
              X j a N + ε)
    (hV : ∃ v, Tendsto (fun N => CompleteLoopTreeInf.valN
      (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j a N) atTop (𝓝 v)) :
    JointFeas E (itree S) Tx X kap j a (hN E (itree S) X j) ∧
      (∀ n, 0 < consN E (itree S) Tx X j a (hN E (itree S) X j) n
        - cost E.ψ (E.χ j) (hN E (itree S) X j n)) ∧
      (∀ b h, JointFeas E (itree S) Tx X kap j b h →
        (∀ n, 0 < consN E (itree S) Tx X j b h n - cost E.ψ (E.χ j) (h n)) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valH E Tx X pr j b h N ≤ valH E Tx X pr j a (hN E (itree S) X j) N + ε) ∧
      ∃ v, Tendsto (fun N => valH E Tx X pr j a (hN E (itree S) X j) N) atTop (𝓝 v) := by
  have ha : ∀ N, CompleteLoopTreeInf.valN
      (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j a N
        = valH E Tx X pr j a (hN E (itree S) X j) N := fun N => by
    unfold valH CompleteLoopTreeInf.valN
    refine dsum_congr fun n _ => ?_
    show E.P.β j ^ n.1 * pr n * crraE (E.σ j) _ = _
    rw [crraE_eq (hpos n), cns_eq H j a n (hKp n)]
  refine ⟨(feas_iff H _ hKp j a).mp hF, fun n => ?_, fun b h hbh hp => ?_, ?_⟩
  · have := hpos n
    rwa [cns_eq H j a n (hKp n)] at this
  · have hle : ∀ n, consN E (itree S) Tx X j b h n - cost E.ψ (E.χ j) (h n)
        ≤ cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b n := fun n => by
      have := resN_le H (Tx := Tx) j b h n (hKp n) (hbh n).1
      rw [cns_eq H j b n (hKp n)]
      unfold resN at this
      linarith
    have hfeas : Feasible (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b := by
      refine (feas_iff H _ hKp j b).mpr fun n => ⟨nK_nonneg H (hKp n) j, (hbh n).2.1,
        (hbh n).2.2.trans ?_⟩
      have := resN_le H (Tx := Tx) j b h n (hKp n) (hbh n).1
      exact min_le_min (by linarith [mul_le_mul_of_nonneg_left this (hkap n)]) this
    have hbpos := fun n => (hp n).trans_le (hle n)
    intro ε hε
    filter_upwards [hC b hfeas hbpos ε hε] with N hNb
    rw [ha] at hNb
    refine le_trans ?_ hNb
    unfold valH CompleteLoopTreeInf.valN
    refine dsum_mono' (fun n => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg (H.reg.β_pos j).le _) (hpr n).le)) N
    show _ ≤ crraE (E.σ j) _
    rw [crraE_eq (hbpos n)]
    exact CompleteLoopHours.crra_mono (by linarith [hσ j]) (hσ j).ne' (hp n) (hle n)
  · obtain ⟨v, hv⟩ := hV
    exact ⟨v, hv.congr ha⟩

end Join

/-! ## The equilibrium with chosen hours and the institution in it -/

section Main

variable [DecidableEq J] {St : Type*} [Fintype St] (e : St → Disturbance)
  (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ)

/-- **The complete chain with chosen hours and no last date, votes aside.**
Every household has a feasible joint plan of claims and hours, consumes more
than its work costs it at every node, and its plan catches up with every
feasible joint plan that does so too. Capital at a node is between `lo n` and
`M`. The chain holds at every node. -/
structure HoursEquilibrium (E : HEcon I κ J) (u : ℝ) (lo : IHist St → ℝ) (M : ℝ)
    (S : IHist St → ℝ) (a : I → IHist St → ℝ) : Prop where
  joint : ∀ j, JointFeas E (itree St) (levyH ihl e x0 f E u) S
    (fun n => switchAt e x0 f (ihl n)) j (a j) (hN E (itree St) S j)
  consumes : ∀ j n, 0 < consN E (itree St) (levyH ihl e x0 f E u) S j (a j) (hN E (itree St) S j) n
    - cost E.ψ (E.χ j) (hN E (itree St) S j n)
  best : ∀ j b h, JointFeas E (itree St) (levyH ihl e x0 f E u) S
      (fun n => switchAt e x0 f (ihl n)) j b h →
    (∀ n, 0 < consN E (itree St) (levyH ihl e x0 f E u) S j b h n - cost E.ψ (E.χ j) (h n)) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valH E (levyH ihl e x0 f E u) S (fun n => histProb P (ihl n)) j b h N
        ≤ valH E (levyH ihl e x0 f E u) S (fun n => histProb P (ihl n)) j (a j)
            (hN E (itree St) S j) N + ε
  value : ∀ j, ∃ v, Tendsto (fun N => valH E (levyH ihl e x0 f E u) S
    (fun n => histProb P (ihl n)) j (a j) (hN E (itree St) S j) N) atTop (𝓝 v)
  band : ∀ n, lo n ≤ KN E (itree St) S n ∧ KN E (itree St) S n ≤ M
  chain : ∀ n, HoursOn (itree St) ihl e x0 f E u S a n ∧ EventOn (itree St) ihl e x0 f P n ∧
    (FinancingOpen (stateAt e x0 f (ihl n)) ↔ InstAt x0 (stateAt e x0 f (ihl n))) ∧
    (¬ FinancingOpen (stateAt e x0 f (ihl n)) → ClosedH (itree St) ihl e x0 f E S a n)

variable {e x0 f}

omit [DecidableEq J] [Fintype St] in
/-- The institution's levy at chosen hours meets the infinite tree's conditions. -/
theorem inst_ilevyH {E : HEcon I κ J} (H : HReg E) {u lbar : ℝ} (hu : 0 ≤ u)
    (hlev : ∀ h, levyAt e x0 f h * u ≤ lbar) :
    ILevy (treeE E) lbar (levyH (ihl (St := St)) e x0 f E u) (fun n => switchAt e x0 f (ihl n)) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n K hK => ?_, fun n K hK => ?_⟩
  · unfold switchAt; split_ifs <;> norm_num
  · unfold switchAt; split_ifs <;> norm_num
  · exact continuousOn_const.mul (continuousOn_const.mul (YH_contOn H))
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu (YH_pos H hK).le)
  · show levyAt e x0 f (ihl n) * (u * YH E K) ≤ lbar * YH E K
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlev _) (YH_pos H hK).le

end Main

/-- **The complete chain with chosen hours, when closures cannot pile up
(PROVED).** The conditions are on technology, patience, abilities, the cost of
work and the levy. If no node has more than `k` closures behind it, the
equilibrium of `HoursEquilibrium` exists for every law that gives each shock a
positive chance after every history. Nothing is asked of how likely a closure
is. -/
theorem hours_bounded [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E) {lbar : ℝ}
    (hσ : ∀ j, 1 < E.σ j) (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (he : ∀ j, 0 < E.e j) (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) {u : ℝ}
    (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (k : ℕ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ h, levyAt e x0 f h * u ≤ lbar) →
        (∀ n, runBefore (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) →
        ∃ S a, HoursEquilibrium e x0 f P E u (fun _ => m * (1 - E.P.δ) ^ k) M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := few_closures.{w'} (treeE_prim H hσ hβ hl hroom) (rentH_hyp H)
    hδ hδ1 (fun j => div_pos (eff_pos H (he j)) (Th_pos H)) hσ (YH_ratio_zero H) (YH_ratio_inf H)
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 f P k hx0 hP hP1 hlev hk => ?_⟩
  have hch := inst_chance (e := e) (f := f) hx0 hP hP1 (fail_le_one hP hP1)
  have hL := inst_ilevyH (e := e) (x0 := x0) (f := f) H hu hlev
  obtain ⟨S, a, hpl, hc, hbest, hv, hb⟩ := h St _ _ _ 1 k hch (levy_hours H hL) hk
  have hband : ∀ n, m * (1 - E.P.δ) ^ k ≤ KN E (itree St) S n ∧ KN E (itree St) S n ≤ M := hb
  have hK : ∀ n, 0 < KN E (itree St) S n := fun n =>
    (mul_pos h1 (pow_pos (by linarith) k)).trans_le (hband n).1
  have hj := fun j => joint_of_claims H hσ hL.kap_nonneg hch.p_pos hK j (hpl.feas j) (hc j)
    (hbest j) (hv j)
  exact ⟨S, a, fun j => (hj j).1, fun j => (hj j).2.1, fun j => (hj j).2.2.1,
    fun j => (hj j).2.2.2, hband, fun n => chain_hours_on (infinite_follows hP) H hx0 hu hpl (hK n)
      (by linarith [hlev (ihl n)])⟩

/-- **The complete chain with chosen hours and a levy that reacts (PROVED).**
When the levy after a failure covers the next shock, whatever it is, no two
closures come in a row. So the equilibrium exists with no last date, however
likely a failure is, and capital never falls below `m (1 - δ)`. -/
theorem hours_react [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E) {lbar : ℝ}
    (hσ : ∀ j, 1 < E.σ j) (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (he : ∀ j, 0 < E.e j) (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) {u : ℝ}
    (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ) (lo hi : ℕ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        lo * u ≤ lbar → hi * u ≤ lbar →
        (∀ h s, ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
          repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) →
        ∃ S a, HoursEquilibrium e x0 (raiseRule lo hi) P E u (fun _ => m * (1 - E.P.δ)) M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := hours_bounded.{w'} H hσ hβ hδ hδ1 he hl hroom hu
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 P lo hi hx0 hP hP1 hlo hhi hcost => ?_⟩
  have hr := h St e x0 (raiseRule lo hi) P 1 hx0 hP hP1 (fun h => by
      unfold levyAt raiseRule; split_ifs <;> assumption)
    (raise_runBefore_on (infinite_follows hP) hx0 fun h s _ => hcost h s)
  simpa only [pow_one] using hr

/-- **Plans behind an equilibrium with chosen hours**: they are feasible in the
tree economy and clear the market. -/
theorem HoursEquilibrium.plans [DecidableEq J] {St : Type*} [Fintype St] {e : St → Disturbance}
    {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {E : HEcon I κ J}
    (H : HReg E) {u : ℝ} {lo : IHist St → ℝ} {M : ℝ} {S : IHist St → ℝ} {a : I → IHist St → ℝ}
    (h : HoursEquilibrium e x0 f P E u lo M S a) :
    Plans (instH (itree St) ihl e x0 f P E u fun j => crraE (E.σ j)) S a :=
  ⟨fun j => (feas_iff H _ (fun n => (h.chain n).1.owned.1) j (a j)).mpr (h.joint j),
    fun n => (h.chain n).1.carried⟩

/-- **The complete chain with chosen hours and nothing left over (PROVED).**
The levy is one administration while financing is open and two after a failure.
The shocks are any but a surge in costs, however likely a failure is. The
equilibrium of `hours_react` exists, the institution's stock is one
administration while financing is open and zero after a failure, and goods
balance at every node with the levy split by use. -/
theorem hours_tight [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E) {lbar : ℝ}
    (hσ : ∀ j, 1 < E.σ j) (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (he : ∀ j, 0 < E.e j) (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) {u : ℝ}
    (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ),
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ S a, HoursEquilibrium e x0 (tightRule x0) P E u (fun _ => m * (1 - E.P.δ)) M S a ∧
          (∀ h, (FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = adminCost x0) ∧
            (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = 0)) ∧
          ∀ n i, (itree St).par i = some n →
            SplitH (itree St) ihl e x0 (tightRule x0) E u S a n i := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := hours_react.{w'} H hσ hβ hδ hδ1 he hl hroom hu
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 P hx0 hb hs hP hP1 hlev => ?_⟩
  have ht := tight_stock hx0 hb hs
  have h0 : 0 ≤ (adminCost x0 : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  obtain ⟨S, a, hE⟩ := h St e x0 P (adminCost x0) (2 * adminCost x0) hx0 hP hP1 (by linarith)
    (by push_cast; exact hlev) fun h s hc => ((ht h).2.2.2 s).2 hc
  exact ⟨S, a, hE, fun h => ⟨(ht h).2.1, (ht h).2.2.1⟩, fun n i hp =>
    split_hours_on (infinite_follows hP) H (hE.plans H) hp (hE.chain n).1.owned.1⟩

/-- **Any levy rule, when closures are rare (PROVED).** Closures may pile up
here. It is enough that a repair fails with chance at most `q` after every
history, with `q` small enough for `ClosureRare`. The equilibrium is that of
`hours_infinite`. -/
theorem hours_rare [DecidableEq J] [Nonempty I] {St : Type*} [Fintype St] [DecidableEq St]
    [Nonempty St] {E : HEcon I κ J} (H : HReg E) {lbar : ℝ} (hσ : ∀ j, 1 < E.σ j)
    (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (he : ∀ j, 0 < E.e j)
    (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
        (P : List St → St → ℝ) (q : ℝ), InstitutionalViability x0 → (∀ h s, 0 < P h s) →
        (∀ h, ∑ s, P h s = 1) → (∀ h, levyAt e x0 f h * u ≤ lbar) →
        (∀ h, failChance e x0 f P h ≤ q) → 0 ≤ q → q ≤ 1 → ClosureRare (treeE E) q →
        ∃ S a, HoursEquilibrium e x0 f P E u
          (lowK (treeE E) (itree St) (fun n => switchAt e x0 f (ihl n)) m) M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := hours_infinite (S := St) H hσ hβ hδ hδ1 he hl hroom
  refine ⟨m, M, h1, h2, h3, fun e x0 f P q hx0 hP hP1 hlev hq hq0 hq1 hrare => ?_⟩
  obtain ⟨S, a, hn, hj⟩ := h _ _ _ q (inst_chance (e := e) (f := f) hx0 hP hP1 hq)
    (inst_ilevyH (e := e) (x0 := x0) (f := f) H hu hlev) hq0 hq1 hrare
  have hK : ∀ n, 0 < KN E (itree St) S n := fun n =>
    (CompleteLoopTreeRange.lowK_pos (treeE_prim H hσ hβ hl hroom) hδ1 h1 n).trans_le (hn n).1.1
  exact ⟨S, a, fun j => (hj j).1, fun j => (hj j).2.1, fun j => (hj j).2.2.1,
    fun j => (hj j).2.2.2, fun n => (hn n).1, fun n => chain_hours_on
      (ut := fun j => crraE (E.σ j)) (infinite_follows hP) H hx0 hu
      ⟨fun j => (feas_iff H _ hK j (a j)).mpr (hj j).1, fun n => (hn n).2.2.2.1.symm⟩ (hK n)
      (by linarith [hlev (ihl n)])⟩

/-! ## NEGATIVE: what the two conditions on the levy are for -/

/-- **NEGATIVE: drop only the room in pay (`hroom`).** In every economy with
chosen hours, and for every institution, law of shocks and flat levy of
`L > 0` units, some unit cost `u` leaves a household with no feasible joint
plan of claims and hours, whatever capital is. So there is no equilibrium. -/
theorem hours_levy_NEGATIVE [DecidableEq J] {St : Type*} [Fintype St] {E : HEcon I κ J}
    (H : HReg E) (e : St → Disturbance) (x0 : InstitutionalState) (P : List St → St → ℝ) {L : ℕ}
    (hL : 0 < L) : ∃ u, 0 ≤ u ∧
      (∃ j, ∀ S b h, ¬ JointFeas E (itree St) (levyH ihl e x0 (fun _ _ => L) E u) S
        (fun n => switchAt e x0 (fun _ _ => L) (ihl n)) j b h) ∧
      ∀ lo M S a, ¬ HoursEquilibrium e x0 (fun _ _ => L) P E u lo M S a := by
  obtain ⟨j, lbar, hl, -, hno⟩ := CompleteLoopHoursInfinite.levy_too_large_inf_NEGATIVE (S := St) H
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have key : ∀ S b h, ¬ JointFeas E (itree St) (levyH ihl e x0 (fun _ _ => L) E (lbar / L)) S
      (fun n => switchAt e x0 (fun _ _ => L) (ihl n)) j b h := fun S b h hf => by
    have hT : levyH (ihl (St := St)) e x0 (fun _ _ => L) E (lbar / L)
        = fun _ K => lbar * YH E K := by
      funext n K
      show (L : ℝ) * (lbar / L * YH E K) = _
      field_simp
    rw [hT] at hf
    refine hno S b h fun n => ⟨(hf n).1, (hf n).2.1, ?_⟩
    have := (hf n).2.2.trans (min_le_right _ _)
    exact le_min (by linarith) this
  exact ⟨lbar / L, div_nonneg hl hL0.le, ⟨j, key⟩, fun lo M S a hE => key _ _ _ (hE.joint j)⟩

/-- **NEGATIVE: a levy reckoned at the old hours falls short.** Raise the wage
levy rate from `τ` to `τ'`, and reckon what it will bring from output at the
old rate. Let the repair cost exactly that. Households then work less, so the
wages of the hours they do work pay less than planned, no whole number of
units they pay for covers the repair, and financing closes. Drops the reading
of the levy at the hours that are chosen. -/
theorem planned_levy_NEGATIVE [DecidableEq J] {E : HEcon I κ J} (H : HReg E) {K C τ τ' : ℝ}
    (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ) (h : τ < τ') (h1 : τ' < 1 - E.P.α - E.P.γ)
    {x0 x : InstitutionalState} (hx0 : InstitutionalViability x0) (hx : SameCharter x0 x)
    {d : Disturbance} (hd : 0 < repairCost x d) :
    ∃ c, 0 < c ∧ repairCost x d * c = τ' * YM E K C τ ∧
      ∀ lev : ℕ, lev * c ≤ ∑ j, τ' / (1 - E.P.α - E.P.γ)
          * grossW (mkt E C τ') K (NM E K C τ') * E.e j * hM E K C τ' j →
        ¬ FinancingOpen (riskStep x0 x lev d) := by
  have hτ : 0 < τ' := h0.trans_lt h
  have hr : (0 : ℝ) < repairCost x d := Nat.cast_pos.2 hd
  have hY := YM_pos H hK hC h0 (h.trans h1)
  have hc : 0 < τ' * YM E K C τ / repairCost x d := div_pos (mul_pos hτ hY) hr
  refine ⟨_, hc, mul_div_cancel₀ _ hr.ne', fun lev hlev ho => ?_⟩
  rw [(market_clears H hK hC hτ.le h1).2.2.2.2.2.2.1] at hlev
  have h2 : (repairCost x d : ℝ) ≤ lev := Nat.cast_le.2 ((repair_iff hx0 hx lev d).2.1 ho)
  have h3 := mul_le_mul_of_nonneg_right h2 hc.le
  rw [mul_div_cancel₀ _ hr.ne'] at h3
  have h4 := mul_lt_mul_of_pos_left (levy_moves_hours H hK hC h0 h h1).2.1 hτ
  linarith

/-! ## Witness: yearly numbers, frequent failures, everyone works -/

section Witness

open CompleteLoopRepairInfinite (oftenP bool_cost bool_cut bool_le)
open CompleteLoopRepairTree (raise_levy)
open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness

/-- The condition on the odds fails for the yearly economy with chosen hours
when cuts come three dates out of four. -/
theorem often_hours_not_rare : ¬ ClosureRare (treeE yearH) (3 / 4) := fun h => by
  have h0 := h 0
  have e : (1 - (treeE yearH).P.δ) ^ (1 - (treeE yearH).σ 0) = 25 / 23 := by
    show (1 - 2 / 25 : ℝ) ^ (1 - (2 : ℝ)) = _
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [e] at h0
  norm_num [treeE, toEcon, yearH, scarceP, CompleteLoopCapitalRange.ordP] at h0

/-- **Witness: the complete chain with chosen hours, frequent failures and no
last date, with nothing left over (PROVED).** Yearly numbers. A cut comes three
dates out of four and closes financing whenever it is open. The levy is the
100 units the institution uses, `0.75%` of output, all of it on wages. After a
failed repair it is 200 units, with the rise paid by labour share. The
condition on the odds fails, compute earns a rent at the start, both households
work at every node, the stock never exceeds 100 units, and the equilibrium
exists. -/
theorem often_hours_witness :
    ¬ ClosureRare (treeE yearH) (3 / 4) ∧ 100 * (3 / 40000) = yearH.τ ∧
    0 < rentH yearH yearH.P.K0 ∧
    (∀ h, FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h) →
      ¬ FinancingOpen
        (stateAt shock canonicalInstitutionalState (raiseRule 100 200) (true :: h))) ∧
    (∀ h, (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h).budget ≤ 100) ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∃ S a,
      HoursEquilibrium shock canonicalInstitutionalState (raiseRule 100 200) oftenP yearH
        (3 / 40000) (fun _ => m * (1 - yearH.P.δ)) M S a ∧
      (∀ j n, 0 < hN yearH (itree Bool) S j n) ∧
      ∀ n i, (itree Bool).par i = some n → SplitH (itree Bool) ihl shock
        canonicalInstitutionalState (raiseRule 100 200) yearH (3 / 40000) S a n i := by
  have hv := canonical_institutional_viability
  refine ⟨often_hours_not_rare, by norm_num [yearH], yearH_rent, fun h ho hx => ?_, fun h => ?_,
    ?_⟩
  · have h1 : repairCost (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h)
        (shock true) ≤ raiseRule 100 200 h _ := (viable_cons_iff hv h true).2.1 hx
    rw [bool_cut, (raise_levy hv 100 200 h).1 ho] at h1
    omega
  · have hst := tight_stock (e := shock) hv canonical_tight.1 (fun s => by cases s <;> decide) h
    by_cases ho : FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h)
    · exact (hst.2.1 ho).le
    · exact (hst.2.2.1 ho).le.trans (Nat.zero_le _)
  · obtain ⟨m, M, h1, h2, h3, h⟩ := hours_tight yearH_reg (lbar := 1 / 50)
      (fun _ => by norm_num [yearH])
      (fun j => by fin_cases j <;> norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (fun j => by fin_cases j <;> norm_num [yearH]) (by norm_num)
      (by rw [yearH_nu]; norm_num [yearH]) (u := 3 / 40000) (by norm_num)
    obtain ⟨S, a, hE, -, hsp⟩ := h Bool shock canonicalInstitutionalState oftenP hv
      canonical_tight.1 (fun s => by cases s <;> decide)
      (fun _ b => by cases b <;> norm_num [oftenP]) (fun _ => by norm_num [oftenP])
      (by rw [canonical_tight.2]; norm_num)
    exact ⟨m, M, h1, h2, h3, S, a, hE, fun j n => (hE.chain n).1.works j
      (by fin_cases j <;> norm_num [yearH]), hsp⟩

/-- **Witness: a flat levy at chosen hours, when cuts are rare (PROVED).** A
cut with chance `1/4` and a flat levy of 150 units, all on wages. Failures can
come in runs of any length. -/
theorem flat_hours_witness : ∃ lo M S a,
    HoursEquilibrium shock canonicalInstitutionalState flatLevy cutP yearH (1 / 20000)
      lo M S a := by
  have hv := canonical_institutional_viability
  obtain ⟨m, M, h1, h2, h3, h⟩ := hours_rare (St := Bool) yearH_reg (lbar := 1 / 50)
    (fun _ => by norm_num [yearH])
    (fun j => by fin_cases j <;> norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (fun j => by fin_cases j <;> norm_num [yearH]) (by norm_num)
    (by rw [yearH_nu]; norm_num [yearH]) (u := 1 / 20000) (by norm_num)
  have hq : ∀ h, Covered shock canonicalInstitutionalState flatLevy h false := fun h => by
    show 2 * adminCost (stI h) - (stI h).budget ≤ 150
    obtain ⟨h4, h5⟩ := stI_inv h
    omega
  exact ⟨_, M, h shock canonicalInstitutionalState flatLevy cutP (1 / 4) hv
    (fun _ b => by cases b <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (fun h => by show ((150 : ℕ) : ℝ) * _ ≤ _; norm_num) (fun h => by
      rw [failChance_eq, Fintype.sum_bool, ite_eq_left (hq h)]
      split_ifs <;> norm_num [cutP]) (by norm_num) (by norm_num)
    CompleteLoopHoursInfinite.yearH_rare⟩

/-- **`planned_levy_NEGATIVE` at yearly numbers.** Raise the wage levy from
`0.75%` to `1%` to pay for a cut, at the starting capital, and reckon it at
the old hours. The repair fails. -/
theorem planned_year_NEGATIVE : ∃ c, 0 < c ∧
    200 * c = 1 / 100 * YM yearH 64 (capTot yearH.P) (3 / 400) ∧
    ∀ lev : ℕ, lev * c ≤ ∑ j, 1 / 100 / (1 - yearH.P.α - yearH.P.γ)
        * grossW (mkt yearH (capTot yearH.P) (1 / 100)) 64 (NM yearH 64 (capTot yearH.P) (1 / 100))
        * yearH.e j * hM yearH 64 (capTot yearH.P) (1 / 100) j →
      ¬ FinancingOpen (riskStep canonicalInstitutionalState canonicalInstitutionalState lev
        (shock true)) := by
  have hv := canonical_institutional_viability
  have hr : repairCost canonicalInstitutionalState (shock true) = 200 := bool_cut flatLevy []
  have := planned_levy_NEGATIVE yearH_reg (K := 64) (by norm_num) (capTot_pos yearH_reg.reg)
    (τ := 3 / 400) (τ' := 1 / 100) (by norm_num) (by norm_num)
    (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP]) hv
    (stateAt_charter (e := shock) (f := flatLevy) []) (d := shock true) (by
      show 0 < repairCost canonicalInstitutionalState (shock true); rw [hr]; norm_num)
  simpa only [stateAt, hr, Nat.cast_ofNat] using this

end Witness

end CompleteLoopRepairHours

#print axioms CompleteLoopRepairHours.cns_eq
#print axioms CompleteLoopRepairHours.work_total
#print axioms CompleteLoopRepairHours.due_ell
#print axioms CompleteLoopRepairHours.goods_hours
#print axioms CompleteLoopRepairHours.chain_hours_on
#print axioms CompleteLoopRepairHours.split_hours_on
#print axioms CompleteLoopRepairHours.joint_of_claims
#print axioms CompleteLoopRepairHours.inst_ilevyH
#print axioms CompleteLoopRepairHours.hours_bounded
#print axioms CompleteLoopRepairHours.hours_react
#print axioms CompleteLoopRepairHours.HoursEquilibrium.plans
#print axioms CompleteLoopRepairHours.hours_tight
#print axioms CompleteLoopRepairHours.hours_rare
#print axioms CompleteLoopRepairHours.hours_levy_NEGATIVE
#print axioms CompleteLoopRepairHours.planned_levy_NEGATIVE
#print axioms CompleteLoopRepairHours.often_hours_not_rare
#print axioms CompleteLoopRepairHours.often_hours_witness
#print axioms CompleteLoopRepairHours.flat_hours_witness
#print axioms CompleteLoopRepairHours.planned_year_NEGATIVE
