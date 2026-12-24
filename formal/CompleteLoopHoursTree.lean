/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursBlock
import CompleteLoopTreeRangeWitness

/-!
# Chosen hours on the event tree

**Status: PROVED.**

`CompleteLoopTreeRange` proves that an economy with production has an
equilibrium on every finite event tree, with the capital range derived from
technology and patience. Labour is fixed there. This file lets households
choose their hours at every node, and gives up the two conditions that
`CompleteLoopHoursBlock` keeps: given paths, and an assumed bound on returns.

## Why the tree's proof applies

With the preferences of `CompleteLoopHours` hours depend on the net wage and
not on wealth. So output, rent and pay at a node are functions of the
capital there. The tree economy at chosen hours (`hoursTree`) is the tree's
own production economy `prodTree`, with output `YH`, compute rent at chosen
hours, and the cost of work added to the levy. Each condition of
`tree_from_primitives` is a theorem here:

- output per unit of capital has no bound near zero and vanishes at large
  capital (`YH_ratio_zero`, `YH_ratio_inf`, **PROVED**);
- the conditions on technology (`treeE_prim`, **PROVED**) and on rent
  (`rentH_hyp`, **PROVED**).

## Results

- `solved_of_tree` (**PROVED**): an equilibrium of that economy is one with
  chosen hours. At every node the labour and compute markets clear at the
  hours households choose, claims add up to capital, dues add up to the levy,
  goods balance with actual consumption, and consumption exceeds the cost of
  work. No joint plan of claims and hours, chosen node by node, is better for
  any household.
- `hours_tree` (**PROVED**): existence from primitives. One range serves every
  finite tree, whatever its length, chances, closures and levies in goods, as
  long as the levy leaves room in pay (`hroom`).
- `hours_tree_witness` (**PROVED**, non-vacuity): yearly numbers on the tree of
  the institution's shocks. Compute is scarce at the start and its rent goes
  to claims, and a budget cut closes financing.

## NEGATIVE

- `levy_too_large_NEGATIVE`: drop only `hroom`. In every economy some levy
  leaves a worker with no feasible plan, already on the tree with one node.

## Limits

- **The wage levy rate and compute capacity are the same at every node.**
  `prodTree` has one output function for all nodes, and at chosen hours the
  wage levy rate and capacity are inside it. The rest of the levy is by
  labour share and may differ by node and with capital. It is a rebate where
  the levy is below the part on wages.
- Every household works, curvature is above one, and depreciation is strictly
  between zero and one, as in `CompleteLoopTreeRange`. A pure owner is not
  covered.
- The tree is finite. Nothing is voted on.
- Wealth does not change hours. The preference rules it out.
- At a node with partly closed financing, the part a household may save is
  counted from its resources net of the cost of work.
- Rival plans are compared at positive consumption net of the cost of work.
- The witness numbers are an example and are not fitted to data. Rent is shown
  to be positive at the root only.
-/

namespace CompleteLoopHoursTree

universe w

open Filter Topology Finset
open Set (Ioi)
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
open CompleteLoopVoteEconomy CompleteLoopHours CompleteLoopHoursMarket CrraGeneralSigma
open CompleteLoopJoins (theta)
open CompleteLoopOneChain (Econ capI)
open CompleteLoopCapitalRange (Prim)
open CompleteLoopTree (TreeEcon Kof ain Vof capOf VA capA cnsA valA)
open CompleteLoopTreeEconomy (prodTree TreeEq retN goods_node)
open CompleteLoopTreeRange (RentHyp NodeData TreeSolved lowK tree_from_primitives)

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Output at chosen hours, near zero and at large capital -/

section Ratio

variable {E : HEcon I κ J} (H : HReg E)
include H

omit H in
/-- One power branch of output per unit of capital. -/
theorem branch_form {b a r : ℝ} (hb : 0 < b) (hr : r < qx E) {x : ℝ} (hx : 0 < x) :
    ((b * x ^ a) ^ (1 / (qx E - r))) ^ qx E / x
      = b ^ (1 / (qx E - r) * qx E) * x ^ (-(1 - a * qx E / (qx E - r))) := by
  have hd := (sub_pos.mpr hr).ne'
  have hxa := (Real.rpow_pos_of_pos hx a).le
  rw [← Real.rpow_mul (mul_nonneg hb.le hxa), Real.mul_rpow hb.le hxa, ← Real.rpow_mul hx.le,
    show a * (1 / (qx E - r) * qx E) = a * qx E / (qx E - r) by ring,
    show -(1 - a * qx E / (qx E - r)) = a * qx E / (qx E - r) - 1 by ring,
    Real.rpow_sub_one hx.ne']
  ring

/-- Both branches have an exponent below one in capital. -/
theorem branch_exp : 0 < 1 - theta E.P * qx E / (qx E - r1 E.P) ∧
    0 < 1 - E.P.α * qx E / (qx E - r2 E.P) := by
  have hq := qx_gt H
  obtain ⟨h0, h1⟩ := theta_mem H
  have hα := H.reg.α_pos
  have hγ := H.reg.γ_pos
  have hag := one_sub_ag_pos H
  constructor
  · rw [sub_pos, div_lt_one (sub_pos.mpr (r1_lt H)), r1_eq H]
    nlinarith
  · rw [sub_pos, div_lt_one (sub_pos.mpr (r2_lt H))]
    unfold r2
    nlinarith

theorem YH_ratio_form {x : ℝ} (hx : 0 < x) : YH E x / x
    = min ((gK E * D1 E.P) ^ (1 / (qx E - r1 E.P) * qx E)
        * x ^ (-(1 - theta E.P * qx E / (qx E - r1 E.P))))
      ((gK E * D2 E.P) ^ (1 / (qx E - r2 E.P) * qx E)
        * x ^ (-(1 - E.P.α * qx E / (qx E - r2 E.P)))) / gK E := by
  have hg := gK_pos H
  have h1 := N1_pos H hx
  have h2 := N2_pos H hx
  have hq : 0 ≤ qx E := by linarith [qx_gt H]
  rw [← branch_form (mul_pos hg (D1_pos H.reg)) (r1_lt H) hx,
    ← branch_form (mul_pos hg (D2_pos H.reg)) (r2_lt H) hx, YH_eq H hx]
  show min (N1 E x) (N2 E x) ^ qx E / gK E / x = min (N1 E x ^ qx E / x) (N2 E x ^ qx E / x) / gK E
  rw [div_right_comm, min_div_div_right hx.le, min_rpow h1.le h2.le hq]

/-- **Output per unit of capital is unbounded near zero capital (PROVED).** -/
theorem YH_ratio_zero : Tendsto (fun K => YH E K / K) (𝓝[>] 0) atTop := by
  obtain ⟨e1, e2⟩ := branch_exp H
  have hg := gK_pos H
  have t1 := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr e1)).const_mul_atTop
    (Real.rpow_pos_of_pos (mul_pos hg (D1_pos H.reg)) (1 / (qx E - r1 E.P) * qx E))
  have t2 := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr e2)).const_mul_atTop
    (Real.rpow_pos_of_pos (mul_pos hg (D2_pos H.reg)) (1 / (qx E - r2 E.P) * qx E))
  refine Tendsto.congr' (f₁ := fun x => min ((gK E * D1 E.P) ^ (1 / (qx E - r1 E.P) * qx E)
        * x ^ (-(1 - theta E.P * qx E / (qx E - r1 E.P))))
      ((gK E * D2 E.P) ^ (1 / (qx E - r2 E.P) * qx E)
        * x ^ (-(1 - E.P.α * qx E / (qx E - r2 E.P)))) / gK E) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (YH_ratio_form H hx).symm
  · refine Tendsto.atTop_div_const hg (tendsto_atTop.mpr fun b => ?_)
    filter_upwards [tendsto_atTop.mp t1 b, tendsto_atTop.mp t2 b] with x h1 h2
    exact le_min h1 h2

/-- **Output per unit of capital vanishes at large capital (PROVED).** -/
theorem YH_ratio_inf : Tendsto (fun K => YH E K / K) atTop (𝓝 0) := by
  obtain ⟨e1, -⟩ := branch_exp H
  have hg := gK_pos H
  have t1 := ((tendsto_rpow_neg_atTop e1).const_mul
    ((gK E * D1 E.P) ^ (1 / (qx E - r1 E.P) * qx E))).div_const (gK E)
  rw [mul_zero, zero_div] at t1
  refine squeeze_zero' ?_ ?_ t1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (div_pos (YH_pos H hx) hx).le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [YH_ratio_form H hx]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hg.le

end Ratio

/-! ## The tree economy at chosen hours -/

section Defs

variable (E : HEcon I κ J)

/-- The economy whose output is output at chosen hours, with the cost of work
counted as a levy. -/
noncomputable def treeE : Econ I κ J := { toEcon E with lam := fun _ => workShare E }

/-- Compute rent at chosen hours and full capacity. -/
noncomputable def rentH (K : ℝ) : ℝ := rentM E K (capTot E.P) E.τ

/-- The return on claims, with compute rent. -/
noncomputable def retH (K : ℝ) : ℝ := (E.P.α * YH E K + (1 - E.P.δ) * K + rentH E K) / K

variable {Nd : Type*} (tr : CompleteLoopTree.Tree Nd) (Tx : Nd → ℝ → ℝ) (S : Nd → ℝ)

/-- Capital at a node. -/
def KN (n : Nd) : ℝ :=
  match tr.par n with
  | none => E.P.K0
  | some m => S m

/-- Claims household `j` brings into a node under the plan `b`. -/
def inN (j : I) (b : Nd → ℝ) (n : Nd) : ℝ :=
  match tr.par n with
  | none => E.P.x0 j * E.P.K0
  | some m => b m

/-- The part of the levy `Tx`, in goods, that household `j` pays by labour share. -/
noncomputable def headN (j : I) (n : Nd) : ℝ :=
  ell E j * (Tx n (KN E tr S n) - E.τ * YH E (KN E tr S n))

/-- Consumption of household `j` at a node, from its budget, when it holds
the plan `b` and works `h`. -/
noncomputable def consN (j : I) (b h : Nd → ℝ) (n : Nd) : ℝ :=
  retH E (KN E tr S n) * inN E tr j b n + wK E (KN E tr S n) * E.e j * h n
    - headN E tr Tx S j n - b n

/-- Hours household `j` works at a node. -/
noncomputable def hN (j : I) (n : Nd) : ℝ := nK E j (KN E tr S n)

/-- Resources of household `j` at a node, net of the cost of its hours. -/
noncomputable def resN (j : I) (b h : Nd → ℝ) (n : Nd) : ℝ :=
  consN E tr Tx S j b h n + b n - cost E.ψ (E.χ j) (h n)

/-- **A feasible joint plan** of claims and hours: hours and claims are never
negative, and claims carried out of a node are at most the household's
resources net of the cost of work, or undepreciated claims where financing
is closed. -/
def JointFeas (kap : Nd → ℝ) (j : I) (b h : Nd → ℝ) : Prop :=
  ∀ n, 0 ≤ h n ∧ 0 ≤ b n ∧
    b n ≤ min (kap n * resN E tr Tx S j b h n + (1 - kap n) * (1 - E.P.δ) * inN E tr j b n)
      (resN E tr Tx S j b h n)

/-- Discounted expected utility of consumption net of the cost of work. -/
noncomputable def valN [Fintype Nd] (pr : Nd → ℝ) (j : I) (b h : Nd → ℝ) : ℝ :=
  ∑ n, E.P.β j ^ tr.rank n * pr n
    * crraUtility (E.σ j) (consN E tr Tx S j b h n - cost E.ψ (E.χ j) (h n))

/-- What household `j` owes at a node: the levy on its wages and its part by labour share. -/
noncomputable def duesN (j : I) (n : Nd) : ℝ :=
  E.τ / (1 - E.P.α - E.P.γ) * grossW E (KN E tr S n) (LN E (KN E tr S n)) * E.e j * hN E tr S j n
    + headN E tr Tx S j n

/-- **An equilibrium on the tree in which households choose their hours.** -/
def HoursTreeSolved [Fintype Nd] [DecidableEq J] (kap pr lo : Nd → ℝ) (M : ℝ) : Prop :=
  ∃ d, 0 < d ∧ ∃ (S : Nd → ℝ) (a : I → Nd → ℝ),
    (∀ n,
      -- capital stays in the derived range
      (lo n ≤ KN E tr S n ∧ KN E tr S n ≤ M) ∧
      -- the labour and compute markets clear at the hours households choose
      MarketProps E (KN E tr S n) (capTot E.P) E.τ ∧
      -- claims add up to capital, on the way in and on the way out
      ∑ j, inN E tr j (a j) n = KN E tr S n ∧ ∑ j, a j n = S n ∧
      -- dues add up to the levy
      ∑ j, duesN E tr Tx S j n = Tx n (KN E tr S n) ∧
      -- goods balance with actual consumption: compute uses up its running cost only
      ∑ j, consN E tr Tx S j (a j) (hN E tr S j) n + S n + Tx n (KN E tr S n)
          + uc E.P * min (computeAt (atL E.P (LN E (KN E tr S n))) (KN E tr S n)) (capTot E.P)
        = YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n) ∧
    ∀ j, JointFeas E tr Tx S kap j (a j) (hN E tr S j) ∧
      -- consumption exceeds the cost of work by at least `d`
      (∀ n, d ≤ consN E tr Tx S j (a j) (hN E tr S j) n - cost E.ψ (E.χ j) (hN E tr S j n)) ∧
      -- no joint plan of claims and hours is better
      ∀ b h, JointFeas E tr Tx S kap j b h →
        (∀ n, 0 < consN E tr Tx S j b h n - cost E.ψ (E.χ j) (h n)) →
        valN E tr Tx S pr j b h ≤ valN E tr Tx S pr j (a j) (hN E tr S j)

end Defs

/-! ## The tree's existence theorem applies -/

section Main

variable {E : HEcon I κ J} (H : HReg E)
include H

/-- **The conditions of the tree's existence proof hold (PROVED).** -/
theorem treeE_prim {lbar : ℝ} (hσ : ∀ j, 1 < E.σ j) (hβ : ∀ j, E.P.β j < 1) (hl : 0 ≤ lbar)
    (hroom : lbar - E.τ < nu E / (1 + E.ψ)) : Prim (treeE E) (lbar + workShare E) where
  reg := H.reg
  Y_pos := fun hK => YH_pos H hK
  Y_mono := fun hK h => YH_mono H hK h
  Y_cont := YH_contOn H
  Y_anti := fun hK h => YH_ratio_anti H hK h
  σ_pos := fun j => lt_trans one_pos (hσ j)
  σ_ne_one := fun j => (hσ j).ne'
  β_lt_one := hβ
  δ_nonneg := H.δ_nonneg
  ℓ_nonneg := ell_nonneg H
  ℓ_sum := ell_sum H
  lam_nonneg := fun _ => workShare_nonneg H
  lam_le := fun _ => by show workShare E ≤ _; linarith
  levy := by
    show E.P.α + E.P.γ + (lbar + workShare E) < 1
    rw [← workShare_eq H] at hroom
    unfold nu at hroom
    linarith

/-- Compute rent at chosen hours meets the tree's conditions on rent. -/
theorem rentH_hyp [DecidableEq J] : RentHyp (treeE E) (rentH E) where
  nonneg := fun {K} hK => rentC_nonneg (atL_regular H.reg
    (NM_pos H hK (capTot_pos H.reg) H.τ_nonneg H.wage_room)) (αγ_lt H) (capTot_pos H.reg) hK
  le := fun {K} hK => by
    have hC := capTot_pos H.reg
    have h := rentC_le (atL_regular H.reg (NM_pos H hK hC H.τ_nonneg H.wage_room)) hC hK
    rw [← YM_eq_outC H hK hC H.τ_nonneg H.wage_room, CompleteLoopHoursBlock.YM_chain H] at h
    exact h
  cont := (rentM_contOn H).comp
    (f := fun K : ℝ => ((K, capTot E.P, E.τ) : ℝ × ℝ × ℝ)) (by fun_prop)
    fun K hK => ⟨hK, capTot_pos H.reg, H.τ_nonneg, H.wage_room⟩

/-- Labour at chosen hours is the chain's at full capacity. -/
theorem NM_chain (K : ℝ) : NM E K (capTot E.P) E.τ = LN E K := by
  have hc := capTot_atCap (capTot_pos H.reg) (capTot E.P)
  have h2 : N2 (mkt E (capTot E.P) E.τ) K = N2 E K := by
    unfold N2
    rw [show D2 (mkt E (capTot E.P) E.τ).P = D2 E.P by
      show E.P.A * capTot (atCap E.P (capTot E.P)) ^ E.P.γ = _
      rw [hc]; rfl]
    rfl
  unfold NM LN
  rw [h2]; rfl

theorem rentH_eq {K : ℝ} : rentH E K = E.P.γ * YH E K
    - uc E.P * min (computeAt (atL E.P (LN E K)) K) (capTot E.P) := by
  unfold rentH rentM rentC
  rw [NM_chain H]
  rfl

/-- Household `j`'s income in the tree economy is its pay less the cost of its
hours and its part of the levy by labour share. -/
theorem income_eq {K : ℝ} (hK : 0 < K) (j : I) (T : ℝ) :
    ell E j * ((1 - E.P.α - E.P.γ) * YH E K - (T + workShare E * YH E K))
      = wK E K * E.e j * nK E j K - cost E.ψ (E.χ j) (nK E j K)
        - ell E j * (T - E.τ * YH E K) := by
  have h1 := (one_add_psi H).ne'
  rw [cost_share H hK, net_pay H hK]
  unfold workShare nu
  field_simp
  ring

end Main

/-! ## From the tree's equilibrium to chosen hours -/

section Join

variable {E : HEcon I κ J} (H : HReg E) {Nd : Type*} {tr : CompleteLoopTree.Tree Nd}
  {Tx : Nd → ℝ → ℝ} {S : Nd → ℝ} {kap pr : Nd → ℝ}
include H

/-- The tree economy that `tree_from_primitives` solves. -/
noncomputable def hoursTree (E : HEcon I κ J) (tr : CompleteLoopTree.Tree Nd) (Tx : Nd → ℝ → ℝ)
    (kap pr : Nd → ℝ) (ut : I → ℝ → ℝ) : TreeEcon Nd I :=
  prodTree (treeE E) (rentH E) tr (fun n K => Tx n K + workShare E * YH E K) kap pr ut

/-- Wealth in the tree economy is resources net of the cost of the best hours. -/
theorem VA_eq (ut : I → ℝ → ℝ) (j : I) (b : Nd → ℝ) (n : Nd) (hK : 0 < KN E tr S n) :
    VA (hoursTree E tr Tx kap pr ut) S j b n = resN E tr Tx S j b (hN E tr S j) n := by
  have e : VA (hoursTree E tr Tx kap pr ut) S j b n
      = retH E (KN E tr S n) * inN E tr j b n
        + ell E j * ((1 - E.P.α - E.P.γ) * YH E (KN E tr S n)
          - (Tx n (KN E tr S n) + workShare E * YH E (KN E tr S n))) := rfl
  rw [e, income_eq H hK j]
  unfold resN consN headN hN
  ring

/-- No hours give a household more resources than its best hours. -/
theorem resN_le (j : I) (b h : Nd → ℝ) (n : Nd) (hK : 0 < KN E tr S n) (hn : 0 ≤ h n) :
    resN E tr Tx S j b h n ≤ resN E tr Tx S j b (hN E tr S j) n := by
  have := (hrs_best H.ψ_pos (H.χ_pos j) (mul_nonneg (wK_pos H hK).le (H.e_nonneg j)) hn).1
  unfold resN consN
  change _ ≤ _ + wK E (KN E tr S n) * E.e j * hrs E.ψ (E.χ j) (wK E (KN E tr S n) * E.e j) - _ - _ + _
    - cost E.ψ (E.χ j) (hrs E.ψ (E.χ j) (wK E (KN E tr S n) * E.e j))
  linarith

theorem feas_iff (ut : I → ℝ → ℝ) (hK : ∀ n, 0 < KN E tr S n) (j : I) (b : Nd → ℝ) :
    CompleteLoopTree.Feasible (hoursTree E tr Tx kap pr ut) S j b
      ↔ JointFeas E tr Tx S kap j b (hN E tr S j) := by
  have hcap : ∀ n, capA (hoursTree E tr Tx kap pr ut) S j b n
      = min (kap n * resN E tr Tx S j b (hN E tr S j) n
        + (1 - kap n) * (1 - E.P.δ) * inN E tr j b n) (resN E tr Tx S j b (hN E tr S j) n) := by
    intro n
    rw [← VA_eq H ut j b n (hK n)]; rfl
  unfold CompleteLoopTree.Feasible JointFeas
  simp only [hcap]
  exact ⟨fun h n => ⟨nK_nonneg H (hK n) j, h n⟩, fun h n => (h n).2⟩

/-- **From the tree economy to chosen hours (PROVED).** -/
theorem solved_of_tree [Fintype Nd] [DecidableEq J] (hσ : ∀ j, 1 < E.σ j) (hpr : ∀ n, 0 < pr n)
    (hkap : ∀ n, 0 ≤ kap n) {lo : Nd → ℝ} (hlo : ∀ n, 0 < lo n) {M : ℝ}
    (h : TreeSolved (treeE E) (rentH E) tr (fun n K => Tx n K + workShare E * YH E K) kap pr lo M) :
    HoursTreeSolved E tr Tx kap pr lo M := by
  obtain ⟨d, hd, -, S, a, hEq, hband, hcons, hbest⟩ := h 1 one_pos
  have hband' : ∀ n, lo n ≤ KN E tr S n ∧ KN E tr S n ≤ M := hband
  have hK : ∀ n, 0 < KN E tr S n := fun n => (hlo n).trans_le (hband' n).1
  have hcns : ∀ (ut : I → ℝ → ℝ) j b n, cnsA (hoursTree E tr Tx kap pr ut) S j b n
      = consN E tr Tx S j b (hN E tr S j) n - cost E.ψ (E.χ j) (hN E tr S j n) := by
    intro ut j b n
    unfold cnsA
    rw [VA_eq H ut j b n (hK n)]
    unfold resN; ring
  have hin : ∀ n, ∑ j, inN E tr j (a j) n = KN E tr S n :=
    CompleteLoopTreeEconomy.ain_total H.reg.x0_sum hEq
  refine ⟨d, hd, S, a, fun n => ⟨hband' n, market_clears H (hK n) (capTot_pos H.reg) H.τ_nonneg
      H.wage_room, hin n, (hEq.clear n).symm, ?_, ?_⟩, fun j =>
    ⟨(feas_iff H _ hK j (a j)).mp (hEq.feas j), fun n => ?_, fun b h hbh hpos => ?_⟩⟩
  · have hdue : ∀ j, duesN E tr Tx S j n = ell E j * Tx n (KN E tr S n) := fun j => by
      have hN0 := (LN_pos H (hK n)).ne'
      have hag := (one_sub_ag_pos H).ne'
      have hs : E.e j * hN E tr S j n = ell E j * LN E (KN E tr S n) := ehours_share H (hK n) j
      have hg : grossW E (KN E tr S n) (LN E (KN E tr S n))
          = (1 - E.P.α - E.P.γ) * YH E (KN E tr S n) / LN E (KN E tr S n) := rfl
      unfold duesN headN
      rw [mul_assoc, hs, hg]
      field_simp
      ring
    simp only [hdue]
    rw [← sum_mul, ell_sum H, one_mul]
  · have hg := goods_node (E := treeE E) (rn := rentH E) H.reg.x0_sum (ell_sum H) hEq n (hK n)
    have h1 : ∑ j, cnsA (hoursTree E tr Tx kap pr (fun j => CompleteLoopTreeRange.flat (E.σ j) d))
        S j (a j) n = ∑ j, consN E tr Tx S j (a j) (hN E tr S j) n
          - workShare E * YH E (KN E tr S n) := by
      simp only [hcns]
      rw [sum_sub_distrib]
      congr 1
      have : ∀ j, cost E.ψ (E.χ j) (hN E tr S j n)
          = ell E j * (workShare E * YH E (KN E tr S n)) := fun j => by
        refine (cost_share H (hK n) j).trans ?_
        unfold workShare; ring
      simp only [this]
      rw [← sum_mul, ell_sum H, one_mul]
    have h2 : ∑ j, cnsA (hoursTree E tr Tx kap pr (fun j => CompleteLoopTreeRange.flat (E.σ j) d))
        S j (a j) n + S n + (Tx n (KN E tr S n) + workShare E * YH E (KN E tr S n))
        + (E.P.γ * YH E (KN E tr S n) - rentH E (KN E tr S n))
        = YH E (KN E tr S n) + (1 - E.P.δ) * KN E tr S n := hg
    rw [h1, rentH_eq H] at h2
    linarith
  · rw [← hcns]; exact hcons j n
  · have hle : ∀ n, consN E tr Tx S j b h n - cost E.ψ (E.χ j) (h n)
        ≤ cnsA (hoursTree E tr Tx kap pr fun j => crraUtility (E.σ j)) S j b n := fun n => by
      have := resN_le H (Tx := Tx) j b h n (hK n) (hbh n).1
      rw [hcns]
      unfold resN at this
      have e : ∀ x, consN E tr Tx S j b x n + b n - b n = consN E tr Tx S j b x n := fun x => by ring
      linarith [e h, e (hN E tr S j)]
    have hfeas : CompleteLoopTree.Feasible (hoursTree E tr Tx kap pr
        fun j => crraUtility (E.σ j)) S j b := by
      refine (feas_iff H _ hK j b).mpr fun n => ⟨nK_nonneg H (hK n) j, (hbh n).2.1,
        (hbh n).2.2.trans ?_⟩
      have := resN_le H (Tx := Tx) j b h n (hK n) (hbh n).1
      exact min_le_min (by linarith [mul_le_mul_of_nonneg_left this (hkap n)]) this
    have h1 := hbest j b hfeas fun n => (hpos n).trans_le (hle n)
    have h2 : valN E tr Tx S pr j b h
        ≤ valA (hoursTree E tr Tx kap pr fun j => crraUtility (E.σ j)) S j b := by
      unfold valN valA
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg (H.reg.β_pos j).le _) (hpr n).le)
      exact crra_mono (by linarith [hσ j]) (hσ j).ne' (hpos n) (hle n)
    refine h2.trans (h1.trans (le_of_eq ?_))
    unfold valN valA
    refine sum_congr rfl fun n _ => ?_
    have := hcns (fun j => crraUtility (E.σ j)) j (a j) n
    exact congrArg (fun x => E.P.β j ^ tr.rank n * pr n * crraUtility (E.σ j) x) this

/-- **Chosen hours on every event tree, from primitives (PROVED).** No path
is given and no condition on returns or on the capital range is assumed. One
range serves every finite tree, whatever its length, its chances, its levies
in goods and its closures. -/
theorem hours_tree [DecidableEq J] [Nonempty I] {lbar : ℝ} (hσ : ∀ j, 1 < E.σ j)
    (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (he : ∀ j, 0 < E.e j)
    (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
        (Tx : Nd → ℝ → ℝ) (kap pr : Nd → ℝ), NodeData (treeE E) lbar tr Tx kap pr →
        HoursTreeSolved E tr Tx kap pr (lowK (treeE E) tr kap m) M := by
  have p := treeE_prim H hσ hβ hl hroom
  have hws := workShare_nonneg H
  obtain ⟨m, M, h1, h2, h3, h⟩ := tree_from_primitives.{w} p (rentH_hyp H) hδ hδ1
    (fun j => div_pos (eff_pos H (he j)) (Th_pos H)) hσ (YH_ratio_zero H) (YH_ratio_inf H)
  refine ⟨m, M, h1, h2, h3, fun Nd _ _ tr Tx kap pr D => ?_⟩
  refine solved_of_tree H hσ D.p_pos D.kap_nonneg
    (CompleteLoopTreeRange.lowK_pos p hδ1 h1) (h Nd tr _ kap pr ?_)
  exact
    { p_pos := D.p_pos
      p_sum := D.p_sum
      kap_nonneg := D.kap_nonneg
      kap_le := D.kap_le
      tx_cont := fun n => (D.tx_cont n).add (continuousOn_const.mul (YH_contOn H))
      tx_nonneg := fun n K hK =>
        add_nonneg (D.tx_nonneg n K hK) (mul_nonneg hws (YH_pos H hK).le)
      tx_le := fun n K hK => by
        have : Tx n K ≤ lbar * YH E K := D.tx_le n K hK
        show Tx n K + workShare E * YH E K ≤ (lbar + workShare E) * YH E K
        linarith }

end Join

/-! ## Witness: yearly numbers with chosen hours -/

section Witness

open CompleteLoopTree (Hist histTree)
open CompleteLoopRepairRisk (nodeProb)
open CompleteLoopTreeRangeWitness

/-- The cost weight at which labour is one at the starting capital. -/
noncomputable def yearχ : ℝ := 5 * (49 / 80) * outR scarceP 64

/-- **The yearly economy with chosen hours.** Technology, patience and claims
are those of `CompleteLoopTreeRangeWitness.yearE`. The two households have
efficiency `1` and `2`, hours respond one for one to pay, and the levy of
`0.75` per cent of output is all on wages. -/
noncomputable def yearH : HEcon (Fin 2) (Fin 1) (Fin 1) where
  P := scarceP
  σ := fun _ => 2
  e := ![1, 2]
  χ := fun _ => yearχ
  ψ := 1
  τ := 3 / 400
  lam := fun _ => 3 / 400
  shi := 0

theorem yearχ_pos : 0 < yearχ :=
  mul_pos (by norm_num) (outR_pos scarceP_regular (by norm_num))

theorem yearH_reg : HReg yearH where
  reg := scarceP_regular
  δ_nonneg := by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP]
  ψ_pos := by norm_num [yearH]
  e_nonneg := fun j => by fin_cases j <;> norm_num [yearH]
  works := ⟨0, by norm_num [yearH]⟩
  χ_pos := fun _ => yearχ_pos
  τ_nonneg := by norm_num [yearH]
  wage_room := by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP]

theorem yearH_nu : nu yearH = 49 / 80 := by
  unfold nu; norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP]

theorem yearH_Th : Th yearH = 5 / yearχ := by
  have := yearχ_pos.ne'
  simp only [Th, eff, yearH, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.rpow_one]
  field_simp
  norm_num

/-- Labour is one at the starting capital. -/
theorem yearH_LN : LN yearH 64 = 1 := by
  refine ((clear_iff yearH_reg (by norm_num) one_pos).mp ?_).symm
  have hY : 0 < outR scarceP 64 := outR_pos scarceP_regular (by norm_num)
  show (1 : ℝ) ^ qx yearH = gK yearH * outR scarceP 64
  unfold gK
  rw [Real.one_rpow, yearH_nu, yearH_Th, show yearH.ψ = 1 from rfl, div_one, Real.rpow_one]
  unfold yearχ
  field_simp

theorem yearH_rent : 0 < rentH yearH 64 := by
  have hr := yearE_rent
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hαγ := αγ_lt yearH_reg
  have hC := capTot_pos scarceP_regular
  unfold rentH rentM
  rw [NM_chain yearH_reg, yearH_LN]
  have e : rentC scarceP (capTot scarceP) 64 = CompleteLoopJoins.rent scarceP 64 := by
    rw [CompleteLoopComputeRent.rent_eq scarceP_regular hαγ h64]; rfl
  show 0 < rentC scarceP (capTot scarceP) 64
  rw [e]; exact hr

/-- The levy at a node: the institution's 150 units, as a share of output at chosen hours. -/
noncomputable def yearTxH (T : ℕ) (_n : Hist Bool T) (K : ℝ) : ℝ := 3 / 400 * YH yearH K

/-- **Witness (PROVED, non-vacuity).** Yearly numbers on the tree of the
institution's shocks, for every length of the tree. A budget cut comes with
chance `1/4` and closes financing at that node. Compute is scarce at the
starting capital, so its rent is positive there. Both households work, `1/5`
and `2/5` hours at the starting capital. The whole levy is on wages. One range
serves trees of every length. -/
theorem hours_tree_witness :
    HReg yearH ∧ 0 < rentH yearH yearH.P.K0 ∧
    (nK yearH 0 yearH.P.K0 = 1 / 5 ∧ nK yearH 1 yearH.P.K0 = 2 / 5) ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∀ T,
      HoursTreeSolved yearH (histTree Bool T) (yearTxH T) (yearKap T) (nodeProb cutP)
        (lowK (treeE yearH) (histTree Bool T) (yearKap T) m) M := by
  have H := yearH_reg
  have hχ := yearχ_pos.ne'
  refine ⟨H, yearH_rent, ?_, ?_⟩
  · have hell : ell yearH 0 = 1 / 5 ∧ ell yearH 1 = 4 / 5 := by
      unfold ell
      rw [yearH_Th]
      constructor
      · simp only [eff, yearH, Matrix.cons_val_zero, Real.rpow_one]; field_simp
      · simp only [eff, yearH, Matrix.cons_val_one, Real.rpow_one]; field_simp; norm_num
    have h0 : 1 * nK yearH 0 64 = ell yearH 0 * LN yearH 64 := ehours_share H (by norm_num) 0
    have h1 : 2 * nK yearH 1 64 = ell yearH 1 * LN yearH 64 := ehours_share H (by norm_num) 1
    rw [hell.1, yearH_LN] at h0
    rw [hell.2, yearH_LN] at h1
    exact ⟨show nK yearH 0 64 = _ by linarith, show nK yearH 1 64 = _ by linarith⟩
  · obtain ⟨m, M, h1, h2, h3, h⟩ := hours_tree H (lbar := 1 / 50) (fun _ => by norm_num [yearH])
      (fun j => by
        fin_cases j <;> norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
      (fun j => by fin_cases j <;> norm_num [yearH]) (by norm_num)
      (by rw [yearH_nu]; norm_num [yearH])
    refine ⟨m, M, h1, h2, h3, fun T => h _ _ _ _ _ ?_⟩
    have D := year_data T
    exact
      { p_pos := D.p_pos
        p_sum := D.p_sum
        kap_nonneg := D.kap_nonneg
        kap_le := D.kap_le
        tx_cont := fun n => continuousOn_const.mul (YH_contOn H)
        tx_nonneg := fun n K hK => mul_nonneg (by norm_num) (YH_pos H hK).le
        tx_le := fun n K hK => mul_le_mul_of_nonneg_right (by norm_num) (YH_pos H hK).le }

/-! ## NEGATIVE: a levy that pay cannot cover -/

/-- **NEGATIVE: drop only the bound `hroom` on the levy in `hours_tree`.** In
every economy there is a levy, a constant share of output, that meets
`NodeData` on the tree with one node, and no equilibrium with chosen hours
exists there. Some worker owes more than its claims and its work bring in, so
no joint plan is feasible for it. -/
theorem levy_too_large_NEGATIVE [DecidableEq J] {E : HEcon I κ J} (H : HReg E) :
    ∃ lbar, 0 ≤ lbar ∧
      NodeData (treeE E) lbar (histTree Bool 0) (fun _ K => lbar * YH E K) (fun _ => 1)
        (fun _ => 1) ∧
      ∀ lo M, ¬ HoursTreeSolved E (histTree Bool 0) (fun _ K => lbar * YH E K) (fun _ => 1)
        (fun _ => 1) lo M := by
  obtain ⟨j, hj⟩ := H.works
  have hK := H.reg.K0_pos
  have hℓ : 0 < ell E j := div_pos (eff_pos H hj) (Th_pos H)
  have hY := YH_pos H hK
  set X := retH E E.P.K0 * (E.P.x0 j * E.P.K0) + wK E E.P.K0 * E.e j * nK E j E.P.K0
    - cost E.ψ (E.χ j) (nK E j E.P.K0) with hX
  have hl : 0 ≤ E.τ + (|X| + 1) / (ell E j * YH E E.P.K0) :=
    add_nonneg H.τ_nonneg (div_nonneg (by positivity) (mul_pos hℓ hY).le)
  have hpar : ∀ n : Hist Bool 0, (histTree Bool 0).par n = none := fun n => by
    have : n.1.val = 0 := by omega
    show CompleteLoopTree.histPar n = none
    unfold CompleteLoopTree.histPar
    exact dite_eq_left this
  refine ⟨_, hl, ⟨fun _ => one_pos, fun m ⟨n, hn⟩ => absurd hn (by rw [hpar n]; simp),
    fun _ => zero_le_one, fun _ => le_rfl, fun _ => continuousOn_const.mul (YH_contOn H),
    fun _ K hK => mul_nonneg hl (YH_pos H hK).le, fun _ K _ => le_rfl⟩, ?_⟩
  rintro lo M ⟨d, -, S, a, -, h⟩
  set n : Hist Bool 0 := ⟨⟨0, by norm_num⟩, Fin.elim0⟩ with hn
  obtain ⟨-, h1, h2⟩ := (h j).1 n
  have hKN : KN E (histTree Bool 0) S n = E.P.K0 := by unfold KN; rw [hpar n]
  have hin : inN E (histTree Bool 0) j (a j) n = E.P.x0 j * E.P.K0 := by unfold inN; rw [hpar n]
  have h3 := h1.trans (h2.trans (min_le_right _ _))
  unfold resN consN headN hN at h3
  rw [hKN, hin] at h3
  have e : ell E j * ((E.τ + (|X| + 1) / (ell E j * YH E E.P.K0)) * YH E E.P.K0
      - E.τ * YH E E.P.K0) = |X| + 1 := by
    field_simp
    ring
  rw [e] at h3
  linarith [le_abs_self X]

end Witness

end CompleteLoopHoursTree

#print axioms CompleteLoopHoursTree.branch_form
#print axioms CompleteLoopHoursTree.branch_exp
#print axioms CompleteLoopHoursTree.YH_ratio_form
#print axioms CompleteLoopHoursTree.YH_ratio_zero
#print axioms CompleteLoopHoursTree.YH_ratio_inf
#print axioms CompleteLoopHoursTree.treeE_prim
#print axioms CompleteLoopHoursTree.rentH_hyp
#print axioms CompleteLoopHoursTree.NM_chain
#print axioms CompleteLoopHoursTree.rentH_eq
#print axioms CompleteLoopHoursTree.income_eq
#print axioms CompleteLoopHoursTree.VA_eq
#print axioms CompleteLoopHoursTree.resN_le
#print axioms CompleteLoopHoursTree.feas_iff
#print axioms CompleteLoopHoursTree.solved_of_tree
#print axioms CompleteLoopHoursTree.hours_tree
#print axioms CompleteLoopHoursTree.yearχ_pos
#print axioms CompleteLoopHoursTree.yearH_reg
#print axioms CompleteLoopHoursTree.yearH_nu
#print axioms CompleteLoopHoursTree.yearH_Th
#print axioms CompleteLoopHoursTree.yearH_LN
#print axioms CompleteLoopHoursTree.yearH_rent
#print axioms CompleteLoopHoursTree.hours_tree_witness
#print axioms CompleteLoopHoursTree.levy_too_large_NEGATIVE
