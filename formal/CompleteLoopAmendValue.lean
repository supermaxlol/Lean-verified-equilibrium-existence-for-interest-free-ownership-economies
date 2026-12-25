/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendMotion
import CompleteLoopVoteTreeBounds
import CompleteLoopVoteTreeWitness
import MarkovGovernance

/-!
# A challenge to the levy rule, when voters see the whole economy

In `CompleteLoopAmendMotion` voters look only at their own dues, and the levy
falls. Here they compare what the whole economy is worth to them under two
rules: the levy in force, and no levy from the first date on. Each rule has its
own equilibrium, with its own capital, capacity, returns and incomes.

## PROVED

- `best_loss_le`: a best plan loses no more than living from income alone, and
  that bound does not grow with the length of the tree. It uses the argument
  of `CompleteLoopVoteTreeBounds.best_consumption_floor`.
- `level_sum`, `later_sum`: chances at each date add up to one.
- `noLevy_loss_ge`: without the levy capital wears out, and everybody's loss
  grows by a fixed amount a date when patience is high enough against wear.
- `levy_worth_more`: so from some length on **every** household, rich or poor,
  is worth strictly more with the levy. It holds for every equilibrium in
  the band under the one rule and every equilibrium under the other.
- `ending_never_carries`: then no decisive coalition prefers to end the levy.
- `unanimous_vote`: in every stationary voting equilibrium of Stage 1287 over
  the two economies, the levy is never given up. If the other rule may be
  proposed, it is brought back at once after it was given up.
- `levy_seen_witness`: yearly numbers with curvature four. Both economies have
  equilibria, the household that starts with no claims gains too, and the
  voting equilibrium exists.

## NEGATIVE

- `one_date_NEGATIVE`: on a tree of one date everybody who owes part of the levy
  is worth more without it. So the length cannot be dropped.
- `closed_agenda_NEGATIVE`: if nobody may propose the levy again once it has
  ended, the economy stays without it for ever, although everybody would
  change it. The right to challenge is needed.

## Limits

- The comparison is between keeping the levy and ending it **at the first date**.
  A motion late in the tree is not covered. Near the last date it carries, by
  `last_levy_falls`.
- `unanimous_vote` is a vote between two standing economies. The payoffs are
  the values of whole trees, repeated at each vote, and the voting weights
  stay at the first claims. It is not a vote inside one tree.
- One of the two rules is always no levy at all. Two rules that both keep the
  limits are not compared, and three rules may cycle (`AmendmentCycles`).
- The length `N` exists but is not computed.
- The tree is finite, every household has some labour, curvature is above one,
  patience is the same in every vote, and the witness is an example that is not
  fitted to data.
-/

namespace CompleteLoopAmendValue

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeBounds CompleteLoopAmend CompleteLoopAmendMotion CrraGeneralSigma

universe w'

/-! ## What an equilibrium is worth to a household -/

section Worth

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **What an equilibrium is worth** to household `j`: the expected utility of its
plan at the returns and incomes of that equilibrium. -/
noncomputable def worth (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) : ℝ :=
  uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1 (nums V plain z).2 j (a j)

/-- The expected loss from low consumption: with curvature above one, utility
is a constant less a multiple of this. -/
noncomputable def loss (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) : ℝ :=
  ∑ n, V.P.β j ^ V.tr.rank n * V.pr n * cons V z a j n ^ (1 - V.σ j)

theorem worth_eq (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) :
    worth V z a j = ((∑ n, V.P.β j ^ V.tr.rank n * V.pr n) - loss V z a j) / (V.σ j - 1) := by
  have hu : ∀ c, crraUtility (V.σ j) c = (1 - c ^ (1 - V.σ j)) / (V.σ j - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  unfold worth uN loss
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [hu]
  show V.P.β j ^ V.tr.rank n * V.pr n * ((1 - cons V z a j n ^ (1 - V.σ j)) / (V.σ j - 1)) = _
  ring

end Worth

/-! ## In force: the loss is bounded whatever the length -/

section Low

/-- **A best plan never loses more than living from income alone (PROVED).** The
bound does not depend on the length of the tree. -/
theorem best_loss_le {Nd I : Type*} [Fintype Nd] [DecidableEq Nd] {T : TreeEcon Nd I}
    {σ β ymin : ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ} {pr : Nd → ℝ}
    (hσ : 1 < σ) (hβ : 0 < β) (hβ1 : β < 1) (hπ : ∀ n, T.π j n = β ^ T.tr.rank n * pr n)
    (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ c, T.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => T.tr.par c = some n), pr c = pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => T.tr.par n = none), pr n ≤ 1)
    (hF : 0 ≤ T.F0 j) (hdep : T.dep ≤ 1) (hr : ∀ n, 0 ≤ r n) (hy0 : 0 < ymin)
    (hy : ∀ n, ymin ≤ y j n) (h : BestN T σ r y j a) :
    ∑ k, T.π j k * cN T r y j a k ^ (1 - σ) ≤ ymin ^ (1 - σ) / (1 - β) := by
  have hs : 0 < σ - 1 := by linarith
  have hx : ∀ n, 0 ≤ ain T j (fun _ => (0 : ℝ)) n := fun n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact hF
    · exact le_rfl
  have hz : ∀ n, ymin ≤ cN T r y j (fun _ => 0) n := fun n => by
    unfold cN
    linarith [hy n, mul_nonneg (hr n) (hx n)]
  have hbest := h.2.2 (fun _ => 0) (fun n => ⟨le_rfl, fun _ => mul_nonneg (by linarith) (hx n)⟩)
    fun n => hy0.trans_le (hz n)
  have hu : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hπ0 : ∀ n, 0 < T.π j n := fun n => by
    rw [hπ]; exact mul_pos (pow_pos hβ _) (hp n)
  have h2 : ∑ k, T.π j k * cN T r y j a k ^ (1 - σ)
      ≤ ∑ k, T.π j k * cN T r y j (fun _ => 0) k ^ (1 - σ) := by
    unfold uN at hbest
    simp only [hu, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div] at hbest
    exact (div_le_div_iff_of_pos_right hs).mp
      (show (∑ k, T.π j k * cN T r y j a k ^ (1 - σ)) / (σ - 1)
        ≤ (∑ k, T.π j k * cN T r y j (fun _ => 0) k ^ (1 - σ)) / (σ - 1) by linarith)
  calc _ ≤ _ := h2
    _ ≤ ∑ k, T.π j k * ymin ^ (1 - σ) := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy0 (hz k) (by linarith)) (hπ0 k).le
    _ = (∑ k, β ^ T.tr.rank k * pr k) * ymin ^ (1 - σ) := by
        rw [← sum_mul]; simp only [hπ]
    _ ≤ 1 / (1 - β) * ymin ^ (1 - σ) := mul_le_mul_of_nonneg_right
        (weights_le hβ hβ1 hp hsum hroot) (Real.rpow_nonneg hy0.le _)
    _ = _ := by ring

end Low

/-! ## Chances at each date add up to one -/

section Levels

variable {St : Type*} [Fintype St] {P : List St → St → ℝ} {T : ℕ} [Fintype (RHist P T)]
  [DecidableEq (RHist P T)]

/-- At every date up to the last the chances of the nodes add up to one. -/
theorem level_sum (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) : ∀ t ≤ T,
    ∑ n ∈ univ.filter (fun n : RHist P T => (nodeList n.1).length = t),
      histProb P (nodeList n.1) = 1
  | 0, _ => by
      obtain ⟨o, ho⟩ := node_exists (P := P) (T := T) [] trivial (Nat.zero_le _)
      have h1 : univ.filter (fun n : RHist P T => (nodeList n.1).length = 0) = {o} := by
        ext n
        simp only [mem_filter, mem_univ, true_and, mem_singleton, List.length_eq_zero_iff]
        exact ⟨fun h => Subtype.ext (nodeList_injective (h.trans ho.symm)), fun h => h ▸ ho⟩
      rw [h1, sum_singleton, ho]; rfl
  | t + 1, ht => by
      have ih := level_sum hP0 hP1 t (Nat.le_of_succ_le ht)
      have hw := reach_weights (T := T) hP0 hP1
        (E := (⟨reachTree P T, 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0,
          fun _ n => (1 : ℝ) ^ n.1.1.val * nodeProb P n.1, fun _ _ => 0, fun _ => 0, 0⟩ :
          TreeEcon (RHist P T) Unit)) rfl (β := fun _ => 1) (fun _ => one_pos) fun _ _ => rfl
      rw [← ih]
      have h1 : ∀ n : RHist P T, (if (nodeList n.1).length = t + 1 then histProb P (nodeList n.1)
          else 0) = ∑ m, if (reachTree P T).par n = some m ∧ (nodeList m.1).length = t then
            histProb P (nodeList n.1) else 0 := fun n => by
        rcases hp : (reachTree P T).par n with _ | i
        · rw [reach_follows.root n hp]; simp
        · obtain ⟨s, hs⟩ := reach_follows.step n i hp
          rw [sum_eq_single i]
          · rw [hs, List.length_cons]; simp
          · intro m _ hm
            exact ite_eq_right fun h => hm (Option.some.inj h.1).symm
          · intro h; exact absurd (mem_univ i) h
      rw [sum_filter, sum_congr rfl fun n _ => h1 n, sum_comm, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split_ifs with hm
      · simp only [hm, and_true]
        rw [← sum_filter]
        refine hw.p_children m ?_
        obtain ⟨t', h2, h3⟩ := reach_on (h0 := nodeList m.1) hP1 m.2 1
        obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 h2
        obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) _ h3 (by simp; omega)
        exact ⟨n, par_of_cons hn⟩
      · simp only [hm, and_false, ite_false, sum_const_zero]

/-- The chances of all nodes after the first add up to the number of dates. -/
theorem later_sum (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) :
    ∑ n ∈ univ.filter (fun n : RHist P T => 0 < (nodeList n.1).length),
      histProb P (nodeList n.1) = T := by
  have h1 : ∀ n ∈ univ.filter (fun n : RHist P T => 0 < (nodeList n.1).length),
      (nodeList n.1).length ∈ Icc 1 T := fun n hn =>
    mem_Icc.2 ⟨(mem_filter.1 hn).2, len_le n⟩
  rw [← sum_fiberwise_of_maps_to h1]
  have h2 : ∀ t ∈ Icc 1 T, ∑ n ∈ (univ.filter (fun n : RHist P T =>
      0 < (nodeList n.1).length)).filter (fun n => (nodeList n.1).length = t),
        histProb P (nodeList n.1) = 1 := fun t ht => by
    rw [filter_filter, ← level_sum (T := T) hP0 hP1 t (mem_Icc.1 ht).2]
    refine sum_congr (filter_congr fun n _ => ?_) fun _ _ => rfl
    have := (mem_Icc.1 ht).1
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [sum_congr rfl h2, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

end Levels

/-! ## Without the levy: the loss grows with every date -/

/-- Full output is at most `B` times a power `θ` of capital. -/
structure PowTop (μ : Mkt) (B θ : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  le : ∀ {K}, 0 < K → μ.top K ≤ B * K ^ θ

section Without

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {T : ℕ} {D : VData I κ J} {u : ℝ} {cl : RHist P T → ℝ}

/-- What a household uses at a node, beyond the cost of its work, is at most
output and the capital that is left. -/
theorem cons_le {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}
    (hP : MktReg V.prod) (hw : ∀ j C K, 0 < C → 0 < K → 0 ≤ V.work j C K) (hδ : 0 ≤ V.P.δ)
    (hlam : ∀ n, 0 ≤ V.lam n) {n : Nd} (h : VoteAt V z a n) :
    (∀ j, cons V z a j n ≤ V.prod.top (kN V plain z n) + kN V plain z n) ∧
      z n 0 ≤ V.prod.top (kN V plain z n) + kN V plain z n := by
  have h1 := h.goods
  have hY : yN V plain z n ≤ V.prod.top (kN V plain z n) := hP.Y_le_top h.room h.owned.1
  have hY0 : 0 < yN V plain z n := hP.Y_pos h.room h.owned.1
  have h2 := mul_nonneg (hlam n) hY0.le
  have h3 := (mul_pos hP.uc_pos (lt_min (hP.D_pos h.owned.1) h.room)).le
  have h4 := h.capacity.1
  have h5 := mul_nonneg hδ h.owned.1.le
  have hw' : ∀ j, 0 ≤ V.work j (cap V z n) (kN V plain z n) := fun j =>
    hw j _ _ h.room h.owned.1
  have hc : ∀ j, 0 < cons V z a j n := fun j => (h.saving j).2
  have h6 : ∀ j, 0 ≤ eats V z a j n := fun j => add_nonneg (hc j).le (hw' j)
  have h7 : 0 ≤ ∑ j, eats V z a j n := sum_nonneg fun j _ => h6 j
  have h8 : 0 ≤ z n 0 := by rw [h.carried]; exact sum_nonneg fun j _ => (h.saving j).1
  refine ⟨fun j => ?_, by linarith⟩
  have h9 := single_le_sum (f := fun j => eats V z a j n) (fun i _ => h6 i) (mem_univ j)
  have h10 : cons V z a j n ≤ eats V z a j n := by unfold eats; linarith [hw' j]
  have h11 : eats V z a j n ≤ ∑ i, eats V z a i n := h9
  linarith

/-- **When the levy ends at the first date, everybody's loss grows by at least a
fixed amount a date (PROVED)**, if patience is high enough against the wear of
capital. Capital falls by the factor `1 - δ` a date, output falls with it, and
nobody can consume more than there is. -/
theorem noLevy_loss_ge [Fintype St] [Fintype (RHist P T)] {lbar : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) {B θ : ℝ} (hB : PowTop D.prod B θ) (hx0 : InstitutionalViability x0)
    (hs : x0.budget < 2 * adminCost x0) (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {z : Plan (RHist P T)} {a : I → RHist P T → ℝ}
    (hv : VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u cl)
      plain z a)
    (hch : ∀ n, VoteAt (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D
      u cl) z a n) {j : I} (hβ : 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) :
    T * (D.P.β j * (B * (D.prod.top D.P.K0 + D.P.K0) ^ θ + (D.prod.top D.P.K0 + D.P.K0))
        ^ (1 - D.σ j))
      ≤ loss (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u cl)
        z a j := by
  classical
  set V := voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u cl with hV
  set X := D.prod.top D.P.K0 + D.P.K0 with hX
  set G := B * X ^ θ + X with hG
  have hq : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hq1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hβ0 := b.reg.β_pos j
  have hσ := b.σ_gt_one j
  have hK0 := b.reg.K0_pos
  have hX0 : 0 < X := by
    have : 0 < D.prod.top D.P.K0 := top_pos' b.mreg hK0
    linarith
  have hG0 : 0 < G := by
    have := mul_nonneg hB.B_nonneg (Real.rpow_nonneg hX0.le θ); linarith
  have hlam : ∀ n, 0 ≤ V.lam n := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  have hcz := fun n => cons_le (V := V) b.mreg b.work_nonneg b.δ_pos.le hlam (hch n)
  set ρ := ((1 - D.P.δ) ^ θ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq θ
  have hqρ : 1 - D.P.δ ≤ ρ := by
    have := Real.rpow_le_rpow_of_exponent_ge hq hq1 hB.θ_le
    rwa [Real.rpow_one] at this
  -- consumption at a node `s + 1` dates in
  have hcons : ∀ (n : RHist P T) (t : List St) (s : St), nodeList n.1 = s :: t →
      cons V z a j n ≤ G * ρ ^ t.length := fun n t s hn => by
    obtain ⟨o, ho⟩ := node_exists (P := P) (T := T) [] trivial (Nat.zero_le _)
    have h1 := noLevy_capital (f := f) hx0 b.x0_sum b.δ_lt_one.le (h0 := []) hs hv ho t s n
      (by rw [hn, List.append_nil])
    have h2 : z o 0 ≤ X := by
      have h3 := (hcz o).2
      have h4 : kN V plain z o = D.P.K0 := by
        unfold kN
        have : (reachTree P T).par o = none := by
          rcases hp : (reachTree P T).par o with _ | i
          · rfl
          · obtain ⟨s', hs'⟩ := reach_follows.step o i hp
            rw [ho] at hs'
            exact absurd hs' (by simp)
        rw [show V.tr.par o = none from this]
        rfl
      rwa [h4] at h3
    have hK := (hch n).owned.1
    have h3 : kN V plain z n ≤ (1 - D.P.δ) ^ t.length * X :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hq.le _))
    have h4 : kN V plain z n ^ θ ≤ ρ ^ t.length * X ^ θ := by
      refine (Real.rpow_le_rpow hK.le h3 hB.θ_pos.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow (pow_nonneg hq.le _) hX0.le, hρ, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le,
        mul_comm (t.length : ℝ) θ]
    have h5 : kN V plain z n ≤ ρ ^ t.length * X :=
      h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hqρ _) hX0.le)
    have h6 : V.prod.top (kN V plain z n) ≤ B * kN V plain z n ^ θ := hB.le hK
    have h7 := mul_le_mul_of_nonneg_left h4 hB.B_nonneg
    refine ((hcz n).1 j).trans ?_
    calc _ ≤ B * (ρ ^ t.length * X ^ θ) + ρ ^ t.length * X := by linarith
      _ = _ := by rw [hG]; ring
  -- each node after the first adds its chance times a fixed amount
  have hterm : ∀ n ∈ univ.filter (fun n : RHist P T => 0 < (nodeList n.1).length),
      histProb P (nodeList n.1) * (D.P.β j * G ^ (1 - D.σ j))
        ≤ V.P.β j ^ V.tr.rank n * V.pr n * cons V z a j n ^ (1 - V.σ j) := fun n hn => by
    obtain ⟨s, t, hst⟩ : ∃ s t, nodeList n.1 = s :: t :=
      List.exists_cons_of_ne_nil (List.length_pos_iff.1 (mem_filter.1 hn).2)
    have hr : V.tr.rank n = t.length + 1 := by
      show n.1.1.val = _
      rw [← nodeList_length n.1, hst, List.length_cons]
    have hp : 0 ≤ histProb P (nodeList n.1) := histProb_nonneg hP0 _
    have hc := ((hch n).saving j).2
    have h1 := Real.rpow_le_rpow_of_nonpos hc (hcons n t s hst) (by linarith : 1 - D.σ j ≤ 0)
    have h2 : (G * ρ ^ t.length) ^ (1 - D.σ j)
        = G ^ (1 - D.σ j) * (ρ ^ (1 - D.σ j)) ^ t.length := by
      rw [Real.mul_rpow hG0.le (pow_nonneg hρ0.le _), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, mul_comm (t.length : ℝ)]
    have h3 : 1 ≤ (D.P.β j * ρ ^ (1 - D.σ j)) ^ t.length := one_le_pow₀ hβ
    have hg : 0 < G ^ (1 - D.σ j) := Real.rpow_pos_of_pos hG0 _
    rw [hr]
    show _ ≤ D.P.β j ^ (t.length + 1) * histProb P (nodeList n.1) * cons V z a j n ^ (1 - D.σ j)
    have h4 : D.P.β j * G ^ (1 - D.σ j)
        ≤ D.P.β j ^ (t.length + 1) * cons V z a j n ^ (1 - D.σ j) := by
      calc D.P.β j * G ^ (1 - D.σ j)
          = D.P.β j * G ^ (1 - D.σ j) * 1 := (mul_one _).symm
        _ ≤ D.P.β j * G ^ (1 - D.σ j) * (D.P.β j * ρ ^ (1 - D.σ j)) ^ t.length :=
            mul_le_mul_of_nonneg_left h3 (mul_pos hβ0 hg).le
        _ = D.P.β j ^ (t.length + 1) * (G * ρ ^ t.length) ^ (1 - D.σ j) := by
            rw [h2, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ0.le _)
    calc _ ≤ histProb P (nodeList n.1) * (D.P.β j ^ (t.length + 1)
          * cons V z a j n ^ (1 - D.σ j)) := mul_le_mul_of_nonneg_left h4 hp
      _ = _ := by ring
  calc (T : ℝ) * (D.P.β j * G ^ (1 - D.σ j))
      = ∑ n ∈ univ.filter (fun n : RHist P T => 0 < (nodeList n.1).length),
        histProb P (nodeList n.1) * (D.P.β j * G ^ (1 - D.σ j)) := by
        rw [← sum_mul, later_sum hP0 hP1]
    _ ≤ _ := sum_le_sum hterm
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun n => mul_nonneg
        (mul_nonneg (pow_nonneg hβ0.le _) (histProb_nonneg hP0 _))
        (Real.rpow_nonneg ((hch n).saving j).2.le _)

end Without

/-! ## The levy stands -/

section Stands

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Everybody is better off with the levy (PROVED).** Take the conditions of
`VoteBase`, output that vanishes like a power of capital, and patience high
enough against the wear of capital. Then there is a length from which on
every household, rich or poor, is worth strictly more under any levy rule
that keeps the two limits than when the levy ends at the first date. This
holds for every equilibrium under the first in the band and every equilibrium
under the second, so it does not matter which ones are compared. -/
theorem levy_worth_more [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (k : ℕ) {B θ : ℝ} (hB : PowTop D.prod B θ)
    (hβ : ∀ j, 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) :
    ∃ m0 M c N, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)], N ≤ T → InstitutionalViability x0 →
        x0.budget < 2 * adminCost x0 → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ n : RHist P T, levyAt e x0 f (nodeList n.1) * u ≤ lbar) →
        (∀ n, row (reachTree P T) (fun n => switchAt e x0 f (nodeList n.1)) n ≤ k) →
        (∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
            plain z a ∧
          ∀ n, (∃ i, (reachTree P T).par i = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
            plain z a →
          (∀ n, (∃ i, (reachTree P T).par i = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ cl z' a', VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0
              (amend f noLevy []) P D u cl) plain z' a' →
            (∀ n, VoteAt (voteOn (reachTree P T) (fun n => nodeList n.1) e x0
              (amend f noLevy []) P D u cl) z' a' n) →
            ∀ j, worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D
                u cl) z' a' j
              < worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
                z a j := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h6, h⟩ := votes_consumption_floor.{w'} b k
  have hK0 := b.reg.K0_pos
  set X := D.prod.top D.P.K0 + D.P.K0 with hX
  set G := B * X ^ θ + X with hG
  have hX0 : 0 < X := by
    have : 0 < D.prod.top D.P.K0 := top_pos' b.mreg hK0
    linarith
  have hG0 : 0 < G := by
    have := mul_nonneg hB.B_nonneg (Real.rpow_nonneg hX0.le θ); linarith
  have hg : ∀ j, 0 < D.P.β j * G ^ (1 - D.σ j) := fun j =>
    mul_pos (b.reg.β_pos j) (Real.rpow_pos_of_pos hG0 _)
  have hN : ∀ j, ∃ N : ℕ, yLow D lbar m0 c j ^ (1 - D.σ j) / (1 - D.P.β j)
      < N * (D.P.β j * G ^ (1 - D.σ j)) := fun j => by
    obtain ⟨N, hN⟩ := exists_nat_gt
      (yLow D lbar m0 c j ^ (1 - D.σ j) / (1 - D.P.β j) / (D.P.β j * G ^ (1 - D.σ j)))
    exact ⟨N, (div_lt_iff₀ (hg j)).1 hN⟩
  choose N hN using hN
  refine ⟨m0, M, cT, univ.sup N, h1, h2, h3, h4.trans_le h5, fun St _ e x0 f P T _ _ hT hx0 hs hP0 hP1
    hlev hrow => ?_⟩
  have hw := reach_weights (T := T) hP0 hP1 (E := houses (full D) D.x0 (reachTree P T)
    (fun _ => 1) fun n => nodeProb P n.1) rfl b.reg.β_pos fun j n => rfl
  obtain ⟨-, ⟨z, a, e1, -, e3⟩, e4⟩ := h _ (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D
    u fun _ => cT) rfl rfl
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := hlev
      open_or := fun n => by
        show switchAt e x0 f _ = 0 ∨ switchAt e x0 f _ = 1
        unfold switchAt; split_ifs <;> simp
      rows := hrow
      pr_pos := hw.p_pos
      pr_sum := hw.p_children } reach_root
  refine ⟨⟨z, a, e1, e3⟩, fun z a hv hr cl z' a' hv' hch' j => ?_⟩
  have hnb := e4 z a hv hr
  have hσ := b.σ_gt_one j
  have hl1 : loss (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => cT) z a j
      ≤ yLow D lbar m0 c j ^ (1 - D.σ j) / (1 - D.P.β j) :=
    best_loss_le (T := frame (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u
      fun _ => cT) fun j => crraUtility (D.σ j)) hσ (b.reg.β_pos j) (b.β_lt_one j) (fun _ => rfl)
      hw.p_pos hw.p_children reach_root (mul_nonneg (b.x0_nonneg j) hK0.le) b.reg.δ_le_one
      (fun n => (hnb n).returns.1) (h6 j (hℓ j)) (fun n => (one_mul _).symm.le.trans ((hnb n).income j).1) (hv.best j)
  have hl2 := noLevy_loss_ge (f := f) b hu hB hx0 hs hP0 hP1 hv' hch' (hβ j)
  have hTj : (N j : ℝ) ≤ T := Nat.cast_le.2 ((le_sup (f := N) (mem_univ j)).trans hT)
  have hl3 := mul_le_mul_of_nonneg_right hTj (hg j).le
  rw [worth_eq, worth_eq]
  show (_ - _) / (D.σ j - 1) < (_ - _) / (D.σ j - 1)
  refine div_lt_div_of_pos_right (sub_lt_sub_left ?_ _) (by linarith)
  exact (hl1.trans_lt (hN j)).trans_le (hl3.trans hl2)

end Stands

/-! ## One date: the levy falls -/

section OneDate

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u : ℝ}

/-- On a tree of one date a household uses all it has. -/
theorem one_date_cons [Fintype (RHist P 0)] (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hK0 : 0 < D.P.K0) (hP0 : ∀ h s, 0 ≤ P h s) {cl : RHist P 0 → ℝ} {z : Plan (RHist P 0)}
    {a : I → RHist P 0 → ℝ}
    (hv : VoteEq (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl) plain z a)
    (n : RHist P 0) (j : I) :
    cons (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl) z a j n
      = D.x0 j * (D.prod.α * D.prod.Y (capTot D.P) D.P.K0 + D.prod.rn (capTot D.P) D.P.K0
            + (1 - D.P.δ) * D.P.K0) + D.ℓ j * (D.prod.ω * D.prod.Y (capTot D.P) D.P.K0)
        - levyAt e x0 f (nodeList n.1) * u * D.prod.Y (capTot D.P) D.P.K0
          * (D.x0 j * z n 2 + D.ℓ j * (1 - z n 2)) := by
  classical
  set V := voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl with hV
  have hroot : V.tr.par n = none := by
    rcases hp : (reachTree P 0).par n with _ | i
    · exact hp
    · have := (reachTree P 0).rank_par n i hp
      have h2 := len_le n
      have h3 : (nodeList n.1).length = (nodeList i.1).length + 1 := by
        rw [nodeList_length, nodeList_length]; exact this
      omega
  have hleaf : ∀ k, V.tr.par k ≠ some n := fun k hk => by
    have := (reachTree P 0).rank_par k n hk
    have h2 := len_le k
    have h3 : (nodeList k.1).length = (nodeList n.1).length + 1 := by
      rw [nodeList_length, nodeList_length]; exact this
    omega
  have hπ : ∀ (j : I) (n : RHist P 0), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (hβ j) _) ((histProb_pos_iff hP0 _).2 n.2)
  have ha : a j n = 0 := last_carries_none (one_pos.trans (hσ j)) (hσ j).ne' (hπ j) (hv.best j) hleaf
  have hk : kN V plain z n = D.P.K0 := by unfold kN; rw [hroot]; rfl
  have hc : cap V z n = capTot D.P := by unfold cap; rw [hroot]; rfl
  have hi : iN V plain z n = 0 := ite_eq_right fun ⟨k, hk⟩ => hleaf k hk
  have hain : ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = D.x0 j * D.P.K0 := ain_first hroot
  show capI V plain z n / kN V plain z n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
    + V.ℓ j * wgN V plain z n - a j n = _
  unfold capI wgN yN rnN
  rw [hain, ha, hi, hk, hc]
  show ((D.prod.α - z n 2 * (levyAt e x0 f (nodeList n.1) * u)) * D.prod.Y (capTot D.P) D.P.K0
      + (D.prod.rn (capTot D.P) D.P.K0 - 0) + (1 - D.P.δ) * D.P.K0) / D.P.K0 * (D.x0 j * D.P.K0)
    + D.ℓ j * ((D.prod.ω - (1 - z n 2) * (levyAt e x0 f (nodeList n.1) * u))
      * D.prod.Y (capTot D.P) D.P.K0) - 0 = _
  field_simp
  ring

/-- **NEGATIVE: with too few dates seeing everything does not save the levy.**
On a tree of one date, every household that owes part of the levy is worth
strictly more when the levy ends, in whatever equilibria are compared. So the
length in `levy_worth_more` cannot be dropped. -/
theorem one_date_NEGATIVE [Fintype (RHist P 0)] (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hK0 : 0 < D.P.K0) (hY : 0 < D.prod.Y (capTot D.P) D.P.K0) (hP0 : ∀ h s, 0 ≤ P h s)
    (hlev : 0 < (levyAt e x0 f [] : ℝ) * u) {cl cl' : RHist P 0 → ℝ} {z z' : Plan (RHist P 0)}
    {a a' : I → RHist P 0 → ℝ}
    (hv : VoteEq (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl) plain z a)
    (hv' : VoteEq (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u
      cl') plain z' a') {j : I} (hown : ∀ n, 0 < D.x0 j * z n 2 + D.ℓ j * (1 - z n 2)) :
    worth (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl) z a j
      < worth (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u cl')
        z' a' j := by
  classical
  have hnil : ∀ n : RHist P 0, nodeList n.1 = [] := fun n =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 (len_le n))
  obtain ⟨o, -⟩ := node_exists (P := P) (T := 0) [] trivial le_rfl
  have hlt : ∀ n, cons (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 f P D u cl) z a j n
      < cons (voteOn (reachTree P 0) (fun n => nodeList n.1) e x0 (amend f noLevy []) P D u cl')
        z' a' j n := fun n => by
    rw [one_date_cons hσ hβ hK0 hP0 hv, one_date_cons hσ hβ hK0 hP0 hv',
      noLevy_at (List.nil_suffix), hnil n]
    have := mul_pos (mul_pos hlev hY) (hown n)
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith
  refine sum_lt_sum_of_nonempty ⟨o, mem_univ o⟩ fun n _ => ?_
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (pow_pos (hβ j) _) ((histProb_pos_iff hP0 _).2 n.2))
  have h1 := Real.rpow_lt_rpow_of_neg ((hv.best j).2.1 n) (hlt n)
    (by linarith [hσ j] : 1 - D.σ j < 0)
  show (_ - 1) / (1 - D.σ j) < (_ - 1) / (1 - D.σ j)
  exact div_lt_div_of_neg_of_lt (by linarith [hσ j]) (sub_lt_sub_right h1 1)

end OneDate

/-! ## The vote between the two economies -/

section Vote

open MarkovGovernance

/-- **What everybody prefers is kept, and brought back if it can be proposed
(PROVED).** Two rules, `true` and `false`, and every household is worth more
under `true`. Take any stationary voting equilibrium of Stage 1287, in which
households look ahead over all later votes. If the other rule may be
proposed, `true` is never given up and `false` is given up at once. -/
theorem unanimous_vote {I : Type*} [Fintype I] {w : Bool → I → ℝ} {q : Bool → ℝ}
    {pay : Bool → I → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hw : ∀ c, 0 < ∑ i, w c i)
    (hq : ∀ c, q c < 1) (hpay : ∀ i, pay false i < pay true i) {prop : Bool → Bool}
    (ht : prop true = false) (E : MixedStationaryVotingEquilibrium w q prop pay β) :
    E.p true = 0 ∧ (prop false = true → E.p false = 1) := by
  have huniv : ∀ c, VotingPower.Decisive (w c) (q c) univ := fun c => by
    show q c * ∑ i, w c i < ∑ i, w c i
    nlinarith [hw c, hq c]
  have hV : ∀ i, E.V false i < E.V true i := fun i => by
    have h1 : E.V true i = pay true i
        + β * ((1 - E.p true) * E.V true i + E.p true * E.V (prop true) i) :=
      congrFun (congrFun E.value_eq true) i
    have h0 : E.V false i = pay false i
        + β * ((1 - E.p false) * E.V false i + E.p false * E.V (prop false) i) :=
      congrFun (congrFun E.value_eq false) i
    rw [ht] at h1
    obtain ⟨a1, a2⟩ := E.p_mem true
    obtain ⟨b1, b2⟩ := E.p_mem false
    by_contra hle
    have hd : 0 ≤ E.V false i - E.V true i := sub_nonneg.2 (not_lt.1 hle)
    have h2 := hpay i
    have h3 : β * (E.V false i - E.V true i) ≤ E.V false i - E.V true i := by nlinarith
    have h4 := mul_nonneg (mul_nonneg hβ a1) hd
    have h5 := mul_nonneg (mul_nonneg hβ b1) hd
    rcases hp : prop false with _ | _
    · rw [hp] at h0; nlinarith
    · rw [hp] at h0; nlinarith
  exact ⟨E.reject_of_beats true ⟨univ, huniv _, fun i _ => by rw [ht]; exact hV i⟩,
    fun hp => E.adopt_of_beats false ⟨univ, huniv _, fun i _ => by rw [hp]; exact hV i⟩⟩

/-- **The motion to end the levy does not carry (PROVED).** When every household
is worth less without the levy, no decisive coalition prefers to end it, under
any voting rule whose quota is a half or more. With `levy_worth_more` this
is the join: on long trees, whoever holds the claims, the motion at the first
date fails. -/
theorem ending_never_carries {I : Type*} [Fintype I] [DecidableEq I]
    {rule : VotingRulesOnMenu.VotingRule I} (hq : 1 / 2 ≤ rule.quota) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) {keep endIt : I → ℝ} (h : ∀ j, endIt j < keep j) :
    ¬ ∃ G : Finset I, VotingPower.Decisive (rule.weights x) rule.quota G ∧
      ∀ i ∈ G, keep i < endIt i := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi⟩ := decisive_nonempty hq hx hG
  exact lt_asymm (hg i hi) (h i)

/-- **NEGATIVE: a closed agenda keeps a rule that everybody would change.** If
the levy has been ended and nobody may propose to bring it back, the economy
stays there with chance one, in every equilibrium, although every household
is worth more under the other rule. The right to challenge is what
`unanimous_vote` uses, and it cannot be dropped. -/
theorem closed_agenda_NEGATIVE {I : Type*} [Fintype I] {w : Bool → I → ℝ} {q : Bool → ℝ}
    {pay : Bool → I → ℝ} {β : ℝ} {prop : Bool → Bool} (hp : prop false = false)
    (E : MixedStationaryVotingEquilibrium w q prop pay β) :
    kernelOf prop E.p false false = 1 ∧ kernelOf prop E.p false true = 0 := by
  unfold kernelOf; rw [hp]; simp

end Vote

/-! ## Numbers -/

section Numbers

open CompleteLoopJoins CompleteLoopCapitalRange CompleteLoopRepairEquilibrium
  CompleteLoopVoteTreeWitness CompleteLoopTreeRangeWitness CompleteLoopOneChain

/-- With fixed hours output is a power of capital. -/
theorem fixedL_pow {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1) :
    PowTop (fixedL P) (Atil P) (theta P) where
  B_nonneg := (Atil_pos hP).le
  θ_pos := div_pos hP.α_pos (by linarith [hP.γ_lt_one])
  θ_le := (theta_lt_one hP hαγ).le
  le := fun hK => (outY_power hP hK).le

/-- The economy of `yearD` with curvature four. -/
noncomputable def yearF : VData (Fin 2) (Fin 1) (Fin 1) := { yearD with σ := fun _ => 4 }

theorem yearF_base : VoteBase yearF (1 / 50) :=
  { yearD_base with σ_gt_one := fun _ => by norm_num [yearF] }

/-- Patience of `0.96` and `0.94` is high enough against a wear of `0.08`. -/
theorem yearF_patient (j : Fin 2) :
    1 ≤ yearF.P.β j * ((1 - yearF.P.δ) ^ theta scarceP) ^ (1 - yearF.σ j) := by
  have hδ : yearF.P.δ = 2 / 25 := year_num.1.trans (by norm_num)
  have hθ : theta scarceP = 33 / 95 := by unfold theta; norm_num [scarceP, ordP]
  have hβ : 47 / 50 ≤ yearF.P.β j := by
    fin_cases j <;> norm_num [yearF, yearD, scarceP, ordP]
  rw [hδ, hθ, ← Real.rpow_mul (by norm_num)]
  have h1 : ((1 : ℝ) - 2 / 25) ^ (-1 : ℝ) ≤ (1 - 2 / 25) ^ (33 / 95 * (1 - yearF.σ j)) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
      show 33 / 95 * (1 - (4 : ℝ)) ≤ -1; norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : (1 : ℝ) ≤ 47 / 50 * (1 - 2 / 25)⁻¹ := by norm_num
  exact h2.trans (mul_le_mul hβ h1 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 47 / 50).trans hβ))

/-- **Witness (PROVED).** Yearly numbers: capital share `0.33`, wear `0.08`,
patience `0.96` and `0.94`, curvature four, a budget cut with chance `1/4` a
year, a levy of 1.5% of output and 2% after a failed repair. There is a
length from which on, on every tree, both economies have equilibria, and in
whatever equilibria one compares each household is worth more with the levy.
The second household starts with no claims, and it gains too. If anybody may
propose the other rule, then in every stationary voting equilibrium over the
two rules, with votes by first claims, the levy is never given up, and it is
brought back at once if it was. -/
theorem levy_seen_witness :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (T : ℕ)
      [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)], N ≤ T →
      ∃ z a cl z' a',
        VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearF (1 / 10000)
          fun _ => c) plain z a ∧
        VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4)) yearF
          (1 / 10000) cl) plain z' a' ∧
        (∀ j, worth (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4)) yearF
            (1 / 10000) cl) z' a' j
          < worth (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearF (1 / 10000)
            fun _ => c) z a j) ∧
        ∀ (β : ℝ), 0 ≤ β → β < 1 →
          (Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ : Bool => yearF.rule.weights yearF.x0) (fun _ => yearF.rule.quota) not
            (fun s j => if s then worth (voteOn (reachTree (cutLaw (1 / 4)) T)
                (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200)
                (cutLaw (1 / 4)) yearF (1 / 10000) fun _ => c) z a j
              else worth (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
                canonicalInstitutionalState (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4))
                yearF (1 / 10000) cl) z' a' j) β)) ∧
          ∀ E : MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ : Bool => yearF.rule.weights yearF.x0) (fun _ => yearF.rule.quota) not
            (fun s j => if s then worth (voteOn (reachTree (cutLaw (1 / 4)) T)
                (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200)
                (cutLaw (1 / 4)) yearF (1 / 10000) fun _ => c) z a j
              else worth (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
                canonicalInstitutionalState (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4))
                yearF (1 / 10000) cl) z' a' j) β, E.p true = 0 ∧ E.p false = 1 := by
  have hv := canonical_institutional_viability
  have hag : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, ordP]
  obtain ⟨m0, M, c, N, -, -, -, h4, h⟩ := levy_worth_more yearF_base (fun _ => by norm_num [yearF, yearD]) (u := 1 / 10000)
    (by norm_num) 1 (fixedL_pow scarceP_regular hag) yearF_patient
  refine ⟨c, N, h4, fun T _ _ hT => ?_⟩
  have hP0 := cutLaw_nonneg quarter0 quarter1
  obtain ⟨⟨z, a, e1, e2⟩, e3⟩ := h Disturbance id canonicalInstitutionalState (raiseRule 150 200)
    (cutLaw (1 / 4)) T hT hv (by decide) hP0 (cutLaw_sum _) (fun n => by
      have hl : (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
          ≤ 200 := by
        exact_mod_cast raise_le _ _
      linarith) (raise_row hv fun h s hr _ => wit_le _ hr)
  obtain ⟨_, _, c', _, _, _, _, h'⟩ := votes_chain_from_primitives yearF_base (u := 1 / 10000)
    (by norm_num) (T + 1)
  obtain ⟨z', a', g1, -, g3⟩ := h' Disturbance id canonicalInstitutionalState
    (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4)) T hv hP0 (cutLaw_sum _) (fun n => by
      rw [noLevy_at List.nil_suffix]; norm_num)
    fun n => (row_le_rank _ _ n).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 n.1.1.isLt))
  have h5 := e3 z a e1 e2 _ z' a' g1 fun n => (g3 n).1
  refine ⟨z, a, _, z', a', e1, g1, h5, fun β hβ hβ1 => ⟨?_, fun E => ?_⟩⟩
  · set pay : Bool → Fin 2 → ℝ := fun s j => if s then worth (voteOn (reachTree (cutLaw (1 / 4)) T)
        (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200)
        (cutLaw (1 / 4)) yearF (1 / 10000) fun _ => c) z a j
      else worth (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
        canonicalInstitutionalState (amend (raiseRule 150 200) noLevy []) (cutLaw (1 / 4))
        yearF (1 / 10000) fun _ => c') z' a' j with hpay
    have hB : ∀ s j, |pay s j| ≤ ∑ s, ∑ j, |pay s j| := fun s j =>
      (single_le_sum (f := fun j => |pay s j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun s => ∑ j, |pay s j|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))
    exact MarkovGovernance.mixed_stationary_equilibrium_exists
      (fun _ i => yearF.rule.weights_nonneg _ yearF_base.x0_nonneg i) (fun _ => yearF_base.quota)
      hβ hβ1 _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hB
  · have hq : yearF.rule.quota < 1 := by
      show (1 / 2 : ℝ) < 1; norm_num
    have hw : 0 < ∑ i, yearF.rule.weights yearF.x0 i := by
      show 0 < ∑ i, yearF.x0 i
      rw [yearF_base.x0_sum]; exact one_pos
    have := unanimous_vote hβ hβ1 (fun _ => hw) (fun _ => hq) (fun i => by simpa using h5 i)
      (ht := rfl) E
    exact ⟨this.1, this.2 rfl⟩

end Numbers

end CompleteLoopAmendValue

#print axioms CompleteLoopAmendValue.worth_eq
#print axioms CompleteLoopAmendValue.best_loss_le
#print axioms CompleteLoopAmendValue.level_sum
#print axioms CompleteLoopAmendValue.later_sum
#print axioms CompleteLoopAmendValue.cons_le
#print axioms CompleteLoopAmendValue.noLevy_loss_ge
#print axioms CompleteLoopAmendValue.levy_worth_more
#print axioms CompleteLoopAmendValue.one_date_cons
#print axioms CompleteLoopAmendValue.one_date_NEGATIVE
#print axioms CompleteLoopAmendValue.unanimous_vote
#print axioms CompleteLoopAmendValue.ending_never_carries
#print axioms CompleteLoopAmendValue.closed_agenda_NEGATIVE
#print axioms CompleteLoopAmendValue.fixedL_pow
#print axioms CompleteLoopAmendValue.yearF_base
#print axioms CompleteLoopAmendValue.yearF_patient
#print axioms CompleteLoopAmendValue.levy_seen_witness
