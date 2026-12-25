/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness

/-!
# The income floor with no last date, and a group that leaves together

`CompleteLoopAmendFloor` has a floor of income under every levy rule, and the
right of one household to take its claims out at given returns. Both are for
finite trees. Here there is no last date, and a whole group leaves, so returns,
wages and votes change for everybody.

## PROVED

- `floor_no_last_date`: let every household have some labour, or be impatient enough
  (`β (1 - δ) ^ (1 - σ) < 1`). One band and one number `w > 0` come before the levy rule.
  Under every levy rule in the limits there is a vote equilibrium in the band.
  In every such equilibrium each household earns at least `ℓ j * w` from work at
  every node, and whoever has some labour consumes at least `cLow`, which is above
  zero.
- `group_exit`: under the same condition, at any node, any group of people who work
  takes out all its claims. Each one who stays must have some labour or carry some
  claims. As long as somebody who stays carries claims out, the economy goes on from
  what is left, whichever shock comes next: a vote equilibrium with no last date,
  with its own returns, wages, splits and investment. Claims add up to what is
  left, and goods balance at every node. At the node where the group leaves, goods
  balance too: the group consumes its claims, and the others keep theirs.
- `exit_again`: what goes on meets the conditions of `group_exit`, so another
  group may leave at a later node.
- `less_after_exit`: with less capital at the next date, output there is no higher
  and the return to a unit of capital from output is no lower. This is how prices
  answer.
- `owner_carries_on`: a household that never works carries claims out of every node.
  So everybody who works may leave at any node, as long as one such owner stays.
- The numbers are in `CompleteLoopOneOutcome.group_exit_witness`: in a yearly economy
  with real shocks, one of two households takes out half of all claims at any node.

## NEGATIVE

- `all_leave_NEGATIVE`: when everybody leaves no capital is left. In an economy that
  makes nothing without capital there is no vote equilibrium to go on with.
  `everybody_leaves_NEGATIVE` is that for the core's own technology.
- `idle_leave_NEGATIVE`: if a household that never works takes out its claims, it
  has nothing to live from and there is no vote equilibrium with it.

## Limits

- Those who leave go on working in the economy. Leaving with one's labour would
  change the technology, and is not covered.
- The levels of the new band may be lower than those of the old one.
- Nothing says that leaving is good for the group, or for those who stay. The
  others learn of it at the node where it happens and plan anew.
- The floor of consumption falls with the date and with the chance of a node.
-/

namespace CompleteLoopGroupExit

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds
  CompleteLoopRationed CompleteLoopWitness CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq IChance dat)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The floor -/

section Floor

variable [Fintype S]

/-- Discounted chances add up to at most `1 / (1 - β)` at every depth. -/
theorem disc_le {kp pp : IHist S → ℝ} (h : IChance (S := S) kp pp 1) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (N : ℕ) : dsum N (fun n => β ^ (itree S).rank n * pp n) ≤ 1 / (1 - β) := by
  have hdat : ∀ t, dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t := fun t => by
    have e : dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t * dat t pp := by
      unfold dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p h t, mul_one]
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, one_div, ← tsum_geometric_of_lt_one hβ.le hβ1]
  simp only [hdat]
  exact (summable_geometric_of_lt_one hβ.le hβ1).sum_le_tsum (range N) fun t _ => pow_nonneg hβ.le t

omit [Fintype I] [DecidableEq I] in
/-- **A best plan with no last date never consumes less than the floor (PROVED).** The
argument of `CompleteLoopVoteTreeBounds.best_consumption_floor`, with catching up
in place of a sum over a finite tree. -/
theorem consumption_floor_inf {E : TreeEcon (IHist S) I} {σ β ymin : ℝ} {kp pp r : IHist S → ℝ}
    {y : I → IHist S → ℝ} {j : I} {a : IHist S → ℝ} (hch : IChance (S := S) kp pp 1)
    (hu : E.u j = crraE σ) (hσ : 1 < σ) (hβ : 0 < β) (hβ1 : β < 1)
    (hπ : ∀ n, E.π j n = β ^ (itree S).rank n * pp n) (hF : 0 ≤ E.F0 j) (hdep : E.dep ≤ 1)
    (hr : ∀ n, 0 ≤ r n) (hy0 : 0 < ymin) (hy : ∀ n, ymin ≤ y j n) (hc : ∀ n, 0 < cN E r y j a n)
    (hb : ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (atNum E r y) 0 j b N ≤ valN (atNum E r y) 0 j a N + ε) (n : IHist S) :
    cLow σ β ymin ((itree S).rank n) (pp n) ≤ cN E r y j a n := by
  have hs : 0 < σ - 1 := by linarith
  have hπ0 : ∀ n, 0 < E.π j n := fun n => by
    rw [hπ]; exact mul_pos (pow_pos hβ _) (hch.p_pos n)
  have hx : ∀ n, 0 ≤ ain E j (fun _ => (0 : ℝ)) n := fun n => by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact hF
    · exact le_rfl
  have hlow : ∀ m, ymin ≤ cN E r y j (fun _ => 0) m := fun m => by
    unfold cN; linarith [hy m, mul_nonneg (hr m) (hx m)]
  have hcr : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hval : ∀ b, (∀ n, 0 < cN E r y j b n) → ∀ N, valN (atNum E r y) 0 j b N
      = 1 / (σ - 1) * dsum N (fun n => E.π j n)
        - 1 / (σ - 1) * dsum N fun n => E.π j n * cN E r y j b n ^ (1 - σ) := fun b hb N => by
    have e : valN (atNum E r y) 0 j b N = dsum N fun n => 1 / (σ - 1) * E.π j n
        - 1 / (σ - 1) * (E.π j n * cN E r y j b n ^ (1 - σ)) := dsum_congr fun n _ => by
      show E.π j n * E.u j (cN E r y j b n) = _
      rw [hu, crraE_eq (hb n), hcr]; ring
    rw [e]; unfold dsum
    simp only [sum_sub_distrib, mul_sum]
  set B := ymin ^ (1 - σ) / (1 - β) with hB
  have hB0 : 0 < B := div_pos (Real.rpow_pos_of_pos hy0 _) (by linarith)
  -- the weight of node `n` cannot pass `B`
  have key : E.π j n * cN E r y j a n ^ (1 - σ) ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, h1, h2⟩ := ((hb (fun _ => 0)
      (fun m => ⟨le_rfl, fun _ => mul_nonneg (by linarith) (hx m)⟩)
      (fun m => hy0.trans_le (hlow m)) (ε / (σ - 1)) (div_pos hε hs)).and
      (eventually_gt_atTop n.1)).exists
    rw [hval _ hc, hval _ fun m => hy0.trans_le (hlow m)] at h1
    have h3 : dsum N (fun m => E.π j m * cN E r y j a m ^ (1 - σ))
        ≤ dsum N (fun m => E.π j m * cN E r y j (fun _ => 0) m ^ (1 - σ)) + ε := by
      have h4 := mul_le_mul_of_nonneg_left h1 hs.le
      have e1 : (σ - 1) * (ε / (σ - 1)) = ε := by field_simp
      have e2 : (σ - 1) * (1 / (σ - 1)) = 1 := by field_simp
      nlinarith [h4, e1, e2]
    have h5 : dsum N (fun m => E.π j m * cN E r y j (fun _ => 0) m ^ (1 - σ)) ≤ B := by
      refine (dsum_mono' (g := fun m => ymin ^ (1 - σ) * (β ^ (itree S).rank m * pp m))
        (fun m => ?_) N).trans ?_
      · show _ ≤ ymin ^ (1 - σ) * (β ^ (itree S).rank m * pp m)
        rw [← hπ, mul_comm (ymin ^ (1 - σ))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hy0 (hlow m) (by linarith)) (hπ0 m).le
      · rw [dsum_cmul, hB, ← mul_one_div]
        exact mul_le_mul_of_nonneg_left (disc_le hch hβ hβ1 N) (Real.rpow_nonneg hy0.le _)
    have h6 : E.π j n * cN E r y j a n ^ (1 - σ)
        ≤ dsum N (fun m => E.π j m * cN E r y j a m ^ (1 - σ)) := by
      have hnn : ∀ m, 0 ≤ E.π j m * cN E r y j a m ^ (1 - σ) := fun m =>
        mul_nonneg (hπ0 m).le (Real.rpow_nonneg (hc m).le _)
      unfold dsum
      refine le_trans ?_ (single_le_sum (fun t _ => sum_nonneg fun h _ => hnn ⟨t, h⟩)
        (mem_range.2 h2))
      exact single_le_sum (f := fun h => E.π j ⟨n.1, h⟩ * cN E r y j a ⟨n.1, h⟩ ^ (1 - σ))
        (fun h _ => hnn ⟨n.1, h⟩) (mem_univ n.2)
    linarith
  have hq := div_pos (hπ0 n) hB0
  have hle : (E.π j n / B) ^ (1 / (σ - 1)) ≤ cN E r y j a n := by
    by_contra hlt
    push Not at hlt
    have h5 := Real.rpow_lt_rpow_of_neg (hc n) hlt (by linarith : 1 - σ < 0)
    rw [← Real.rpow_mul hq.le, show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring,
      Real.rpow_neg_one, inv_div, div_lt_iff₀ (hπ0 n)] at h5
    linarith
  refine le_trans (le_of_eq ?_) hle
  have hq' := mul_pos (pow_pos hβ ((itree S).rank n)) (hch.p_pos n)
  unfold cLow
  rw [hπ, hB, div_div_eq_mul_div, div_eq_mul_inv _ (ymin ^ (1 - σ)), ← Real.rpow_neg hy0.le,
    Real.mul_rpow (mul_pos hq' (by linarith)).le (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le,
    show -(1 - σ) * (1 / (σ - 1)) = 1 by field_simp; ring, Real.rpow_one, mul_comm ymin,
    mul_comm (1 - β)]

/-- The floor of income for a whole unit of labour, at least capital `m0` and least
capacity `c`. -/
noncomputable def wLow (D : VData I κ J) (lbar m0 c : ℝ) : ℝ :=
  (D.prod.ω - (1 - D.tlo) * lbar) * D.prod.Y c m0

/-- **What a household has at least, in any vote equilibrium in a band (PROVED).** -/
theorem floor_of_band [Nonempty S] {W : VInf S I κ J} [W.Plain] {lbar m0 cT : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h1 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (h2 : 0 < cT) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hv : W.VoteEq cT z a)
    (hband : ∀ n, m0 ≤ z n 0) (hcap : ∀ n, cT ≤ z n 1) (hr : ∀ n, 0 ≤ W.r cT z n) (j : I)
    (n : IHist S) :
    W.ℓ j * wLow W.toVData lbar m0 (min cT (capTot W.P)) ≤ W.y cT z j n ∧
      (0 < W.ℓ j → 0 < cLow (W.σ j) (W.P.β j) (W.ℓ j * wLow W.toVData lbar m0 (min cT (capTot W.P)))
          ((itree S).rank n) (W.pr n) ∧
        cLow (W.σ j) (W.P.β j) (W.ℓ j * wLow W.toVData lbar m0 (min cT (capTot W.P)))
          ((itree S).rank n) (W.pr n) ≤ cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n) := by
  set c0 := min cT (capTot W.P) with hc0
  have hc0p : 0 < c0 := lt_min h2 (capTot_pos b.reg)
  have hK : ∀ n, m0 ≤ kN (W.full cT) plain z n := fun n => by
    unfold kN
    rcases (W.full cT).tr.par n with _ | p
    · exact hmK
    · exact hband p
  have hC : ∀ n, c0 ≤ cap (W.full cT) z n := fun n => by
    unfold cap
    rcases (W.full cT).tr.par n with _ | p
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcap p)
  have hY0 := b.mreg.Y_pos hc0p h1
  have hw : 0 < wLow W.toVData lbar m0 c0 := mul_pos (sub_pos.2 b.wage_ok) hY0
  have hlow : ∀ n, W.ℓ j * wLow W.toVData lbar m0 c0 ≤ W.y cT z j n := fun n => by
    rw [VInf.Plain.y]
    refine mul_le_mul_of_nonneg_left ?_ (b.ℓ_nonneg j)
    have h3 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
      mul_le_mul (by linarith [(hv.split_mem n).1, W.keep.lo_ge n]) (ho.lam_le n) (ho.lam_nonneg n)
        (by linarith [b.tlo_le, b.thi_le_one])
    refine mul_le_mul (show W.prod.ω - (1 - W.tlo) * lbar ≤ W.prod.ω - (1 - z n 2) * W.lam n by linarith)
      (b.mreg.Y_mono hc0p (hC n) h1 (hK n)) hY0.le ?_
    show 0 ≤ W.prod.ω - (1 - z n 2) * W.lam n
    linarith [b.wage_ok]
  refine ⟨hlow n, fun hℓ => ⟨cLow_pos (b.reg.β_pos j) (b.β_lt_one j) (mul_pos hℓ hw) (ho.pr_pos n) _,
    ?_⟩⟩
  exact consumption_floor_inf (E := W.house cT) (chance_of ho) rfl (b.σ_gt_one j) (b.reg.β_pos j)
    (b.β_lt_one j) (fun _ => rfl) (mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le) b.δ_lt_one.le hr
    (mul_pos hℓ hw) hlow (hv.pos j) (hv.best j) n

omit [Fintype S] in
/-- In a vote equilibrium whose accounts hold, a unit of claims returns at least what
does not wear out. -/
theorem return_left {W : VInf S I κ J} {lbar cT : ℝ} (b : VoteBase W.toVData lbar)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S} (h : NodeLinks (W.full cT) z a n) :
    1 - W.P.δ ≤ W.r cT z n := by
  show _ ≤ capI (W.full cT) plain z n / kN (W.full cT) plain z n
  rw [le_div_iff₀ h.owned.1]
  have h1 := mul_pos h.covers.1 (b.mreg.Y_pos h.room h.owned.1)
  have h2 := h.capacity.2.1
  have e : capI (W.full cT) plain z n = (W.prod.α - z n 2 * W.lam n) * W.prod.Y (cap (W.full cT) z n)
      (kN (W.full cT) plain z n) + (rnN (W.full cT) plain z n - iN (W.full cT) plain z n)
      + (1 - W.P.δ) * kN (W.full cT) plain z n := rfl
  rw [e]
  have h1' : 0 < (W.prod.α - z n 2 * W.lam n) * W.prod.Y (cap (W.full cT) z n)
      (kN (W.full cT) plain z n) := h1
  linarith

/-- **One floor under every rule, with no last date (PROVED).** The band and the
floor `w` come first. Then any levies up to `lbar`, any closures at most `k` in a
row, and any chances: a vote equilibrium exists in the band, and in every one of
them, at every node, each household earns at least `ℓ j * w` from work, and
whoever has some labour consumes at least `cLow`, above zero. With an
amended rule this is `CompleteLoopVoteTreeJoin.amended_no_last_date`'s economy. -/
theorem floor_no_last_date [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (k : ℕ) :
    ∃ m0 M cT ch w : ℝ, 0 < m0 ∧ 0 < cT ∧ 0 < w ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J) [W.Plain], W.toVData = D →
        InfOK W lbar k →
        (∃ z a, W.VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ n, NodeLinks (W.full cT) z a n) ∧
        ∀ z a, W.VoteEq cT z a → (∀ n, m0 ≤ z n 0) → (∀ n, cT ≤ z n 1) →
          (∀ n, NodeLinks (W.full cT) z a n) → ∀ j n, D.ℓ j * w ≤ W.y cT z j n ∧
            (0 < D.ℓ j → 0 < cLow (D.σ j) (D.P.β j) (D.ℓ j * w) ((itree S).rank n) (W.pr n) ∧
              cLow (D.σ j) (D.P.β j) (D.ℓ j * w) ((itree S).rank n) (W.pr n)
                ≤ cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n) := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} b k
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  refine ⟨m0, M, cT, ch, wLow D lbar m0 (min cT (capTot D.P)), B.1, h2, mul_pos (sub_pos.2 b.wage_ok)
    (b.mreg.Y_pos (lt_min h2 (capTot_pos b.reg)) B.1), fun S _ _ _ W _ hW ho => ?_⟩
  subst hW
  refine ⟨?_, fun z a hv hband hcap hn j n => floor_of_band b ho B.1 B.2.1 h2 hv hband hcap
    (fun n => (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (return_left b (hn n))) j n⟩
  obtain ⟨z, a, hv, e1, e2, hfull, hzB⟩ := vote_equilibrium_in_band b ho hj B
  exact ⟨z, a, hv, e1, e2, fun n =>
    (links_of_vote b ho.lam_nonneg ho.lam_le hv B.1 h2 e1 (fun n => (e2 n).1) hfull hzB n).1⟩

end Floor

/-! ## The tree that follows a node -/

section Sub

/-- The history `n` lived after the node `g`. -/
def underT (g : IHist S) : (t : ℕ) → (Fin t → S) → IHist S
  | 0, _ => g
  | t + 1, h => ich (underT g t (Fin.init h)) (h (Fin.last t))

/-- The history `n` lived after the node `g`. -/
def under (g n : IHist S) : IHist S := underT g n.1 n.2

theorem under_ich (g n : IHist S) (s : S) : under g (ich n s) = ich (under g n) s := by
  show ich (underT g n.1 (Fin.init (Fin.snoc (α := fun _ => S) n.2 s))) (Fin.snoc (α := fun _ => S) n.2 s (Fin.last n.1)) = _
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem under_root (g : IHist S) (h : Fin 0 → S) : under g ⟨0, h⟩ = g := rfl

/-- **The economy after node `g`, with new first data `D`**: the levies, the switch and
the chances are those of the old tree below `g`. -/
noncomputable def after (W : VInf S I κ J) (g : IHist S) (D : VData I κ J) : VInf S I κ J :=
  { D with
    lam := fun n => W.lam (under g n)
    kap := fun n => W.kap (under g n)
    pr := fun n => W.pr (under g n) / W.pr g }

instance (W : VInf S I κ J) (g : IHist S) (D : VData I κ J) : (after W g D).Plain :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

variable [Fintype S]

/-- The tree after a node meets the conditions, whatever the first data. -/
theorem after_ok {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (h : InfOK W lbar k) (g : IHist S)
    (D : VData I κ J) : InfOK (after W g D) lbar k where
  lam_nonneg := fun n => h.lam_nonneg _
  lam_le := fun n => h.lam_le _
  open_or := fun n => h.open_or _
  rows := fun n => by
    refine le_trans ?_ (h.rows (under g n))
    refine (itree S).induction (fun n => row (itree S) (fun n => W.kap (under g n)) n
      ≤ row (itree S) W.kap (under g n)) (fun n hn => ?_) (fun n m hn ih => ?_) n
    · rw [row_eq, row_eq]
      split_ifs
      · exact le_rfl
      · unfold rowBefore; rw [hn]; exact Nat.succ_le_succ (Nat.zero_le _)
    · obtain ⟨s, rfl⟩ := ich_of_par hn
      have e : (itree S).par (under g (ich m s)) = some (under g m) := by
        rw [under_ich]; exact ipar_ich _ _
      rw [row_eq, row_eq]
      split_ifs
      · exact le_rfl
      · unfold rowBefore; rw [hn, e]; exact Nat.succ_le_succ ih
  pr_pos := fun n => div_pos (h.pr_pos _) (h.pr_pos _)
  pr_root := fun h' => div_self (h.pr_pos g).ne'
  pr_sum := fun n => by
    show ∑ s, W.pr (under g (ich n s)) / W.pr g = _
    simp only [under_ich]
    rw [← sum_div, h.pr_sum]; rfl

end Sub

/-! ## A group leaves -/

section Exit

/-- What the others carry out of node `m` when the group `G` takes all its claims. -/
def left (a : I → IHist S → ℝ) (G : Finset I) (m : IHist S) : ℝ := ∑ j ∈ univ \ G, a j m

/-- The shares of the capital that is left: nothing for the group. -/
noncomputable def newShare (a : I → IHist S → ℝ) (G : Finset I) (m : IHist S) (j : I) : ℝ :=
  if j ∈ G then 0 else a j m / left a G m

/-- **The economy after the group has left** node `m`, when the shock `s` comes next: it
starts from the capital that is left, the capacity carried out of `m`, and the
others' claims. -/
noncomputable def goesOn (W : VInf S I κ J) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (G : Finset I)
    (m : IHist S) (s : S) : VInf S I κ J :=
  after W (ich m s) (startV W.toVData (left a G m) (z m 1) (newShare a G m))

instance (W : VInf S I κ J) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (G : Finset I)
    (m : IHist S) (s : S) : (goesOn W z a G m s).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable [Fintype S]

omit [Fintype S] in
theorem newShare_ok {W : VInf S I κ J} {a : I → IHist S → ℝ} {G : Finset I} {m : IHist S}
    (ha : ∀ j, 0 ≤ a j m) (hG : ∀ j ∈ G, 0 < W.ℓ j) (hO : ∀ j ∉ G, 0 < W.ℓ j ∨ 0 < a j m)
    (hl : 0 < left a G m) : Shares W.toVData (newShare a G m) where
  nonneg := fun j => by unfold newShare; split_ifs; exacts [le_rfl, div_nonneg (ha j) hl.le]
  sum := by
    unfold newShare
    have e : ∀ j, (if j ∈ G then 0 else a j m / left a G m)
        = if j ∈ univ \ G then a j m / left a G m else 0 := fun j => by
      by_cases h : j ∈ G <;> simp [h]
    simp only [e]
    rw [sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hl.ne'
  able := fun j => by
    unfold newShare
    by_cases h : j ∈ G
    · exact .inl (hG j h)
    · rw [ite_eq_right h]
      exact (hO j h).imp_right fun h => div_pos h hl

/-- **A group leaves together, and prices answer (PROVED).** Take a vote equilibrium
with no last date whose accounts hold, any node `m`, and any group `G` of people
who work. The group takes out all its claims at `m`. If the others still carry
some claims, then whichever shock `s` comes next:

- at `m`, goods balance: the group consumes its claims on top of what it consumed,
  the others keep their plans, and what is left is carried out;
- the economy goes on from there with no last date. There is a vote equilibrium of
  its own, with capital and capacity in a band above zero. At every node claims
  add up to capital, goods balance, and each household earns at least its labour
  times a number `w > 0`. Its first capital is what the others left, and the
  group starts it with no claims. -/
theorem group_exit [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} {m : IHist S} (hn : NodeLinks (W.full c) z a m) (hc : 0 < z m 1)
    {G : Finset I} (hG : ∀ j ∈ G, 0 < W.ℓ j) (hO : ∀ j ∉ G, 0 < W.ℓ j ∨ 0 < a j m)
    (hl : 0 < left a G m) :
    ∑ j, (eats (W.full c) z a j m + if j ∈ G then a j m else 0) + left a G m
        + iN (W.full c) plain z m + W.lam m * yN (W.full c) plain z m
        + W.prod.uc * min (W.prod.D (kN (W.full c) plain z m)) (cap (W.full c) z m)
      = yN (W.full c) plain z m + (1 - W.P.δ) * kN (W.full c) plain z m ∧
    ∀ s, ∃ (m1 M1 c1 ch1 w : ℝ) (z1 : Plan (IHist S)) (a1 : I → IHist S → ℝ),
      0 < m1 ∧ 0 < c1 ∧ 0 < w ∧ (goesOn W z a G m s).VoteEq c1 z1 a1 ∧
      (∀ n, m1 ≤ z1 n 0 ∧ z1 n 0 ≤ M1) ∧ (∀ n, c1 ≤ z1 n 1 ∧ z1 n 1 ≤ ch1) ∧
      (∀ n, NodeLinks ((goesOn W z a G m s).full c1) z1 a1 n) ∧
      (∀ j n, W.ℓ j * w ≤ (goesOn W z a G m s).y c1 z1 j n) ∧
      (∀ n, (itree S).par n = none → kN ((goesOn W z a G m s).full c1) plain z1 n = left a G m ∧
        ∀ j ∈ G, ain ((goesOn W z a G m s).house c1) j (a1 j) n = 0) := by
  have ha : ∀ j, 0 ≤ a j m := fun j => (hn.saving j).1
  constructor
  · have h1 := hn.goods
    have h2 : ∑ j, (if j ∈ G then a j m else 0) + left a G m = z m 0 := by
      rw [hn.carried, sum_ite_mem, univ_inter, add_comm]
      exact sum_sdiff (subset_univ G)
    rw [sum_add_distrib]
    have h3 : (W.full c).lam m = W.lam m := rfl
    rw [h3] at h1
    have h4 : (W.full c).prod = W.prod := rfl
    have h5 : (W.full c).P = W.P := rfl
    rw [h4, h5] at h1
    linarith
  · intro s
    set W1 := goesOn W z a G m s with hW1
    have b1 : VoteBase W1.toVData lbar := start_base b hl hc (newShare_ok ha hG hO hl)
    have ho1 : InfOK W1 lbar k := after_ok ho _ _
    obtain ⟨m1, M1, c1, ch1, w, h1, h2, h3, h⟩ := floor_no_last_date.{u} b1 (fun j => hj j) k
    obtain ⟨⟨z1, a1, e1, e2, e3, e4⟩, e5⟩ := h S W1 rfl ho1
    refine ⟨m1, M1, c1, ch1, w, z1, a1, h1, h2, h3, e1, e2, e3, e4, fun j n =>
      (e5 z1 a1 e1 (fun n => (e2 n).1) (fun n => (e3 n).1) e4 j n).1, fun n hr => ⟨?_, fun j hjG => ?_⟩⟩
    · have hr1 : (W1.full c1).tr.par n = none := hr
      unfold kN; rw [hr1]; rfl
    · have hr1 : (W1.house c1).tr.par n = none := hr
      unfold ain; rw [hr1]
      show newShare a G m j * _ = 0
      unfold newShare
      rw [ite_eq_left hjG, zero_mul]

/-- **Another group may leave later (PROVED).** What goes on meets the conditions of
`group_exit`. -/
theorem exit_again {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {z : Plan (IHist S)} {a : I → IHist S → ℝ} {m : IHist S}
    (ha : ∀ j, 0 ≤ a j m) (hc : 0 < z m 1) {G : Finset I} (hG : ∀ j ∈ G, 0 < W.ℓ j)
    (hO : ∀ j ∉ G, 0 < W.ℓ j ∨ 0 < a j m) (hl : 0 < left a G m) (s : S) :
    VoteBase (goesOn W z a G m s).toVData lbar ∧ InfOK (goesOn W z a G m s) lbar k :=
  ⟨start_base b hl hc (newShare_ok ha hG hO hl), after_ok ho _ _⟩

omit [Fintype S] in
/-- **How prices answer (PROVED).** At the date after the exit, capacity is the same and
capital is what the others left. Output is no higher than it would have been, and
output for each unit of capital is no lower. -/
theorem less_after_exit {W : VInf S I κ J} {lbar : ℝ} (b : VoteBase W.toVData lbar)
    {a : I → IHist S → ℝ} {G : Finset I} {m : IHist S} (ha : ∀ j, 0 ≤ a j m) (hl : 0 < left a G m)
    {C : ℝ} (hC : 0 < C) :
    left a G m ≤ ∑ j, a j m ∧ W.prod.Y C (left a G m) ≤ W.prod.Y C (∑ j, a j m) ∧
      W.prod.Y C (∑ j, a j m) / ∑ j, a j m ≤ W.prod.Y C (left a G m) / left a G m := by
  have h : left a G m ≤ ∑ j, a j m :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ha j
  exact ⟨h, b.mreg.Y_mono hC le_rfl hl h, b.mreg.Y_div_anti hC hl h⟩

/-! ## NEGATIVE -/

/-- **NEGATIVE: everybody leaves (PROVED).** Then no capital is left. If nothing is made
without capital, there is no vote equilibrium to go on with, whatever the levies,
the closures and the chances. -/
theorem all_leave_NEGATIVE [Nonempty I] {W : VInf S I κ J} [W.Plain] (hK : W.P.K0 = 0)
    (hY : W.prod.Y (capTot W.P) 0 = 0) : ¬ ∃ c z a, W.VoteEq c z a := by
  rintro ⟨c, z, a, hv⟩
  set r0 : IHist S := ⟨0, Fin.elim0⟩
  let j := Classical.arbitrary I
  have h1 := hv.pos j r0
  have h2 := (hv.limits j r0).1
  have h3 : ain (W.house c) j (a j) r0 = 0 := by
    show W.x0 j * W.P.K0 = 0
    rw [hK, mul_zero]
  have h4 : W.y c z j r0 = 0 := by
    rw [VInf.Plain.y]
    show W.ℓ j * ((W.prod.ω - (1 - z r0 2) * W.lam r0) * W.prod.Y (capTot W.P) W.P.K0) = 0
    rw [hK, hY, mul_zero, mul_zero]
  unfold cN at h1
  rw [h3, h4] at h1
  linarith

omit [Fintype S] in
/-- When everybody leaves, nothing is left. -/
theorem all_leave_left (a : I → IHist S → ℝ) (m : IHist S) : left a univ m = 0 := by
  unfold left; rw [sdiff_self]; exact sum_empty

/-- **NEGATIVE: somebody who never works takes out all claims (PROVED).** It has nothing
to live from afterwards, so there is no vote equilibrium with it. -/
theorem idle_leave_NEGATIVE {W : VInf S I κ J} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    {G : Finset I} {m : IHist S} {j : I} (hj : j ∈ G) (hℓ : W.ℓ j = 0) (s : S) :
    ¬ ∃ c z1 a1, (goesOn W z a G m s).VoteEq c z1 a1 :=
  no_means_inf_NEGATIVE (W := goesOn W z a G m s) (j := j) hℓ (by
    show newShare a G m j = 0
    exact ite_eq_left hj)

omit [DecidableEq I] in
/-- The core's technology makes nothing without capital. -/
theorem nothing_without_capital [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (C : ℝ) : (CompleteLoopVoteMarket.fixedL P).Y C 0 = 0 := by
  have h : bse P 0 = 0 := by
    unfold bse FirmOptimalComputeDemand.base
    rw [Real.zero_rpow hP.α_pos.ne']; ring
  show min (outY P 0) (bse P 0 * C ^ P.γ) = 0
  have h1 : outY P 0 = bse P 0 * computeAt P 0 ^ P.γ := rfl
  rw [h1, h, zero_mul, zero_mul, min_self]

/-- **NEGATIVE: everybody leaves the core's economy (PROVED).** At any node, whatever
was planned there, no vote equilibrium goes on after everybody has taken out all
claims. -/
theorem everybody_leaves_NEGATIVE [DecidableEq J] [Nonempty I] {W : VInf S I κ J}
    {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hW : W.prod = CompleteLoopVoteMarket.fixedL P) {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    {m : IHist S} (s : S) :
    ¬ ∃ c z1 a1, (goesOn W z a univ m s).VoteEq c z1 a1 :=
  all_leave_NEGATIVE (all_leave_left a m) (by
    show W.prod.Y _ 0 = 0
    rw [hW]; exact nothing_without_capital hP _)

/-- **A household that never works carries claims out of every node (PROVED).** It has
nothing else to live from at the next date. -/
theorem owner_carries_on [Nonempty S] {W : VInf S I κ J} [W.Plain] {c : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : W.VoteEq c z a) {j : I} (hℓ : W.ℓ j = 0) (m : IHist S) :
    0 < a j m := by
  let s := Classical.arbitrary S
  have h1 := h.pos j (ich m s)
  have h2 := (h.limits j (ich m s)).1
  have h3 := (h.limits j m).1
  have h4 : W.y c z j (ich m s) = 0 := by
    rw [VInf.Plain.y, hℓ, zero_mul]
  have h5 : (W.house c).tr.par (ich m s) = some m := ipar_ich m s
  unfold cN ain at h1
  rw [h4, h5] at h1
  rcases h3.lt_or_eq with h6 | h6
  · exact h6
  · exfalso
    have h7 : (0 : ℝ) = a j m := h6
    simp only [← h7, mul_zero] at h1
    linarith

end Exit

end CompleteLoopGroupExit

#print axioms CompleteLoopGroupExit.disc_le
#print axioms CompleteLoopGroupExit.consumption_floor_inf
#print axioms CompleteLoopGroupExit.floor_of_band
#print axioms CompleteLoopGroupExit.return_left
#print axioms CompleteLoopGroupExit.floor_no_last_date
#print axioms CompleteLoopGroupExit.under_ich
#print axioms CompleteLoopGroupExit.under_root
#print axioms CompleteLoopGroupExit.after_ok
#print axioms CompleteLoopGroupExit.newShare_ok
#print axioms CompleteLoopGroupExit.group_exit
#print axioms CompleteLoopGroupExit.exit_again
#print axioms CompleteLoopGroupExit.less_after_exit
#print axioms CompleteLoopGroupExit.all_leave_NEGATIVE
#print axioms CompleteLoopGroupExit.all_leave_left
#print axioms CompleteLoopGroupExit.idle_leave_NEGATIVE
#print axioms CompleteLoopGroupExit.nothing_without_capital
#print axioms CompleteLoopGroupExit.everybody_leaves_NEGATIVE
#print axioms CompleteLoopGroupExit.owner_carries_on
