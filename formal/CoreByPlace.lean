/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors
import CompleteLoopOutcomes

/-!
# Labour, the ballot and the voting rule may differ by place and date

**Status: PROVED.**

In `CompleteLoopVoteTreeJoin.complete_no_last_date` each household has one amount of
labour for ever, and every ballot has the same limits and the same voting rule. Here
all three may differ from node to node, so they may follow what has happened. The
core's own files carry these data now (`CompleteLoopVoteTree.NodeData`), and this
file states the loop with them.

## Results

- `by_place` (**PROVED**): the complete loop with no last date, when labour, the limits
  of the ballot on the levy's split and the voting rule differ by node. Every link
  of the core holds at every node, and the vote at a node is counted by that node's
  rule, over that node's splits.
- `by_place_witness` (**PROVED**): two households. The first shock decides who works
  more from then on. The limits of the ballot and the voting rule change with the
  date: votes go by claims at even dates and by heads at odd dates.

## NEGATIVE

- `no_work_yet_NEGATIVE`: a household that owns nothing and has no labour at the first
  node has no way to live there, however much it works later. There is no
  equilibrium with it. So somebody who joins the economy later can't be written as a
  household whose labour is zero until then.

## Limits

`NodeData` says how far the data may move.

- Labour at a node adds up to one, and stays above a fixed part `lq` of a first
  amount `ℓ`. The first amount may be zero for some households.
- After a node with financing closed, nobody's labour is larger than it was there.
  No capital can be added at such a node beyond what is left of the old, and the
  proof's floor for capital uses this. No counterexample is given without it.
- The limits of each ballot lie inside one interval that keeps wages and claims
  paying their dues. Quotas are at least one half, and the weights of votes move
  continuously with claims.
- The data depend on the node alone. They are not chosen by anybody and do not
  answer to what the households do.
- Labour that differs by node is joined here to the core. The files on chosen hours,
  growth, families that die out and exits still take one amount of labour for each
  household (`CompleteLoopVoteTreeCut.VInf.Plain`).
-/

namespace CoreByPlace

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CompleteLoopNodeRange
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open VotingRulesOnMenu (VotingRule)

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab : I → IHist St → ℝ} {lo hi : IHist St → ℝ}
  {rl : IHist St → VotingRule I}

/-- **The core on the tree of shocks, with data of its own at every node**: labour
`lab`, the ballot's limits `lo` and `hi`, and the voting rule `rl`. The rest is
`CompleteLoopVoteTreeJoin.onTree`. -/
noncomputable def placed (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo
      hi rl) : VInf St I κ J :=
  { onTree e x0 f P D u with lq := lq, lab := lab, lo := lo, hi := hi, rl := rl, keep := hN }

/-- **Everything the loop says at every node, with data by node.** The vote equilibrium,
the chain at every node, and the settlement between a node and the next. -/
structure Loop [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (u : ℝ) (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) : Prop where
  votes : W.VoteEq c z a
  chain : ∀ n, NodeChain (itree St) ihl e x0 f P (W.full c) z a n
  split : ∀ m n, ipar n = some m → VoteSplit ihl e x0 f u (W.full c) z a m n

/-- **The complete loop with labour, ballots and voting rules by node (PROVED).** Take the
conditions of `complete_no_last_date`, and any labour, ballot limits and voting rules
that differ by node within `NodeData`. There is a vote equilibrium with no last date.
At every node each household earns by its labour there, the split lies within that
node's limits, no coalition that is decisive under that node's rule gains from
another split or another investment, and every link of the core's chain holds, the
goods and the settlement included. Capital and capacity stay in one band. -/
theorem by_place [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo
      hi rl) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Loop e x0 f P u (placed e x0 f P D u hN) cT z a ∧
      (∀ j n, (placed e x0 f P D u hN).y cT z j n
        = lab j n * wgN ((placed e x0 f P D u hN).full cT) plain z n) ∧
      (∀ n, z n 2 ∈ Set.Icc (lo n) (hi n)) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  have hok := onTree_ok (D := D) hu hP hP1 hlev hrow
  have ho : InfOK (placed e x0 f P D u hN) lbar k :=
    ⟨hok.lam_nonneg, hok.lam_le, hok.open_or, hok.rows, hok.pr_pos, hok.pr_root, hok.pr_sum⟩
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := placed e x0 f P D u hN) b ho hj
  set V := (placed e x0 f P D u hN).full cT
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    unfold kN
    rcases V.tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    unfold cap
    rcases V.tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, Inner V n → baseN V z n ≤ topN V plain z n := fun n hi => by
    have := base_le_top hfull hzB n
    rwa [topN_plain (V := V) (ψ := fun _ => m0) (M := M) (fun n _ => hband n) hi] at this
  have hkept : Kept V z a := ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  have hn : ∀ n, NodeLinks V z a n := node_links b ho.lam_nonneg ho.lam_le hkept hK hC hf
  have hF : Follows (itree St) ihl P := infinite_follows hP
  refine ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hv, fun n => ⟨hn n, event_on hF hx0 n,
    (instAt_iff hx0 _).symm, fun hc => ?_⟩, fun m n hp => ?_⟩, fun _ _ => rfl, hv.split_mem,
    hband, hcap⟩
  · have h0 : V.kap n = 0 := ite_eq_right hc
    have h3 := fun j => (hv.limits j n).2 h0
    refine ⟨fun hv => hc ((viable_iff_open hx0 _).1 hv), h3, ?_⟩
    rw [hv.clear n, ← (hn n).owned.2, mul_sum]
    exact sum_le_sum fun j _ => h3 j
  · obtain ⟨s, hs, h3⟩ := levy_split (e := e) (x0 := x0) (f := f) hF (u * yN V plain z m) hp
    have h4 := (hn m).goods
    have h5 : V.lam m = levyAt e x0 f (ihl m) * u := rfl
    rw [h5, mul_assoc] at h4
    exact ⟨s, hs, by linarith⟩

/-! ## NEGATIVE -/

/-- **NEGATIVE: no work yet (PROVED).** A household that owns nothing and has no labour
at the first node can't live there. There is no vote equilibrium, whatever labour the
household has at every later node. -/
theorem no_work_yet_NEGATIVE [Fintype St]
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo
      hi rl) {j : I} (hx : D.x0 j = 0) (h0 : lab j ⟨0, Fin.elim0⟩ = 0) :
    ¬ ∃ c z a, (placed e x0 f P D u hN).VoteEq c z a :=
  no_means_inf_NEGATIVE (W := placed e x0 f P D u hN) h0 hx

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CoreSectors CompleteLoopOutcomes

/-- Labour in the witness: equal at the first date. When the first shock is not a cut,
household `0` works twice as much as household `1` from then on. -/
noncomputable def labW (j : Fin 2) (n : IHist Bool) : ℝ :=
  if (ihl n).getLast? = some false then ![2 / 3, 1 / 3] j else 1 / 2

/-- The largest part of the levy that claims may be asked to pay: all of it at even
dates, half of it at odd dates. -/
noncomputable def hiW (n : IHist Bool) : ℝ := if Even n.1 then 1 else 1 / 2

/-- Votes go by claims at even dates and by heads at odd dates. -/
noncomputable def rlW (n : IHist Bool) : VotingRule (Fin 2) :=
  if Even n.1 then VotingRulesOnMenu.majorityRule else headRule (Fin 2)

theorem dataW : NodeData ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
    (fun n => switchAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n)) (2 / 3) labW (fun _ => 0) hiW rlW where
  lq_pos := by norm_num
  lq_le := by norm_num
  lab_low := fun j n => by
    show 2 / 3 * (1 / 2 : ℝ) ≤ _
    unfold labW
    split_ifs
    · fin_cases j <;> norm_num
    · norm_num
  lab_sum := fun _ n => by
    unfold labW
    split_ifs <;> norm_num [Fin.sum_univ_two]
  lab_shut := fun j n k h0 hk => by
    obtain ⟨s, rfl⟩ := ich_of_par hk
    have hne : ihl n ≠ [] := fun h => by
      simp only [h] at h0
      have : switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) []
          = 1 := ite_eq_left ((viable_iff_open canonical_institutional_viability []).1
            canonical_institutional_viability)
      rw [this] at h0
      exact one_ne_zero h0
    unfold labW
    rw [ihl_ich, List.getLast?_cons_of_ne_nil hne]
  lo_ge := fun _ => le_rfl
  lo_le := fun _ n => by unfold hiW; split_ifs <;> norm_num
  hi_le := fun n => by show _ ≤ (1 : ℝ); unfold hiW; split_ifs <;> norm_num
  quota := fun _ n => by unfold rlW; split_ifs <;> exact le_rfl
  cont := fun _ n j => by
    unfold rlW
    split_ifs
    · exact continuous_apply j
    · exact continuous_const

/-- **Witness (PROVED).** Yearly numbers, two households who own three quarters and a
quarter of the claims, and a cut with chance `1/4` after every history. The loop holds
at every node. Both earn the same from work at the first date. If the first shock is no
cut, household `0` earns twice what household `1` does. At the first date votes
go by claims, so household `0` alone is decisive. At the next, votes go by heads and
nobody alone is decisive, and claims pay at most half of the levy. -/
theorem by_place_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    Loop shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000)
      (placed shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        ownD (1 / 10000) dataW) cT z a ∧
    (let W := placed shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        ownD (1 / 10000) dataW
     let r0 : IHist Bool := ⟨0, Fin.elim0⟩
     let n1 := ich r0 false
     0 < W.y cT z 1 n1 ∧ W.y cT z 0 r0 = W.y cT z 1 r0 ∧ W.y cT z 0 n1 = 2 * W.y cT z 1 n1 ∧
     VotingPower.Decisive ((W.rl r0).weights (xN (W.full cT) plain z a r0)) (W.rl r0).quota {0} ∧
     (∀ j, ¬ VotingPower.Decisive ((W.rl n1).weights (xN (W.full cT) plain z a n1))
       (W.rl n1).quota {j}) ∧
     z n1 2 ≤ 1 / 2) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, -, -, hL, hy, hs, -, -⟩ := by_place (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) ownD_base
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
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
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) dataW
  have e0 : ∀ j, labW j ⟨0, Fin.elim0⟩ = 1 / 2 := fun j => by simp [labW, ihl]
  have e1 : ∀ j, labW j (ich ⟨0, Fin.elim0⟩ false) = ![2 / 3, 1 / 3] j := fun j => by
    unfold labW; rw [ihl_ich]; simp [ihl]
  have r0 : rlW ⟨0, Fin.elim0⟩ = VotingRulesOnMenu.majorityRule := ite_eq_left (by simp)
  have r1 : rlW (ich ⟨0, Fin.elim0⟩ false) = headRule (Fin 2) :=
    ite_eq_right (by show ¬ Even (0 + 1); decide)
  have hr : (placed shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      ownD (1 / 10000) dataW).rl = rlW := rfl
  have hw := (hL.chain (ich ⟨0, Fin.elim0⟩ false)).1.covers.2
  refine ⟨cT, z, a, hL, ?_, ?_, ?_, ?_, fun j => ?_, ?_⟩
  · rw [hy, e1]; exact mul_pos (by norm_num) hw
  · rw [hy, hy, e0, e0]
  · rw [hy, hy, e1, e1]
    show 2 / 3 * _ = 2 * (1 / 3 * _)
    ring
  · rw [hr, r0]
    have hx : ∀ j, xN ((placed shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) dataW).full cT) plain z a
        ⟨0, Fin.elim0⟩ j = ![3 / 4, 1 / 4] j := fun j =>
      mul_div_cancel_right₀ _ ownD_base.reg.K0_pos.ne'
    show (1 / 2 : ℝ) * ∑ i, _ < ∑ i ∈ {(0 : Fin 2)}, _
    simp only [VotingRulesOnMenu.majorityRule, id, hx, Fin.sum_univ_two, sum_singleton]
    norm_num
  · rw [hr, r1]
    show ¬ (1 / 2 : ℝ) * ∑ i : Fin 2, (1 : ℝ) < ∑ i ∈ {j}, (1 : ℝ)
    norm_num
  · have := (hs (ich ⟨0, Fin.elim0⟩ false)).2
    rwa [show hiW (ich ⟨0, Fin.elim0⟩ false) = 1 / 2 from
      ite_eq_right (by show ¬ Even (0 + 1); decide)] at this

end Witness

end CoreByPlace

#print axioms CoreByPlace.placed
#print axioms CoreByPlace.Loop
#print axioms CoreByPlace.by_place
#print axioms CoreByPlace.no_work_yet_NEGATIVE
#print axioms CoreByPlace.dataW
#print axioms CoreByPlace.by_place_witness
