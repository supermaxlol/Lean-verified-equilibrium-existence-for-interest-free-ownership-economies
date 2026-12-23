/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeHours
import CompleteLoopRepairLedger

/-!
# Votes, with every use of output named

WIP header.
-/

namespace CompleteLoopVoteTight

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeWitness CrraGeneralSigma

universe w'

/-! ## No levy at the last date -/

section Rule

variable {St : Type*}

/-- **The rule `f` up to date `T`, and no levy at `T`.** A levy set there would
buy administration for a date that does not come. -/
def lastFree (T : ℕ) (f : LevyRule St) : LevyRule St := fun h x => if h.length < T then f h x else 0

variable {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {T : ℕ}

/-- The institution's state up to date `T` is that of `f`. -/
theorem state_lastFree : ∀ h : List St, h.length ≤ T →
    stateAt e x0 (lastFree T f) h = stateAt e x0 f h
  | [], _ => rfl
  | s :: h, hl => by
      have hl' : h.length < T := hl
      have e1 : ∀ x, lastFree T f h x = f h x := fun x => ite_eq_left hl'
      simp only [stateAt]
      rw [e1, state_lastFree h hl'.le]

theorem levy_lastFree {h : List St} (hl : h.length < T) :
    levyAt e x0 (lastFree T f) h = levyAt e x0 f h := by
  unfold levyAt
  rw [state_lastFree h hl.le]
  exact ite_eq_left hl

theorem levy_last {h : List St} (hl : h.length = T) : levyAt e x0 (lastFree T f) h = 0 :=
  ite_eq_right (by omega)

end Rule

/-! ## Settlement at a node -/

section Settle

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype Nd]
  {St : Type*}

/-- **Settlement at `m` with every use of output named**, when `n` comes next.
What the households use, the capital carried out, the voted investment in
compute capacity, the running cost of compute, the administration paid at `n`,
the stock carried on to `n` and what the shock destroyed are all of output, the
capital that is left and the stock brought in. The units of administration are
valued at what a unit costs at `m`. -/
def VoteSplit (hl : Nd → List St) (e : St → Disturbance) (x0 : InstitutionalState)
    (f : LevyRule St) (u : ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (m n : Nd) :
    Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, eats V z a j m + z m 0 + iN V plain z m
        + V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m)
        + paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s) * (u * yN V plain z m)
        + (stateAt e x0 f (hl n)).budget * (u * yN V plain z m)
        + cutLoss (stateAt e x0 f (hl m)) (e s) * (u * yN V plain z m)
      = yN V plain z m + (1 - V.P.δ) * kN V plain z m
        + (stateAt e x0 f (hl m)).budget * (u * yN V plain z m)

/-- **Settlement at a last date.** Nothing is carried out, invested or levied.
The households and compute's running cost use up everything. -/
def LastAt (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (m : Nd) : Prop :=
  (∀ j, a j m = 0) ∧ z m 0 = 0 ∧ iN V plain z m = 0 ∧ V.lam m = 0 ∧
    ∑ j, eats V z a j m + V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m)
      = yN V plain z m + (1 - V.P.δ) * kN V plain z m

variable {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St} {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {D : VData I κ J} {u : ℝ}
  {cl : Nd → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **The split settlement (PROVED)**, at every node of any finite tree and
whichever child comes next, from the chain's own settlement. -/
theorem vote_split (hf : Follows tr hl P) {m n : Nd} (hp : tr.par n = some m)
    (h : VoteAt (voteOn tr hl e x0 f P D u cl) z a m) :
    VoteSplit hl e x0 f u (voteOn tr hl e x0 f P D u cl) z a m n := by
  obtain ⟨s, hs, h1⟩ := levy_split (e := e) (x0 := x0) (f := f) hf
    (u * yN (voteOn tr hl e x0 f P D u cl) plain z m) hp
  have h2 := h.goods
  have h3 : (voteOn tr hl e x0 f P D u cl).lam m = levyAt e x0 f (hl m) * u := rfl
  rw [h3, mul_assoc] at h2
  exact ⟨s, hs, by linarith⟩

omit [Fintype κ] [Fintype J] [DecidableEq I] [Fintype I] in
/-- **Nothing is carried out of a last date (PROVED).** A household that
carried claims out could consume them. -/
theorem last_carries_none {E : TreeEcon Nd I} {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) {j : I}
    (hπ : ∀ n, 0 < E.π j n) {r : Nd → ℝ} {y : I → Nd → ℝ} {b : Nd → ℝ}
    (h : BestN E σ r y j b) {m : Nd} (hm : ∀ n, E.tr.par n ≠ some m) : b m = 0 := by
  classical
  have hm' : ∀ (g : Nd → ℝ) n, ain E j (Function.update g m 0) n = ain E j g n := fun g n => by
    unfold ain
    rcases hp : E.tr.par n with _ | i
    · rfl
    · exact Function.update_of_ne (fun hi : i = m => hm n (by rw [hp, hi])) _ _
  have hL : Limits E j (Function.update b m 0) := fun n => by
    rw [hm']
    by_cases hn : n = m
    · subst hn
      rw [Function.update_self]
      exact ⟨le_rfl, fun h0 => (h.1 n).1.trans ((h.1 n).2 h0)⟩
    · rw [Function.update_of_ne hn]; exact h.1 n
  have h1 := first_order hσ hσ1 hπ h hL
  have h2 : ∀ n, dir E r j b (Function.update b m 0) n = if n = m then b m else 0 := fun n => by
    unfold dir
    rw [hm']
    split_ifs with hn
    · subst hn; rw [Function.update_self]; ring
    · rw [Function.update_of_ne hn]; ring
  simp only [h2, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
  have h3 := mul_pos (hπ m) (Real.rpow_pos_of_pos (h.2.1 m) (-σ))
  refine le_antisymm ?_ (h.1 m).1
  by_contra hb
  nlinarith [mul_pos h3 (not_le.1 hb)]

/-- **A last date settles with nothing left (PROVED).** -/
theorem vote_last {V : VTree Nd I κ J} (hσ : ∀ j, 1 < V.σ j)
    (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n) (hv : VoteEq V plain z a) {m : Nd}
    (h : VoteAt V z a m) (hm : ∀ n, V.tr.par n ≠ some m) (hlam : V.lam m = 0) :
    LastAt V z a m := by
  have h0 : ∀ j, a j m = 0 := fun j =>
    last_carries_none (one_pos.trans (hσ j)) (hσ j).ne' (hπ j) (hv.best j) hm
  have h1 : z m 0 = 0 := by rw [h.carried]; exact sum_eq_zero fun j _ => h0 j
  have h2 : iN V plain z m = 0 := ite_eq_right fun ⟨k, hk⟩ => hm k hk
  have h3 := h.goods
  rw [h1, h2, hlam] at h3
  exact ⟨h0, h1, h2, hlam, by linarith⟩

/-- **NEGATIVE: drop any one of the three accounts and goods go missing.** At a
node with a levy and a cost of work, output is not used up when one leaves out
the levy's uses, or what compute costs to run and to build, or the cost of
work. -/
theorem drop_one_NEGATIVE {V : VTree Nd I κ J} (hP : MktReg V.prod) {n : Nd} (h : VoteAt V z a n)
    (hlam : 0 < V.lam n) (hwork : 0 < ∑ j, V.work j (cap V z n) (kN V plain z n)) :
    ∑ j, eats V z a j n + z n 0 + iN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      < yN V plain z n + (1 - V.P.δ) * kN V plain z n ∧
    ∑ j, eats V z a j n + z n 0 + V.lam n * yN V plain z n
      < yN V plain z n + (1 - V.P.δ) * kN V plain z n ∧
    ∑ j, cons V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      < yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 := h.goods
  have h2 : 0 < V.lam n * yN V plain z n := mul_pos hlam (hP.Y_pos h.room h.owned.1)
  have h3 : 0 < V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) :=
    mul_pos hP.uc_pos (lt_min (hP.D_pos h.owned.1) h.room)
  have h4 := h.capacity.1
  have h5 : ∑ j, eats V z a j n
      = ∑ j, cons V z a j n + ∑ j, V.work j (cap V z n) (kN V plain z n) := sum_add_distrib
  refine ⟨by linarith, by linarith, by linarith⟩

end Settle

/-! ## Votes with the levy that leaves nothing over -/

section Main

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The voting economy with the tight levy, and no levy at the last date. -/
noncomputable abbrev tightV {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T : ℕ) (D : VData I κ J) (u c : ℝ) : VTree (RHist P T) I κ J :=
  voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T (tightRule x0)) P D u fun _ => c

/-- **The chain with votes in which every use of output is named.** -/
structure TightVotes {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] (D : VData I κ J) (u c : ℝ)
    (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) : Prop where
  /-- Best plans against the risk, claims that add up, and no ballot beaten. -/
  eq : VoteEq (tightV e x0 P T D u c) plain z a
  /-- The milestone chain at every node. -/
  chain : ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T (tightRule x0))
    P (tightV e x0 P T D u c) z a n
  /-- The institution's stock is one administration while financing is open, and
  zero after a failure. -/
  stock : ∀ n : RHist P T,
    (FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) →
      (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)).budget = adminCost x0) ∧
    (¬ FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) →
      (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)).budget = 0)
  /-- Settlement with every use named, for every node and whichever comes next. -/
  split : ∀ m n, (reachTree P T).par n = some m →
    VoteSplit (fun n : RHist P T => nodeList n.1) e x0 (lastFree T (tightRule x0)) u
      (tightV e x0 P T D u c) z a m n
  /-- Every node has a next one or settles as a last date. -/
  last : ∀ m, (∃ n, (reachTree P T).par n = some m) ∨ LastAt (tightV e x0 P T D u c) z a m

section Facts

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState} {P : List St → St → ℝ}
  {T : ℕ} {u lbar : ℝ}

theorem len_le (n : RHist P T) : (nodeList n.1).length ≤ T := by
  rw [nodeList_length]; exact Nat.lt_succ_iff.1 n.1.1.2

/-- The tight levy costs at most two administrations. -/
theorem tight_le (hu : 0 ≤ u) (hl : 2 * adminCost x0 * u ≤ lbar) (h : List St) :
    levyAt e x0 (lastFree T (tightRule x0)) h * u ≤ lbar := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
  have : levyAt e x0 (lastFree T (tightRule x0)) h ≤ 2 * adminCost x0 := by
    unfold levyAt lastFree tightRule raiseRule
    split_ifs <;> omega
  exact_mod_cast this

/-- No two repairs fail in a row. -/
theorem tight_row (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (n : RHist P T) :
    row (reachTree P T) (fun n => switchAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) n
      ≤ 1 := by
  have h1 : (fun n : RHist P T => switchAt e x0 (lastFree T (tightRule x0)) (nodeList n.1))
      = fun n => switchAt e x0 (tightRule x0) (nodeList n.1) := by
    funext n
    unfold switchAt
    rw [state_lastFree _ (len_le n)]
  rw [h1]
  exact raise_row hx0 (fun h s _ hc => ((tight_stock hx0 hb hs h).2.2.2 s).2 hc) n

/-- **From the chain to all its accounts (PROVED).** -/
theorem tight_of_chain [Fintype St] [Fintype (RHist P T)] {D : VData I κ J}
    (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) {c : ℝ} {z : Plan (RHist P T)}
    {a : I → RHist P T → ℝ} (hv : VoteEq (tightV e x0 P T D u c) plain z a)
    (hch : ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0
      (lastFree T (tightRule x0)) P (tightV e x0 P T D u c) z a n) :
    TightVotes e x0 P T D u c z a := by
  refine ⟨hv, hch, fun n => ?_, fun m n hp => vote_split reach_follows hp (hch m).1, fun m => ?_⟩
  · rw [state_lastFree _ (len_le n)]
    have h := tight_stock hx0 hb hs (nodeList n.1)
    exact ⟨h.2.1, h.2.2.1⟩
  · by_cases hm : ∃ n, (reachTree P T).par n = some m
    · exact .inl hm
    · refine .inr (vote_last hσ (fun j n => mul_pos (pow_pos (hβ j) _)
        ((histProb_pos_iff hP0 _).2 n.2)) hv (hch m).1 (fun n hn => hm ⟨n, hn⟩) ?_)
      have hT : (nodeList m.1).length = T := by
        refine le_antisymm (len_le m) (not_lt.1 fun hlt => hm ?_)
        obtain ⟨s, -, h1⟩ : ∃ s ∈ univ, 0 < P (nodeList m.1) s :=
          exists_lt_of_sum_lt (by rw [sum_const_zero, hP1]; exact one_pos)
        obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) (s :: nodeList m.1) ⟨h1, m.2⟩ hlt
        exact ⟨n, par_of_cons hn⟩
      show (levyAt e x0 (lastFree T (tightRule x0)) (nodeList m.1) : ℝ) * u = 0
      rw [levy_last hT, Nat.cast_zero, zero_mul]

end Facts

/-- **Votes on every finite tree of shocks, with every use of output named
(PROVED).** Take the conditions of `VoteBase`: technology, patience, labour,
compute capacity that wears out and costs `bc` a unit, and the voting rule. The
levy is one administration while financing is open, two after a failure, and
none at the last date. It costs at most `lbar` of output. The shocks are any
but a surge in costs. Then one floor and one top for capital and one floor for
capacity serve every law and every length. On each tree there is an equilibrium
with votes, the milestone chain holds at every node, the institution's stock
never exceeds one administration, and goods balance with nothing left over. -/
theorem votes_tight [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, TightVotes e x0 P T D u c z a ∧
          ∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_chain_from_primitives.{w'} b hu 1
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 P T _ _ hx0 hb hs hP0 hP1 hl => ?_⟩
  obtain ⟨z, a, e1, e2, e3⟩ := h St e x0 (lastFree T (tightRule x0)) P T hx0 hP0 hP1
    (fun n => tight_le hu hl _) (tight_row hx0 hb hs)
  exact ⟨z, a, tight_of_chain b.σ_gt_one b.reg.β_pos hx0 hb hs hP0 hP1 e1 e3, e2⟩

end Main

end CompleteLoopVoteTight
