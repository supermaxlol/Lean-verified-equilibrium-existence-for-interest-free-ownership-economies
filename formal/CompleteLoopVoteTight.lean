/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeOwners
import CompleteLoopRepairInfinite

/-!
# The finite version of the complete loop

**The theorem to cite is `hours_votes_tight`.** Its witness is
`idle_owner_witness`, and its limits are listed below in full.

`CompleteLoopVoteTreeRange` has the milestone chain with votes on every finite
tree of shocks. Compute capacity wears out there and is paid for out of the
rent. `CompleteLoopRepairLedger` accounts for the levy. This file joins them.
Three things could take goods away without a use: a levy above what the
institution needs, compute whose price is above what it costs, and a part of
output that is paid to nobody. Here all three are closed in one economy.

## Results

- `votes_tight` (**PROVED**): existence from primitives on every finite tree of
  shocks, for the levy that is one administration while financing is open and
  two after a failure. The households vote on who pays it and on new compute
  capacity. The institution's stock never exceeds one administration.
- `hours_votes_tight` (**PROVED**): the same when households choose their hours.
  Both cover owners who never work. Each household has some labour or starts
  with some claims.
- `VoteSplit`, `vote_split` (**PROVED**): settlement at a node, whichever date
  comes next. Output, the capital that is left and the stock brought in are:
  what households use, capital carried out, investment in capacity, compute's
  running cost, administration paid, the stock carried on, and what a cut
  destroyed. No term is left over.
- `LastAt`, `vote_last`, `last_carries_none` (**PROVED**): the last date. No levy
  is set there (`lastFree`), since it would buy administration for a date that
  does not come. Nothing is carried out or invested. What households use and
  compute's running cost are everything.
- `root_split` (**PROVED**): which way the vote on the levy goes at the first
  date, for any number of households. One household with most of the claims
  decides, when votes go by claims. If its share of claims is
  above its share of labour, labour pays. If it is below, capital pays.

## Witnesses, at yearly numbers

- `idle_owner_witness`: chosen hours, and an owner of all claims who cannot work.
  It works zero hours, consumes at every node, and votes the whole levy onto
  labour. The levy, what compute costs and the cost of work are all positive.
- `owners_witness`: compute is scarce at the first date, capacity falls to the
  next, a cut closes financing, and the owner of all claims votes the whole
  levy onto labour.
- `workers_witness`: the household that decides has more of the labour than of
  the claims, and votes the whole levy onto capital.
- `hours_accounts_witness`: with chosen hours the levy, what compute costs and
  the cost of work are all positive at every node with a next date.

## NEGATIVE

- `drop_one_NEGATIVE`: leave out the levy's uses, or what compute costs to run
  and to build, or the cost of work, and output is not used up. The levies that
  pile up are in `CompleteLoopRepairLedger` (`surplus_grows_NEGATIVE`,
  `flat_NEGATIVE`).
- `CompleteLoopVoteTreeOwners.no_means_NEGATIVE`: a household with neither
  labour nor claims. No vote equilibrium exists.
- `CompleteLoopNodeRange.least_output_needed_NEGATIVE`: drop the least output that
  the floor of capacity gives. Nobody carries any claims.

## Why the institution's stock is no leak

The institution holds units of administration, not goods. Two lines balance,
each on its own, and neither puts a price on the stock.

- **Goods**, `CompleteLoopVoteTreeChain.VoteAt.goods` (**PROVED** at every node by
  `vote_at`): what households use, capital carried out, investment, the levy and
  compute's running cost are all of output and the capital that is left. The
  levy is the output that is turned into units there, at that date's cost.
- **Units**, `CompleteLoopRepairLedger.step_ledger` (**PROVED** at every step):
  the stock and the levy are administration paid, the stock carried on and what
  a cut destroyed, as whole numbers.

`VoteSplit` only writes the two lines as one. It multiplies the units by the
cost of a unit at its own node, on both sides, so any price would do. When
output moves that price moves, and the stock is worth more or less in goods,
but no goods appear or disappear.

## Limits, in full

What is given and not explained here:

- **The tree is finite.** At the last date the institution still holds its stock,
  and capacity is still there. Neither can be consumed.
- **The levy's size is a rule, not a vote.** It is one administration while
  financing is open and two after a failure. Votes set who pays, inside the
  given range from `tlo` to `thi`, and how much is invested.
- **What a unit of administration costs is given**, as the share `u` of output.
- **The voting rule and its quota are given**, with a quota of at least one half.
- **The floor of capacity is a rule.** The rent pays for it before the vote.
- **The first capital, claims, capacity and stock are given.**

What is left out:

- **A surge in costs**, as in `CompleteLoopRepairLedger`. Every other shock and
  every law of the shocks is covered.
- **What a cut destroys is a real loss.** It has its own term.
- **Hours do not respond to the levy or its split.** Labour's part is a head
  charge by labour share. Wealth does not change hours either.

How far the votes go:

- A ballot is about one change at one node. A voter plans anew from there and
  counts its own incomes there and at the next nodes. It takes what the others
  carry, and so capital, as given.
- Which way the vote on investment goes is not shown. `root_split` settles the
  vote on the levy at the first date only.

Conditions on people and technology:

- Curvature is above one, patience is below one, and some capital wears out but
  not all.
- Each household can work or starts with some claims. Nobody borrows.
- Capital and labour each keep something when the largest levy falls on them as
  far as the ballot allows (`cap_ok`, `wage_ok`).
- Output per unit of capital is unbounded near zero capital and vanishes at
  large capital. The production functions used here have this
  (`fixedL_top`, `hoursMkt_top`).

Uniqueness is not claimed. The floors and the top are proved to exist and are
not computed. The numbers in the witnesses are an example and are not fitted
to data.
-/

namespace CompleteLoopVoteTight

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeWitness CrraGeneralSigma
open CompleteLoopVoteTreeHours (hoursD hours_base hours_node hours_best HoursAt HoursBest hoursN)
open CompleteLoopVoteTreeOwners (ownG ownG_base)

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
compute capacity that wears out and costs `bc` a unit, and the voting rule. A
household may have no labour, when it starts with some claims. The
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

/-- **The finite version of the complete loop (PROVED). This is the theorem to
cite.** From conditions on technology, patience, ability, starting claims, the
levy and the voting rule (`HoursBase`), on every finite tree of shocks there is
an equilibrium with all of this at once.

- Each household chooses consumption, hours and claims, and no other plan does
  better against the risk. The labour market clears at every node.
- At every node households vote on who pays the levy and on new compute
  capacity, and no decisive coalition gains from another choice.
- The milestone chain holds at every node, and every use of output is named.
- One floor and one top for capital, and one floor for capacity, serve every
  law and every length of the tree.

A household may be unable to work, when it starts with some claims. It is then
an owner who works zero hours. -/
theorem hours_votes_tight [Nonempty I] [DecidableEq J] {G : CompleteLoopHours.HEcon I κ J}
    {x : I → ℝ} {dc bc tlo thi lbar u : ℝ} {r : VotingRulesOnMenu.VotingRule I}
    (h : CompleteLoopVoteTreeHours.HoursBase G x dc bc tlo thi r lbar) (hu : 0 ≤ u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ G.P.K0 ∧ G.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, TightVotes e x0 P T (hoursD G x dc bc tlo thi r) u c z a ∧
          (∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, HoursAt G (tightV e x0 P T (hoursD G x dc bc tlo thi r) u c) z a n) ∧
          HoursBest G (tightV e x0 P T (hoursD G x dc bc tlo thi r) u c) z a := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, hall⟩ := votes_tight.{w'} (hours_base h) hu
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 P T _ _ hx0 hb hs hP0 hP1 hl => ?_⟩
  obtain ⟨z, a, e1, e2⟩ := hall St e x0 P T hx0 hb hs hP0 hP1 hl
  have hK := fun n => (e1.chain n).1.owned.1
  have hC := fun n => (e1.chain n).1.room
  exact ⟨z, a, e1, e2, fun n => hours_node h.hreg rfl rfl (hK n) (hC n),
    hours_best h.hreg rfl rfl h.σ_gt_one (fun j n => mul_pos (pow_pos (h.hreg.reg.β_pos j) _)
      ((histProb_pos_iff hP0 _).2 n.2)) e1.eq hK hC⟩

end Main

/-! ## Which way the vote on the levy goes -/

section Root

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}

omit [Fintype Nd] in
/-- At the first date a household's share of the claims is its first share. -/
theorem root_share (hn : V.tr.par n = none) (hK : V.P.K0 ≠ 0) : xN V plain z a n = V.x0 := by
  funext j
  have h1 : ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = V.x0 j * V.P.K0 := by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = _
    rw [hn]
  have h2 : kN V plain z n = V.P.K0 := by unfold kN; rw [hn]
  unfold xN
  rw [h1, h2, mul_div_cancel_right₀ _ hK]

/-- **One household with most of the claims decides (PROVED).** Votes go by
claims. If its share of claims is above its share of labour, the levy falls on
labour. If it is below, the levy falls on capital. -/
theorem root_split (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hr : V.rl n = VotingRulesOnMenu.majorityRule) (hP : MktReg V.prod)
    (hv : VoteEq V plain z a) (h : VoteAt V z a n) (hn : V.tr.par n = none) (hK : 0 < V.P.K0)
    (hlam : 0 < V.lam n) {i0 : I} (h0 : 1 / 2 < V.x0 i0) (hx : ∑ i, V.x0 i = 1) :
    (V.lab i0 n < V.x0 i0 → z n 2 = V.lo n) ∧ (V.x0 i0 < V.lab i0 n → z n 2 = V.hi n) := by
  have hs := root_share (z := z) (a := a) hn hK.ne'
  have hY : 0 < V.lam n * yN V plain z n := mul_pos hlam (hP.Y_pos h.room h.owned.1)
  have hG : VotingPower.Decisive ((V.rl n).weights (xN V plain z a n)) (V.rl n).quota {i0} := by
    rw [hs, hr]
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ i, V.x0 i < ∑ i ∈ {i0}, V.x0 i
    rw [sum_singleton, hx]
    linarith
  refine ⟨fun hl => split_low hσ hπ hv hY hG fun i hi => ?_,
    fun hl => split_high hσ hπ hv hY hG fun i hi => ?_⟩
  · rw [mem_singleton.1 hi, hs]; exact hl
  · rw [mem_singleton.1 hi, hs]; exact hl

end Root

/-! ## Witnesses at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness
open CompleteLoopRepairInfinite (bool_cut)
open CompleteLoopRepairEquilibrium (year_num)

/-- The levy is positive at every node with a next date. -/
theorem levy_pos {T : ℕ} {m n : RHist cutP T} (hp : (reachTree cutP T).par n = some m) :
    100 ≤ levyAt shock canonicalInstitutionalState
      (lastFree T (tightRule canonicalInstitutionalState)) (nodeList m.1) := by
  obtain ⟨s, hs⟩ := reach_follows.step n m hp
  have h1 : (nodeList m.1).length < T := by
    have h2 := len_le n
    have h3 : nodeList n.1 = s :: nodeList m.1 := hs
    rw [h3] at h2
    exact h2
  rw [levy_lastFree h1]
  show 100 ≤ (if _ then 2 * 100 else 100)
  split_ifs <;> norm_num

/-- The first cut closes financing. -/
theorem first_cut {T : ℕ} (hT : 1 ≤ T) :
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (lastFree T (tightRule canonicalInstitutionalState)) [true]) := by
  have hv := canonical_institutional_viability
  rw [state_lastFree [true] hT]
  intro ho
  have h1 : repairCost (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) []) (shock true)
        ≤ tightRule canonicalInstitutionalState [] _ := (viable_cons_iff hv [] true).2.1 ho
  have h2 : tightRule canonicalInstitutionalState []
      (stateAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) [])
        = 100 := (raise_levy (e := shock) hv _ _ []).1 (viable_open hv)
  rw [bool_cut, h2] at h1
  omega

/-- **The economy of `yearD` with the other balance of interests.** The first
household has three quarters of the claims and nine tenths of the labour. -/
noncomputable def yearW : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with x0 := ![3 / 4, 1 / 4], ℓ := ![9 / 10, 1 / 10] }

theorem yearW_base : VoteBase yearW (1 / 50) :=
  { yearD_base with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [yearW]
    able := fun j => Or.inl (by fin_cases j <;> norm_num [yearW])
    ℓ_sum := by rw [Fin.sum_univ_two]; norm_num [yearW]
    x0_nonneg := fun j => by fin_cases j <;> norm_num [yearW]
    x0_sum := by rw [Fin.sum_univ_two]; norm_num [yearW] }

theorem cutP_law : (∀ h s, 0 ≤ cutP h s) ∧ ∀ h, ∑ s, cutP h s = 1 :=
  ⟨fun _ b => by cases b <;> norm_num [cutP], fun _ => by norm_num [cutP]⟩

/-- **A yearly economy, a cut with chance `1/4`, and votes by claims.** On trees
of every length there is an equilibrium with every use of output named. A cut
closes financing. The first household has most of the claims, so it decides who
pays the levy at the first date. -/
theorem year_votes {D : VData (Fin 2) (Fin 1) (Fin 1)} (b : VoteBase D (1 / 50))
    (hr : D.rule = VotingRulesOnMenu.majorityRule) (h0 : 1 / 2 < D.x0 0) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ ∀ (T : ℕ) [Fintype (RHist cutP T)]
      [DecidableEq (RHist cutP T)], 1 ≤ T → ∃ z a,
      TightVotes shock canonicalInstitutionalState cutP T D (1 / 10000) c z a ∧
      (∃ n : RHist cutP T, ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1))) ∧
      ∀ n, (reachTree cutP T).par n = none → (∃ k, (reachTree cutP T).par k = some n) →
        (D.ℓ 0 < D.x0 0 → z n 2 = D.tlo) ∧ (D.x0 0 < D.ℓ 0 → z n 2 = D.thi) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_tight b (u := 1 / 10000) (by norm_num)
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, -⟩ := h Bool shock canonicalInstitutionalState cutP T hv canonical_tight.1
    (fun s => by cases s <;> decide) cutP_law.1 cutP_law.2 (by rw [canonical_tight.2]; norm_num)
  refine ⟨z, a, e1, ?_, fun n hn ⟨k, hk⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := node_exists (P := cutP) (T := T) [true] ⟨by norm_num [cutP], trivial⟩ hT
    exact ⟨n, by rw [hn]; exact first_cut hT⟩
  · have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
        (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1) := by
      exact_mod_cast levy_pos hk
    exact root_split (V := tightV shock canonicalInstitutionalState cutP T D (1 / 10000) c)
      b.σ_gt_one (fun j n => mul_pos (pow_pos (b.reg.β_pos j) _)
        ((histProb_pos_iff cutP_law.1 _).2 n.2)) hr b.mreg e1.eq (e1.chain n).1 hn b.reg.K0_pos
      (mul_pos (by linarith) (by norm_num)) h0 b.x0_sum

/-- **Witness: owners vote the levy onto labour, and capacity moves (PROVED).**
Yearly numbers with scarce compute at the start, and a levy of 1% of output and
2% after a failure. The first household holds all claims and half of the labour.
It carries the vote, and labour pays the whole levy at the first date. Compute
earns a rent there, and capacity falls to the next date. A cut closes
financing. -/
theorem owners_witness :
    ∃ m0 M c : ℝ, 0 < m0 ∧ m0 ≤ 64 ∧ 64 ≤ M ∧ 0 < c ∧ ∀ (T : ℕ) [Fintype (RHist cutP T)]
      [DecidableEq (RHist cutP T)], 1 ≤ T → ∃ z a,
      TightVotes shock canonicalInstitutionalState cutP T yearD (1 / 10000) c z a ∧
      (∃ n : RHist cutP T, ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1))) ∧
      ∀ n k, (reachTree cutP T).par n = none → (reachTree cutP T).par k = some n → z n 2 = 0 ∧
        0 < rnN (tightV shock canonicalInstitutionalState cutP T yearD (1 / 10000) c) plain z n ∧
        cap (tightV shock canonicalInstitutionalState cutP T yearD (1 / 10000) c) z k
          < cap (tightV shock canonicalInstitutionalState cutP T yearD (1 / 10000) c) z n := by
  have hx : yearD.ℓ 0 = 1 / 2 ∧ yearD.x0 0 = 1 := ⟨rfl, rfl⟩
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := year_votes yearD_base rfl (by rw [hx.2]; norm_num)
  have hK : (yearD.P).K0 = 64 := year_num.2
  rw [hK] at h2 h3
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, e2, e3⟩ := h T hT
  exact ⟨z, a, e1, e2, fun n k hn hk => ⟨(e3 n hn ⟨k, hk⟩).1 (by rw [hx.1, hx.2]; norm_num),
    (capacity_falls rfl hn hk (e1.chain n).1).2⟩⟩

/-- **Witness: the vote goes the other way (PROVED).** The same economy, but the
household that decides has more of the labour than of the claims. It puts the
whole levy on capital at the first date. -/
theorem workers_witness : ∃ c, ∀ (T : ℕ) [Fintype (RHist cutP T)] [DecidableEq (RHist cutP T)],
    1 ≤ T → ∃ z a, TightVotes shock canonicalInstitutionalState cutP T yearW (1 / 10000) c z a ∧
      ∀ n k, (reachTree cutP T).par n = none → (reachTree cutP T).par k = some n → z n 2 = 1 := by
  have hx : yearW.ℓ 0 = 9 / 10 ∧ yearW.x0 0 = 3 / 4 := ⟨rfl, rfl⟩
  obtain ⟨m0, M, c, -, -, -, -, h⟩ := year_votes yearW_base rfl (by rw [hx.2]; norm_num)
  refine ⟨c, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, -, e3⟩ := h T hT
  exact ⟨z, a, e1, fun n k hn hk => (e3 n hn ⟨k, hk⟩).2 (by rw [hx.1, hx.2]; norm_num)⟩

/-- **Witness: chosen hours, and all three accounts are there (PROVED).** The
yearly economy with chosen hours and votes. At every node with a next date the
levy, what compute costs and the cost of work are all positive, so by
`drop_one_NEGATIVE` none of them can be left out. -/
theorem hours_accounts_witness (T : ℕ) [Fintype (RHist cutP T)] [DecidableEq (RHist cutP T)] :
    ∃ c z a, TightVotes shock canonicalInstitutionalState cutP T
        (hoursD CompleteLoopVoteTreeHours.yearG ![1, 0] (1 / 5) 100 0 1
          VotingRulesOnMenu.majorityRule) (1 / 10000) c z a ∧
      (∀ n, HoursAt CompleteLoopVoteTreeHours.yearG (tightV shock canonicalInstitutionalState cutP T
        (hoursD CompleteLoopVoteTreeHours.yearG ![1, 0] (1 / 5) 100 0 1
          VotingRulesOnMenu.majorityRule) (1 / 10000) c) z a n) ∧
      ∀ n, (∃ k, (reachTree cutP T).par k = some n) →
        let V := tightV shock canonicalInstitutionalState cutP T
          (hoursD CompleteLoopVoteTreeHours.yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000) c
        0 < V.lam n * yN V plain z n ∧
        0 < V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) ∧
        0 < ∑ j, V.work j (cap V z n) (kN V plain z n) := by
  have hb := hours_base CompleteLoopVoteTreeHours.yearG_base
  obtain ⟨m0, M, c, -, -, -, -, h⟩ := hours_votes_tight CompleteLoopVoteTreeHours.yearG_base
    (u := 1 / 10000) (by norm_num)
  obtain ⟨z, a, e1, -, e3, -⟩ := h Bool shock canonicalInstitutionalState cutP T
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    cutP_law.1 cutP_law.2 (by rw [canonical_tight.2]; norm_num)
  refine ⟨c, z, a, e1, e3, fun n ⟨k, hk⟩ => ?_⟩
  have hC := (e1.chain n).1.room
  have hK := (e1.chain n).1.owned.1
  have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
      (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1) := by
    exact_mod_cast levy_pos hk
  refine ⟨mul_pos (mul_pos (by linarith) (by norm_num)) (hb.mreg.Y_pos hC hK),
    mul_pos hb.mreg.uc_pos (lt_min (hb.mreg.D_pos hK) hC), ?_⟩
  refine lt_of_lt_of_eq (mul_pos ?_ (hb.mreg.Y_pos hC hK)) (hb.work_sum _ _ hC hK).symm
  show (0 : ℝ) < 1 - scarceP.α - scarceP.γ - (1 - scarceP.α - scarceP.γ) / (1 + 1)
  norm_num [scarceP, CompleteLoopCapitalRange.ordP]

/-- **Witness of the finite version: an owner who never works (PROVED).** The
yearly economy of `CompleteLoopVoteTreeOwners`. One household can work and
starts with nothing. The other owns all claims at the start and cannot work. A
cut comes with chance `1/4` a year and closes financing. On trees of every
length with a second date there is an equilibrium with every use of output
named. The owner works zero hours, consumes at every node, and votes the whole
levy onto labour at the first date. The levy, what compute costs and the cost
of work are positive at every node with a next date. -/
theorem idle_owner_witness :
    ∃ m0 M c : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ (T : ℕ) [Fintype (RHist cutP T)] [DecidableEq (RHist cutP T)],
      1 ≤ T → ∃ (V : VTree (RHist cutP T) (Fin 2) (Fin 1) (Fin 1)) (z : Plan (RHist cutP T))
        (a : Fin 2 → RHist cutP T → ℝ),
        V = tightV shock canonicalInstitutionalState cutP T
          (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) c ∧
        TightVotes shock canonicalInstitutionalState cutP T
          (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) c z a ∧
        (∀ n, (∃ k, V.tr.par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        (∀ n, HoursAt ownG V z a n) ∧ HoursBest ownG V z a ∧
        (∃ n : RHist cutP T, ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
          (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1))) ∧
        (∀ n, 0 < hoursN ownG V z 0 n ∧ hoursN ownG V z 1 n = 0 ∧ 0 < cons V z a 1 n) ∧
        (∀ n, V.tr.par n = none → z n 2 = 0) ∧
        ∀ n, (∃ k, V.tr.par k = some n) → 0 < V.lam n * yN V plain z n ∧
          0 < V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) ∧
          0 < ∑ j, V.work j (cap V z n) (kN V plain z n) := by
  have hb := hours_base ownG_base
  obtain ⟨m0, M, c, h1, -, -, h4, h⟩ := hours_votes_tight ownG_base (u := 1 / 10000) (by norm_num)
  refine ⟨m0, M, c, h1, h4, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, e2, e3, e4⟩ := h Bool shock canonicalInstitutionalState cutP T
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    cutP_law.1 cutP_law.2 (by rw [canonical_tight.2]; norm_num)
  have hlam : ∀ n k : RHist cutP T, (reachTree cutP T).par k = some n →
      0 < (tightV shock canonicalInstitutionalState cutP T
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 10000) c).lam n := fun n k hk => by
    have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
        (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1) := by
      exact_mod_cast levy_pos hk
    exact mul_pos (by linarith) (by norm_num)
  refine ⟨_, z, a, rfl, e1, e2, e3, e4, ?_, fun n => ?_, fun n hn => ?_, fun n ⟨k, hk⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := node_exists (P := cutP) (T := T) [true] ⟨by norm_num [cutP], trivial⟩ hT
    exact ⟨n, by rw [hn]; exact first_cut hT⟩
  · have hw := (e3 n).market.2.2.2.1.1
    refine ⟨?_, ?_, ((e1.chain n).1.saving 1).2⟩
    · show 0 < (_ * (1 : ℝ) / 1) ^ (1 : ℝ)
      rw [Real.rpow_one, mul_one, div_one]; exact hw
    · show (_ * (0 : ℝ) / 1) ^ (1 : ℝ) = 0
      rw [Real.rpow_one, mul_zero, zero_div]
  · obtain ⟨k, hk⟩ : ∃ k, (reachTree cutP T).par k = some n := by
      obtain ⟨k, hk⟩ := node_exists (P := cutP) (T := T) [true] ⟨by norm_num [cutP], trivial⟩ hT
      exact ⟨k, par_of_cons (s := true) (by rw [hk, reach_follows.root n hn])⟩
    refine (root_split (V := tightV shock canonicalInstitutionalState cutP T
      (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) c)
      (i0 := 1) hb.σ_gt_one (fun j n => mul_pos (pow_pos (hb.reg.β_pos j) _)
        ((histProb_pos_iff cutP_law.1 _).2 n.2)) rfl hb.mreg e1.eq (e1.chain n).1 hn hb.reg.K0_pos
      (hlam n k hk) (by show (1 / 2 : ℝ) < 1; norm_num) hb.x0_sum).1 ?_
    show CompleteLoopHours.ell ownG 1 < 1
    have h7 : CompleteLoopHours.ell ownG 0 + CompleteLoopHours.ell ownG 1 = 1 := by
      have := CompleteLoopHours.ell_sum ownG_base.hreg
      rwa [Fin.sum_univ_two] at this
    have h8 : 0 < CompleteLoopHours.ell ownG 0 := div_pos
      (CompleteLoopHours.eff_pos ownG_base.hreg (by norm_num [ownG]))
      (CompleteLoopHours.Th_pos ownG_base.hreg)
    linarith
  · have hC := (e1.chain n).1.room
    have hK := (e1.chain n).1.owned.1
    refine ⟨mul_pos (hlam n k hk) (hb.mreg.Y_pos hC hK),
      mul_pos hb.mreg.uc_pos (lt_min (hb.mreg.D_pos hK) hC), ?_⟩
    refine lt_of_lt_of_eq (mul_pos ?_ (hb.mreg.Y_pos hC hK)) (hb.work_sum _ _ hC hK).symm
    show (0 : ℝ) < 1 - scarceP.α - scarceP.γ - (1 - scarceP.α - scarceP.γ) / (1 + 1)
    norm_num [scarceP, CompleteLoopCapitalRange.ordP]

end Witness

end CompleteLoopVoteTight

#print axioms CompleteLoopVoteTight.state_lastFree
#print axioms CompleteLoopVoteTight.levy_lastFree
#print axioms CompleteLoopVoteTight.levy_last
#print axioms CompleteLoopVoteTight.vote_split
#print axioms CompleteLoopVoteTight.last_carries_none
#print axioms CompleteLoopVoteTight.vote_last
#print axioms CompleteLoopVoteTight.drop_one_NEGATIVE
#print axioms CompleteLoopVoteTight.len_le
#print axioms CompleteLoopVoteTight.tight_le
#print axioms CompleteLoopVoteTight.tight_row
#print axioms CompleteLoopVoteTight.tight_of_chain
#print axioms CompleteLoopVoteTight.votes_tight
#print axioms CompleteLoopVoteTight.hours_votes_tight
#print axioms CompleteLoopVoteTight.root_share
#print axioms CompleteLoopVoteTight.root_split
#print axioms CompleteLoopVoteTight.levy_pos
#print axioms CompleteLoopVoteTight.first_cut
#print axioms CompleteLoopVoteTight.yearW_base
#print axioms CompleteLoopVoteTight.cutP_law
#print axioms CompleteLoopVoteTight.year_votes
#print axioms CompleteLoopVoteTight.owners_witness
#print axioms CompleteLoopVoteTight.workers_witness
#print axioms CompleteLoopVoteTight.hours_accounts_witness
#print axioms CompleteLoopVoteTight.idle_owner_witness
