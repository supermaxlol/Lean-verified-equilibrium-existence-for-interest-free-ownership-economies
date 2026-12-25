/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopConstitution
import CoreByPlace

/-!
# People choose how the voting rule changes over time

**Status: PROVED.**

`CompleteLoopConstitution` lets people choose one voting rule for all dates. `CoreByPlace` lets the rule differ by node, but
the rules there are given. Here people choose the whole path: which rule and which ballot range is in force after each history.

A plan names one charter at each node, from a menu. It may depend on the shocks. The vote on plans is held once,
before the first date, and everybody foresees what each plan brings.

## PROVED

- `one_change_stands`: the choice is to keep the plan in force or to take one given change, for example from a date on. Both have an outcome, every worth is a finite
  number, and one half is quota enough: one of the two is not beaten by the other.
- `one_change_witness`: yearly numbers. Votes go by claims for ever, or by heads from date 10 on.
- `mix_allowed`: a plan that names allowed terms at every node gives data by node as the core allows. So any change at any node is allowed.
- `plan_outcomes`: every plan has an outcome, the complete loop with no last date.
- `outcome_worth`: in every such outcome each household's worth is a finite number.
- `options_stand`: the same vote on any finite list of economies of the core, whatever they differ in.
- `plan_stands`: with `p` plans on the table and a first vote whose quota is at least `1 - 1 / p`, some plan is beaten by no other. For
  a long list that is close to unanimity.
- `all_plans_stand`: the same for the list of all plans on the first `N` dates, where the terms in force at date `N` stay for good.

## NEGATIVE

- `date_by_date_NEGATIVE`: suppose that people instead vote at each node on the terms there, with the choice at other nodes given. With exact worths, two nodes and two
  sets of terms, every pair of choices is then changed at one of the nodes, by everybody and under every quota below one. The worths are given numbers. Whether the
  core itself brings such worths is OPEN.
- That is about choices for certain. `MarkovGovernance.mixed_stationary_equilibrium_exists` (Stage 1287) lets a draw decide between rules, and then a consistent
  choice exists. It has finitely many rules and given payoffs, so it does not cover saving, prices or shares that answer to
  the rule. Whether a draw gives a consistent choice in the core is OPEN.
- `CompleteLoopConstitution.small_quota_NEGATIVE`: with a smaller quota than `1 - 1 / p` plans can beat each other in a circle.

## Limits

- **The promise is kept.** The vote is held once, before the first date, and nobody can reopen it. That people would still want the plan when a later date
  comes is not claimed.
- The levy rule and the shocks are the same in all plans.
- An outcome is picked for each plan. If a plan has more than one, which stands can depend on the pick.
- To stand is not to win: that a plan beats all others is not claimed.
-/

namespace CompleteLoopRulePath

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairInfinite CompleteLoopRepairTree CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds CompleteLoopNodeRange
open CompleteLoopConstitution (BeatsBy some_stands worth_of_best)
open CompleteLoopWitness (links_of_vote)
open CoreByPlace
open VotingRulesOnMenu (VotingRule)

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab : I → IHist St → ℝ}

/-! ## Plans -/

/-- **What a vote is held with**: how votes are counted and the ballot's range. -/
structure Terms (I : Type*) [Fintype I] [DecidableEq I] where
  rule : VotingRule I
  lo : ℝ
  hi : ℝ

/-- **The limits that the terms keep.** They are not voted on. The range is within that of `D`, the quota is one half or more, and
votes move smoothly with shares. -/
structure Terms.Fits (g : Terms I) (D : VData I κ J) : Prop where
  lo_ge : D.tlo ≤ g.lo
  lo_le : g.lo ≤ g.hi
  hi_le : g.hi ≤ D.thi
  quota : 1 / 2 ≤ g.rule.quota
  cont : ∀ j, Continuous fun x => g.rule.weights x j

/-- **Any plan is allowed (PROVED).** `σ` names the terms at each node, and all of them fit. -/
theorem mix_allowed {M : Type*} {g : M → Terms I} (hg : ∀ m, (g m).Fits D) {tr : CompleteLoopTree.Tree (IHist St)}
    {kap : IHist St → ℝ} {lo hi : IHist St → ℝ} {rl : IHist St → VotingRule I}
    (hN : NodeData D.ℓ D.tlo D.thi D.rule tr kap lq lab lo hi rl) (σ : IHist St → M) :
    NodeData D.ℓ D.tlo D.thi D.rule tr kap lq lab (fun n => (g (σ n)).lo) (fun n => (g (σ n)).hi)
      fun n => (g (σ n)).rule where
  lq_pos := hN.lq_pos
  lq_le := hN.lq_le
  lab_low := hN.lab_low
  lab_sum := hN.lab_sum
  lab_shut := hN.lab_shut
  lo_ge := fun _ => (hg _).lo_ge
  lo_le := fun _ _ => (hg _).lo_le
  hi_le := fun _ => (hg _).hi_le
  quota := fun _ _ => (hg _).quota
  cont := fun _ _ => (hg _).cont

/-- **A dated change**: the terms `m0` before date `t` and `m1` from then on. -/
def dated {M : Type*} (t : ℕ) (m0 m1 : M) (n : IHist St) : M := if n.1 < t then m0 else m1

/-- The history up to date `N`. -/
def upTo (N : ℕ) (n : IHist St) : (t : Fin (N + 1)) × (Fin t → St) :=
  ⟨⟨min n.1 N, by omega⟩, fun i => n.2 ⟨i, i.2.trans_le (min_le_left _ _)⟩⟩

/-- **All plans on the first `N` dates.** The terms in force at date `N` stay for good on that history. -/
def planOf {M : Type*} (N : ℕ) (π : (t : Fin (N + 1)) × (Fin t → St) → M) (n : IHist St) : M := π (upTo N n)

/-! ## Outcomes and worths -/

variable [Fintype St]

/-- **An outcome**: the loop at every node with no last date, with capital and capacity above a floor. -/
structure Outcome (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (u : ℝ)
    (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  loop : Loop e x0 f P u W c z a
  floor : 0 < c
  capital : ∃ m0 > 0, ∀ n, m0 ≤ z n 0
  compute : ∀ n, c ≤ z n 1

/-- `v` is what each household's plan is worth: its discounted expected utility over the endless future. -/
def IsWorth (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (v : I → ℝ) : Prop :=
  ∀ j, Tendsto (valN (W.at c z (W.y c z)) 0 j (a j)) atTop (𝓝 (v j))

/-- The conditions on the levy make the tree one that the core allows. -/
theorem placed_ok (hu : 0 ≤ u) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    {lo hi : IHist St → ℝ} {rl : IHist St → VotingRule I}
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl) :
    InfOK (placed e x0 f P D u hN) lbar k := by
  have hok := onTree_ok (D := D) hu hP hP1 hlev hrow
  exact ⟨hok.lam_nonneg, hok.lam_le, hok.open_or, hok.rows, hok.pr_pos, hok.pr_root, hok.pr_sum⟩

/-- **Worths are finite numbers (PROVED).** For any economy of the core with data by node, in any vote equilibrium whose links hold at every node and whose
capital and capacity stay above a floor. -/
theorem worth_exists {W : VInf St I κ J} (b : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {c : ℝ} {z : Plan (IHist St)}
    {a : I → IHist St → ℝ} (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n) (hc : 0 < c)
    {m0 : ℝ} (hm : 0 < m0) (hB : ∀ n, m0 ≤ z n 0) (hC : ∀ n, c ≤ z n 1) : ∃ v, IsWorth W c z a v := by
  have key : ∀ j, ∃ v, Tendsto (valN (W.at c z (W.y c z)) 0 j (a j)) atTop (𝓝 v) := fun j => by
    have hw : ∀ n, 0 < wgN (W.full c) plain z n := fun n => (hl n).covers.2
    obtain ⟨yl, h1, h2, h3⟩ : ∃ yl : ℝ, (0 < W.ℓ j → 0 < yl) ∧ 0 ≤ yl ∧ ∀ n, yl ≤ W.y c z j n := by
      rcases (b.ℓ_nonneg j).lt_or_eq with hl | hl
      · obtain ⟨yl, h1, h2⟩ := CompleteLoopAmendForever.income_floor b h hm hc hv.split_mem hB hC j hl
        exact ⟨yl, fun _ => h1, h1.le, h2⟩
      · refine ⟨0, fun h' => absurd hl.symm (ne_of_gt h'), le_rfl, fun n => mul_nonneg ?_ (hw n).le⟩
        exact (mul_nonneg W.keep.lq_pos.le (b.ℓ_nonneg j)).trans (W.keep.lab_low j n)
    exact worth_of_best b h h1 h2 (hj j)
      (fun n => CompleteLoopGroupExit.return_left b (hl n)) h3 (hv.pos j) (hv.best j)
  choose v hv' using key
  exact ⟨v, hv'⟩

/-- **In every outcome each household has a worth (PROVED).** -/
theorem outcome_worth {W : VInf St I κ J} (b : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {c : ℝ} {z : Plan (IHist St)}
    {a : I → IHist St → ℝ} (ho : Outcome e x0 f P u W c z a) : ∃ v, IsWorth W c z a v :=
  let ⟨_, hm, hB⟩ := ho.capital
  worth_exists b h hj ho.loop.votes (fun n => (ho.loop.chain n).1) ho.floor hm hB ho.compute

/-- **One of finitely many economies stands (PROVED).** People choose between `p` economies `W q` of the core, once, before the first date. They may differ in anything that
the core lets differ. With an outcome picked for each, some option is beaten by no other when the quota is at least `1 - 1 / p`. Votes are counted
at the shares `x`. -/
theorem options_stand {Q : Type*} [Fintype Q] [Nonempty Q] {W : Q → VInf St I κ J} (b : ∀ q, VoteBase (W q).toVData lbar)
    (h : ∀ q, InfOK (W q) lbar k) (hj : ∀ q j, 0 < (W q).ℓ j ∨ (W q).P.β j * (1 - (W q).P.δ) ^ (1 - (W q).σ j) < 1)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) {x : I → ℝ} (hx : ∀ j, 0 ≤ x j)
    {c : Q → ℝ} {z : Q → Plan (IHist St)} {a : Q → I → IHist St → ℝ} (ho : ∀ q, Outcome e x0 f P u (W q) (c q) (z q) (a q)) :
    ∃ v : Q → I → ℝ, (∀ q, IsWorth (W q) (c q) (z q) (a q) (v q)) ∧ ∃ q, ∀ q', ¬ BeatsBy R x v q' q := by
  choose v hv using fun q => outcome_worth (b q) (h q) (hj q) (ho q)
  exact ⟨v, hv, some_stands hx (R := fun _ => R) (fun _ _ => rfl) (fun _ => hR) v⟩

/-! ## The vote on plans -/

/-- The economy under a plan. -/
noncomputable def under (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (D : VData I κ J)
    (u : ℝ) {M : Type*} {g : M → Terms I} (hg : ∀ m, (g m).Fits D) {lo hi : IHist St → ℝ} {rl : IHist St → VotingRule I}
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (σ : IHist St → M) : VInf St I κ J := placed e x0 f P D u (mix_allowed hg hN σ)

section Vote

variable {M : Type*} {g : M → Terms I} {lo hi : IHist St → ℝ} {rl : IHist St → VotingRule I}

/-- **Every plan has an outcome (PROVED).** -/
theorem plan_outcomes [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (σ : IHist St → M) : ∃ c z a, Outcome e x0 f P u (under e x0 f P D u hg hN σ) c z a := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hL, -, -, hK, hC⟩ :=
    by_place b hj hu hx0 hP hP1 hlev hrow (mix_allowed hg hN σ)
  exact ⟨cT, z, a, hL, h2, ⟨m0, h1, fun n => (hK n).1⟩, fun n => (hC n).1⟩

/-- **Some plan stands (PROVED).** There are `p` plans on the table. The first constitution `R` has a quota of at least `1 - 1 / p`. For a
long list of plans that is close to unanimity. Pick any outcome for each plan. Then every worth is a finite number, and some plan
is beaten by no other. The vote is held once and the plan is kept: nobody can open it again later. -/
theorem plan_stands [DecidableEq St] [Nonempty St] [Nonempty I] {Q : Type*} [Fintype Q] [Nonempty Q] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (σ : Q → IHist St → M) {R : VotingRule I} (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) :
    (∀ π, ∃ c z a, Outcome e x0 f P u (under e x0 f P D u hg hN (σ π)) c z a) ∧
    ∀ (c : Q → ℝ) (z : Q → Plan (IHist St)) (a : Q → I → IHist St → ℝ),
      (∀ π, Outcome e x0 f P u (under e x0 f P D u hg hN (σ π)) (c π) (z π) (a π)) →
      ∃ v : Q → I → ℝ, (∀ π, IsWorth (under e x0 f P D u hg hN (σ π)) (c π) (z π) (a π) (v π)) ∧
        ∃ π, ∀ π', ¬ BeatsBy R D.x0 v π' π := by
  exact ⟨fun π => plan_outcomes b hj hu hx0 hP hP1 hlev hrow hg hN (σ π), fun c z a ho =>
    options_stand (W := fun π => under e x0 f P D u hg hN (σ π)) (fun _ => b)
      (fun π => placed_ok hu hP hP1 hlev hrow (mix_allowed hg hN (σ π))) (fun _ => hj) hR b.x0_nonneg ho⟩

/-- **One change of the rules (PROVED).** `σ0` is the plan in force and `σ1` changes it in a given way, for example from a date on. A quota of
one half is enough: with any outcome picked for each, one of the two is not beaten by the other. That last part is simple, since two groups can't both hold more than one
half of the votes. The content is that both plans have an outcome and that every worth is a finite number. -/
theorem one_change_stands [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (σ : Fin 2 → IHist St → M) {R : VotingRule I} (hR : 1 / 2 ≤ R.quota) :
    (∀ π, ∃ c z a, Outcome e x0 f P u (under e x0 f P D u hg hN (σ π)) c z a) ∧
    ∀ (c : Fin 2 → ℝ) (z : Fin 2 → Plan (IHist St)) (a : Fin 2 → I → IHist St → ℝ),
      (∀ π, Outcome e x0 f P u (under e x0 f P D u hg hN (σ π)) (c π) (z π) (a π)) →
      ∃ v : Fin 2 → I → ℝ, (∀ π, IsWorth (under e x0 f P D u hg hN (σ π)) (c π) (z π) (a π) (v π)) ∧
        (¬ BeatsBy R D.x0 v 1 0 ∨ ¬ BeatsBy R D.x0 v 0 1) := by
  obtain ⟨h1, h2⟩ := plan_stands b hj hu hx0 hP hP1 hlev hrow hg hN σ (R := R)
    (by rw [Fintype.card_fin]; norm_num; linarith)
  refine ⟨h1, fun c z a ho => ?_⟩
  obtain ⟨v, hv, π, hπ⟩ := h2 c z a ho
  exact ⟨v, hv, by fin_cases π; exacts [Or.inl (hπ 1), Or.inr (hπ 0)]⟩

/-- **All plans on the first `N` dates (PROVED).** They are finitely many. The terms at date `N` stay for good. The quota needed is that of
`plan_stands` for the number of all such plans, so it is close to one. -/
theorem all_plans_stand [DecidableEq St] [Nonempty St] [Nonempty I] [Fintype M] [Nonempty M] (N : ℕ) (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card (((t : Fin (N + 1)) × (Fin t → St)) → M) : ℝ) ≤ R.quota)
    {c : _ → ℝ} {z : _ → Plan (IHist St)} {a : _ → I → IHist St → ℝ}
    (ho : ∀ π : ((t : Fin (N + 1)) × (Fin t → St)) → M,
      Outcome e x0 f P u (under e x0 f P D u hg hN (planOf N π)) (c π) (z π) (a π)) :
    ∃ v : _ → I → ℝ, (∀ π, IsWorth (under e x0 f P D u hg hN (planOf N π)) (c π) (z π) (a π) (v π)) ∧
      ∃ π, ∀ π', ¬ BeatsBy R D.x0 v π' π :=
  (plan_stands b hj hu hx0 hP hP1 hlev hrow hg hN (planOf N) hR).2 c z a ho

end Vote

/-! ## NEGATIVE: a vote at each node with the rest given -/

/-- **NEGATIVE: votes held node by node can go round (PROVED).** Two nodes `n` and two sets of terms at each. `v n c` is what households get from node `n` on
when `c` names the terms at both nodes. Whatever is chosen, at one of the nodes the other terms beat those chosen there, with
the choice at the other node given. Everybody gains from it, so this holds under every rule with a quota below one and some votes to
count. These are choices for certain. -/
theorem date_by_date_NEGATIVE : ∃ v : Bool → (Bool → Bool) → ℝ, ∀ c : Bool → Bool, ∃ n : Bool,
    ∀ {I : Type} [Fintype I] [DecidableEq I] (R : VotingRule I) (x : I → ℝ), R.quota < 1 → 0 < ∑ i, R.weights x i →
      BeatsBy R x (fun m (_ : I) => v n (Function.update c n m)) (!(c n)) (c n) := by
  refine ⟨fun n c => if (c true = c false) = (n = true) then 1 else 0, fun c => ?_⟩
  have key : ∃ n : Bool, (if (Function.update c n (c n) true = Function.update c n (c n) false) = (n = true) then (1 : ℝ) else 0)
      < if (Function.update c n (!(c n)) true = Function.update c n (!(c n)) false) = (n = true) then 1 else 0 := by
    cases h1 : c true <;> cases h2 : c false
    · exact ⟨false, by simp [Function.update, h1, h2]⟩
    · exact ⟨true, by simp [Function.update, h1, h2]⟩
    · exact ⟨true, by simp [Function.update, h1, h2]⟩
    · exact ⟨false, by simp [Function.update, h1, h2]⟩
  obtain ⟨n, hn⟩ := key
  refine ⟨n, fun {I} _ _ R x hq hw => ⟨univ, ?_, fun _ _ => hn⟩⟩
  show R.quota * ∑ i, R.weights x i < ∑ i ∈ univ, R.weights x i
  nlinarith

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CoreSectors CompleteLoopOutcomes
  CompleteLoopRepairLedger

/-- Votes by claims, and votes by heads. The whole split of the levy is on the ballot. -/
noncomputable def twoTerms (m : Bool) : Terms (Fin 2) :=
  ⟨if m then headRule (Fin 2) else VotingRulesOnMenu.majorityRule, 0, 1⟩

theorem twoTerms_fits (m : Bool) : (twoTerms m).Fits ownD where
  lo_ge := le_rfl
  lo_le := zero_le_one
  hi_le := le_rfl
  quota := by cases m <;> exact le_rfl
  cont := fun j => by
    cases m
    · exact continuous_apply j
    · exact continuous_const

/-- Votes by claims for ever, or by heads from date 10 on. -/
def twoPlans (π : Fin 2) : IHist Bool → Bool := if π = 0 then fun _ => false else dated 10 false true

/-- The economy of the witness under a plan. -/
noncomputable def changeW (π : Fin 2) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  under shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) twoTerms_fits
    (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
      fun n => switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n)) (twoPlans π)

/-- **Witness (PROVED).** Yearly numbers, and a cut with chance `1/4` after every history. Two households with equal labour own three
quarters and a quarter of the claims. Votes go by claims. On the table is a change to one household, one vote from date 10 on. Both plans have an outcome, and
whichever outcomes are picked, one of the two plans is not beaten by the other. Under the change the first household carries any vote alone at
the first date, and nobody carries a vote alone from date 10 on. -/
theorem one_change_witness :
    (∀ π, ∃ c z a, Outcome shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000)
      (changeW π) c z a) ∧
    (∀ (c : Fin 2 → ℝ) (z : Fin 2 → Plan (IHist Bool)) (a : Fin 2 → Fin 2 → IHist Bool → ℝ),
      (∀ π, Outcome shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000)
        (changeW π) (c π) (z π) (a π)) →
      ∃ v : Fin 2 → Fin 2 → ℝ, (∀ π, IsWorth (changeW π) (c π) (z π) (a π) (v π)) ∧
        (¬ BeatsBy VotingRulesOnMenu.majorityRule ownD.x0 v 1 0 ∨ ¬ BeatsBy VotingRulesOnMenu.majorityRule ownD.x0 v 0 1)) ∧
    VotingPower.Decisive (((changeW 1).rl ⟨0, Fin.elim0⟩).weights ownD.x0) ((changeW 1).rl ⟨0, Fin.elim0⟩).quota {0} ∧
    ∀ n : IHist Bool, 10 ≤ n.1 → ∀ x j, ¬ VotingPower.Decisive (((changeW 1).rl n).weights x) ((changeW 1).rl n).quota {j} := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨h1, h2⟩ := one_change_stands (St := Bool) (e := shock) (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) (D := ownD) ownD_base
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n) : ℝ) ≤ 200 := by
        exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) twoTerms_fits
    (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool) _) twoPlans
    (R := VotingRulesOnMenu.majorityRule) le_rfl
  refine ⟨h1, h2, ?_, fun n hn x j => ?_⟩
  · have r0 : (changeW 1).rl ⟨0, Fin.elim0⟩ = VotingRulesOnMenu.majorityRule := rfl
    rw [r0]
    show (1 / 2 : ℝ) * ∑ i, _ < ∑ i ∈ {(0 : Fin 2)}, _
    have hx : ownD.x0 = ![3 / 4, 1 / 4] := rfl
    simp only [VotingRulesOnMenu.majorityRule, id, hx, Fin.sum_univ_two, sum_singleton]
    norm_num
  · have r1 : (changeW 1).rl n = headRule (Fin 2) := by
      show (twoTerms (dated 10 false true n)).rule = _
      unfold dated; rw [ite_eq_right (by omega)]; rfl
    rw [r1]
    show ¬ (1 / 2 : ℝ) * ∑ i : Fin 2, (1 : ℝ) < ∑ i ∈ {j}, (1 : ℝ)
    norm_num

end Witness

end CompleteLoopRulePath

#print axioms CompleteLoopRulePath.mix_allowed
#print axioms CompleteLoopRulePath.placed_ok
#print axioms CompleteLoopRulePath.worth_exists
#print axioms CompleteLoopRulePath.outcome_worth
#print axioms CompleteLoopRulePath.options_stand
#print axioms CompleteLoopRulePath.plan_outcomes
#print axioms CompleteLoopRulePath.plan_stands
#print axioms CompleteLoopRulePath.one_change_stands
#print axioms CompleteLoopRulePath.all_plans_stand
#print axioms CompleteLoopRulePath.date_by_date_NEGATIVE
#print axioms CompleteLoopRulePath.twoTerms_fits
#print axioms CompleteLoopRulePath.one_change_witness
