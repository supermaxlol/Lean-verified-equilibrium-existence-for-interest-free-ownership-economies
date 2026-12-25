/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmend

/-!
# A challenge to the levy rule, when voters look at their own dues

Anyone at a node may move to replace the levy rule from there on. A household
gains when it has a plan that keeps the limits of the new gates, changes
nothing outside the subtree, and gives more expected utility at the new dues.
The motion carries when a decisive coalition gains. In this file voters look
at their own dues and at their own gate, and take the rest of the economy as
given. `CompleteLoopAmendValue` lets them see all of it.

## PROVED

- `motion_gain_le`: a motion that opens no gate is worth at most the dues it
  saves, valued at the household's own marginal utility and chances.
- `free_gate`: a shut gate that does not bind is not missed.
- `payers_decide`: under votes by claims those who owe part of the levy are
  decisive.
- `no_levy_stands`: with two dates, a rule that charges nothing stands against
  every other rule. With `last_levy_falls` this settles two dates.

## NEGATIVE

- `last_levy_falls`, `last_levy_falls_claims`: the levy one date before the end
  is voted down, on every finite tree, in every equilibrium.
- `tight_levy_falls`: this happens in the core. The economy of `votes_tight`
  has an equilibrium from primitives in which the challenge carries at every
  such node.
- `no_claims_NEGATIVE`: a household that holds no claims gains from ending the
  levy at every node, not only near the end.
- `arrears_NEGATIVE`: a skipped levy that is owed later does not protect the
  levy, even when it comes back at more than twice the return on claims.
  Dues that may be paid late work like a loan, and a household that cannot
  borrow takes it.

## Limits

- Returns, output, later splits and later investment are taken as given by the
  voters.
- A motion is one replacement at one node. Voters do not foresee later motions.
- What happens to a motion in the middle of a long tree, under votes by people
  who add to their claims, is **OPEN**.
- `arrears_NEGATIVE` is about one household at given incomes and returns. It is
  not a statement about a whole economy with arrears.
- The tree is finite, the voting rule and the evidence standard are fixed, and
  shocks to the running costs of the institution are left out.
-/

namespace CompleteLoopAmendMotion

universe w'

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopAmend CrraGeneralSigma

/-! ## What a motion changes for a household -/

section Gain

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- The part of the levy at a node that falls on household `j`: the voted part
on its claims, the rest on its labour. -/
noncomputable def bears (k : Nd) (j : I) : ℝ :=
  xN V plain z a k j * z k 2 + V.lab j k * (1 - z k 2)

variable {V z a} in
theorem owes_eq (k : Nd) (j : I) :
    owes V z a k j = V.lam k * yN V plain z k * bears V z a k j := by
  unfold owes bears; ring

/-- Incomes when the levies become `lam'`: at each node the household saves its
part of the difference. -/
noncomputable def yMotion (lam' : Nd → ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V plain z).2 j k + (V.lam k - lam' k) * yN V plain z k * bears V z a k j

variable [Fintype Nd]

/-- **Household `j` gains from a motion at node `m`** that sets the levies `lam'`
and opens and closes financing as `kap'` says. It has a plan that keeps the
limits of the new gates, leaves everything outside the subtree of `m` as it
was, consumes a positive amount everywhere, and gives more expected utility
at the new dues than its plan in force. Returns and output are taken as
given. -/
def GainsMotion (lam' kap' : Nd → ℝ) (m : Nd) (j : I) : Prop :=
  ∃ b, Limits { frame V fun j => crraUtility (V.σ j) with κ := kap' } j b ∧
    (∀ k, ¬ Below V.tr m k → b k = a j k) ∧
    (∀ k, 0 < cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (yMotion V z a lam') j b k) ∧
    uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1 (nums V plain z).2 j (a j)
      < uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1 (yMotion V z a lam') j b

/-- **The motion carries** when a decisive coalition gains, under the voting rule
and the shares at the node. -/
def MotionCarries (lam' kap' : Nd → ℝ) (m : Nd) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl m).weights (xN V plain z a m)) (V.rl m).quota G ∧
    ∀ i ∈ G, GainsMotion V z a lam' kap' m i

variable {V z a} {lam' kap' : Nd → ℝ} {m : Nd} {j : I}

omit [Fintype Nd] in
theorem ain_first {b : Nd → ℝ} {n : Nd} (hp : V.tr.par n = none) :
    ain (frame V fun j => crraUtility (V.σ j)) j b n = V.x0 j * V.P.K0 := by
  unfold ain; rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = none from hp]; rfl

omit [Fintype Nd] in
theorem ain_next {b : Nd → ℝ} {n i : Nd} (hp : V.tr.par n = some i) :
    ain (frame V fun j => crraUtility (V.σ j)) j b n = b i := by
  unfold ain; rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = some i from hp]

/-- Shares of claims at a node are never negative. -/
theorem share_nonneg (hb : ∀ i, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ i)
      (nums V plain z).1 (nums V plain z).2 i (a i)) (hx0 : ∀ i, 0 ≤ V.x0 i) (hK0 : 0 ≤ V.P.K0)
    {n : Nd} (hK : 0 ≤ kN V plain z n) (i : I) : 0 ≤ xN V plain z a n i := by
  refine div_nonneg ?_ hK
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 i * V.P.K0
    | some m => a i m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (hx0 i) hK0
  · exact ((hb i).1 m).1

/-- **What a motion is worth at most (PROVED).** If it opens no gate that was
shut, a household that gains must save on its dues, valued at its own marginal
utility and chances. -/
theorem motion_gain_le (hσ : 1 < V.σ j) (hπ : ∀ k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j)) (hshut : ∀ k, V.kap k = 0 → kap' k = 0)
    (hg : GainsMotion V z a lam' kap' m j) :
    0 < ∑ k, mu V plain z a j k * ((V.lam k - lam' k) * yN V plain z k * bears V z a k j) := by
  obtain ⟨b, hl, -, hc, hlt⟩ := hg
  have hl' : Limits (frame V fun j => crraUtility (V.σ j)) j b := fun n =>
    ⟨(hl n).1, fun h0 => (hl n).2 (hshut n h0)⟩
  have h1 := gain_le (one_pos.trans hσ) hσ.ne' hπ hb hl' hc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  unfold mu yMotion
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

/-- **A gate that does not bind is not missed (PROVED).** If the motion shuts
gates only where the household carries out no more than the worn part of what
it brought in, raises its dues nowhere and lowers them somewhere, the
household gains. Such are households that run their claims down, and those that
hold none. -/
theorem free_gate (hσ : 1 < V.σ j) (hπ : ∀ k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j))
    (hgate : ∀ k, kap' k = 0 →
      a j k ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) k)
    (hle : ∀ k, 0 ≤ (V.lam k - lam' k) * yN V plain z k * bears V z a k j) {k0 : Nd}
    (hlt : 0 < (V.lam k0 - lam' k0) * yN V plain z k0 * bears V z a k0 j) :
    GainsMotion V z a lam' kap' m j := by
  obtain ⟨h1, h2⟩ := more_income (y' := yMotion V z a lam') (one_pos.trans hσ) hσ.ne' hπ hb.2.1
    (fun k => by unfold yMotion; linarith [hle k]) (n0 := k0) (by unfold yMotion; linarith)
  exact ⟨a j, fun k => ⟨(hb.1 k).1, hgate k⟩, fun _ _ => rfl, h1, h2⟩

end Gain

/-! ## Motions on the tree of shocks -/

section Shocks

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
  {e : St → Disturbance} {x0 : InstitutionalState} {f g : LevyRule St} {P : List St → St → ℝ}
  {T : ℕ} {D : VData I κ J} {u : ℝ} {cl : RHist P T → ℝ}

/-- **A challenge at a node**: replace the rule in force by `g` from there on. The
levies and the gates are those that the amended rule gives. -/
def ChallengeCarries [Fintype (RHist P T)] (e : St → Disturbance) (x0 : InstitutionalState)
    (f g : LevyRule St) (D : VData I κ J) (u : ℝ) (cl : RHist P T → ℝ) (z : Plan (RHist P T))
    (a : I → RHist P T → ℝ) (m : RHist P T) : Prop :=
  MotionCarries (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) z a
    (fun n => levyAt e x0 (amend f g (nodeList m.1)) (nodeList n.1) * u)
    (fun n => switchAt e x0 (amend f g (nodeList m.1)) (nodeList n.1)) m

/-- Off the subtree of the motion nothing changes. -/
theorem amend_off {h0 h : List St} (hh : ¬ h0 <:+ h) :
    stateAt e x0 (amend f g h0) h = stateAt e x0 f h ∧
      levyAt e x0 (amend f g h0) h = levyAt e x0 f h := by
  have h1 : stateAt e x0 (amend f g h0) h = stateAt e x0 f h :=
    amend_state fun s h' he hs => hh (he ▸ hs.trans (List.suffix_cons s h'))
  refine ⟨h1, ?_⟩
  unfold levyAt
  rw [h1]
  exact ite_eq_right hh

theorem noLevy_at {h0 h : List St} (hh : h0 <:+ h) : levyAt e x0 (amend f noLevy h0) h = 0 :=
  ite_eq_left hh

/-- **NEGATIVE: the levy at the last repair is voted down.** On any finite tree,
take a node one date before the end, any rule that charges nothing at the
last date, and any vote equilibrium. The levy there buys an open gate for a
date when nobody carries anything out. So everybody who owes part of it gains
when it is ended. If they are decisive, the motion carries. -/
theorem last_levy_falls [Fintype (RHist P T)] (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hδ : D.P.δ ≤ 1) (hP0 : ∀ h s, 0 ≤ P h s) {z : Plan (RHist P T)} {a : I → RHist P T → ℝ}
    (hv : VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl)
      plain z a) {m : RHist P T} (hm : (nodeList m.1).length + 1 = T)
    (hlev : 0 < (levyAt e x0 f (nodeList m.1) : ℝ) * u)
    (hY : 0 < yN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl)
      plain z m) {G : Finset I}
    (hG : VotingPower.Decisive (D.rule.weights (xN (voteOn (reachTree P T) (fun n => nodeList n.1)
      e x0 (lastFree T f) P D u cl) plain z a m)) D.rule.quota G)
    (hpay : ∀ i ∈ G, 0 < bears (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f)
      P D u cl) z a m i) :
    ChallengeCarries e x0 (lastFree T f) noLevy D u cl z a m := by
  classical
  set V := voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl with hV
  have hπ : ∀ (j : I) (n : RHist P T), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (hβ j) _) ((histProb_pos_iff hP0 _).2 n.2)
  have hlast : ∀ n : RHist P T, nodeList m.1 <:+ nodeList n.1 → n = m ∨ (nodeList n.1).length = T :=
    fun n hs => by
      have h1 := hs.length_le
      have h2 := len_le n
      by_cases h3 : (nodeList n.1).length = T
      · exact .inr h3
      · exact .inl (Subtype.ext (nodeList_injective (hs.eq_of_length (by omega)).symm))
  have hdiff : ∀ n : RHist P T, V.lam n
      - levyAt e x0 (amend (lastFree T f) noLevy (nodeList m.1)) (nodeList n.1) * u
      = if n = m then (levyAt e x0 f (nodeList m.1) : ℝ) * u else 0 := fun n => by
    show (levyAt e x0 (lastFree T f) (nodeList n.1) : ℝ) * u - _ = _
    by_cases hs : nodeList m.1 <:+ nodeList n.1
    · rw [noLevy_at hs]
      rcases hlast n hs with rfl | hT
      · rw [ite_eq_left rfl, levy_lastFree (by omega)]; simp
      · rw [levy_last hT, ite_eq_right (fun h => by rw [h] at hT; omega)]; simp
    · have hne : n ≠ m := fun h => hs (by rw [h])
      rw [(amend_off hs).2, sub_self, ite_eq_right hne]
  refine ⟨G, hG, fun i hi => ?_⟩
  refine free_gate (hσ i) (hπ i) (hv.best i) (fun n h0 => ?_) (fun n => ?_) (k0 := m) ?_
  · by_cases hs : nodeList m.1 <:+ nodeList n.1
    · rcases hlast n hs with rfl | hT
      · refine ((hv.best i).1 n).2 ?_
        show switchAt e x0 (lastFree T f) (nodeList n.1) = 0
        unfold switchAt at h0 ⊢
        rwa [amend_state_self] at h0
      · have h1 : a i n = 0 := last_carries_none (one_pos.trans (hσ i)) (hσ i).ne' (hπ i)
          (hv.best i) fun k hk => by
            have h2 := (reachTree P T).rank_par k n hk
            have h3 : (nodeList k.1).length = (nodeList n.1).length + 1 := by
              rw [nodeList_length, nodeList_length]; exact h2
            have := len_le k
            omega
        rw [h1]
        refine mul_nonneg (sub_nonneg.2 hδ) ?_
        rcases hp : (reachTree P T).par n with _ | i'
        · rw [reach_follows.root n hp, List.length_nil] at hT; omega
        · unfold ain
          rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = some i' from hp]
          exact ((hv.best i).1 i').1
    · refine ((hv.best i).1 n).2 ?_
      show switchAt e x0 (lastFree T f) (nodeList n.1) = 0
      unfold switchAt at h0 ⊢
      rwa [(amend_off hs).1] at h0
  · rw [hdiff]
    split_ifs with hn
    · subst hn; exact (mul_pos (mul_pos hlev hY) (hpay i hi)).le
    · simp
  · rw [hdiff, ite_eq_left rfl]
    exact mul_pos (mul_pos hlev hY) (hpay i hi)

/-- Under votes by claims those who owe part of the levy are always decisive. -/
theorem payers_decide {Nd : Type*} {V : VTree Nd I κ J} {z : Plan Nd}
    {a : I → Nd → ℝ} {n : Nd}
    (hr : V.rl n = VotingRulesOnMenu.majorityRule) (hℓ : ∀ j, 0 < V.lab j n) (hx0 : ∀ j, 0 ≤ xN V plain z a n j) (hx : ∑ j, xN V plain z a n j = 1)
    (hτ : 0 ≤ z n 2 ∧ z n 2 ≤ 1) :
    ∃ G, VotingPower.Decisive ((V.rl n).weights (xN V plain z a n)) (V.rl n).quota G ∧
      ∀ i ∈ G, 0 < bears V z a n i := by
  classical
  refine ⟨univ.filter fun i => 0 < bears V z a n i, ?_, fun i hi => (mem_filter.1 hi).2⟩
  have h1 : ∀ i, ¬ 0 < bears V z a n i → xN V plain z a n i = 0 := fun i hi => by
    unfold bears at hi
    have h2 := mul_nonneg (hx0 i) hτ.1
    have h3 := mul_nonneg (hℓ i).le (sub_nonneg.2 hτ.2)
    have h4 : V.lab i n * (1 - z n 2) = 0 := by linarith
    have h5 : z n 2 = 1 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h (hℓ i).ne'
      · linarith
    rw [h5] at hi
    linarith [hx0 i]
  rw [hr]
  unfold VotingPower.Decisive VotingPower.weight
  show 1 / 2 * ∑ i, xN V plain z a n i < ∑ i ∈ _, xN V plain z a n i
  rw [sum_filter_of_ne fun i _ hne => by by_contra h; exact hne (h1 i h), hx]
  norm_num

/-- **Under votes by claims every levy at the last repair falls (PROVED).** This
holds in every vote equilibrium in which the economy's links hold at the
node. Nothing is asked of the split or of who holds the claims. -/
theorem last_levy_falls_claims [Fintype (RHist P T)] (hr : D.rule = VotingRulesOnMenu.majorityRule)
    (hP : MktReg D.prod) (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j) (hδ : D.P.δ ≤ 1)
    (hℓ : ∀ j, 0 < D.ℓ j) (hK0 : 0 < D.P.K0) (hx0 : ∀ j, 0 ≤ D.x0 j) (hτ : 0 ≤ D.tlo ∧ D.thi ≤ 1)
    (hP0 : ∀ h s, 0 ≤ P h s) {z : Plan (RHist P T)} {a : I → RHist P T → ℝ}
    (hv : VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl)
      plain z a) {m : RHist P T}
    (h : VoteAt (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl) z a m)
    (hm : (nodeList m.1).length + 1 = T) (hlev : 0 < (levyAt e x0 f (nodeList m.1) : ℝ) * u) :
    ChallengeCarries e x0 (lastFree T f) noLevy D u cl z a m := by
  have hx : ∑ j, xN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T f) P D u cl)
      plain z a m j = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self h.owned.1.ne']
  have hx' := share_nonneg (n := m) hv.best hx0 hK0.le h.owned.1.le
  obtain ⟨G, hG, hpay⟩ := payers_decide (V := voteOn (reachTree P T) (fun n => nodeList n.1) e x0
    (lastFree T f) P D u cl) hr hℓ hx' hx
    ⟨hτ.1.trans (hv.split_mem m).1, (hv.split_mem m).2.trans hτ.2⟩
  exact last_levy_falls hσ hβ hδ hP0 hv hm hlev (hP.Y_pos h.room h.owned.1) hG hpay

end Shocks

/-! ## The levy of the core falls at the last repair, on every tree -/

section Core

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **NEGATIVE: in the core itself, voters who look only at their own dues end
the levy (PROVED).** From primitives, on every finite tree of shocks with a
next date, the economy of `votes_tight` has an equilibrium with every use of
output named. With votes by claims, at every node one date before the end the
challenge to the levy carries in it. -/
theorem tight_levy_falls [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hr : D.rule = VotingRulesOnMenu.majorityRule) (hu : 0 < u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 → 0 < adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, TightVotes e x0 P T D u c z a ∧
          ∀ m : RHist P T, (nodeList m.1).length + 1 = T →
            ChallengeCarries e x0 (lastFree T (tightRule x0)) noLevy D u (fun _ => c) z a m := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_tight.{w'} b hu.le
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 P T _ _ hx0 hb hA hs hP0 hP1 hl => ?_⟩
  obtain ⟨z, a, e1, -⟩ := h St e x0 P T hx0 hb hs hP0 hP1 hl
  refine ⟨z, a, e1, fun m hm => ?_⟩
  refine last_levy_falls_claims hr b.mreg b.σ_gt_one b.reg.β_pos b.reg.δ_le_one hℓ
    b.reg.K0_pos b.x0_nonneg ⟨b.tlo_nonneg, b.thi_le_one⟩ hP0 e1.eq (e1.chain m).1 hm
    (mul_pos (Nat.cast_pos.2 ?_) hu)
  unfold levyAt tightRule raiseRule
  split_ifs <;> omega

end Core

/-! ## Who is not held by the gate -/

section Protect

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {T : ℕ} {D : VData I κ J} {u : ℝ} {cl : RHist P T → ℝ}

/-- **NEGATIVE: a household without claims gains from ending the levy at every
date (PROVED).** This is not only a last-date effect. The levy keeps financing
open, and a household that never carries claims has no use for that as long as
it looks only at its own dues. So the shut gate protects the levy only among
those who add to their claims. -/
theorem no_claims_NEGATIVE [Fintype (RHist P T)] (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hδ : D.P.δ ≤ 1) (hP0 : ∀ h s, 0 ≤ P h s) (hu : 0 ≤ u) {z : Plan (RHist P T)}
    {a : I → RHist P T → ℝ}
    (hv : VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) plain z a)
    (hY : ∀ n, 0 < yN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) plain z n)
    {j : I} (hx : 0 ≤ D.x0 j * D.P.K0) (h0 : a j = 0)
    (hB : ∀ n, 0 ≤ bears (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) z a n j)
    {m : RHist P T} (hlev : 0 < (levyAt e x0 f (nodeList m.1) : ℝ) * u)
    (hpay : 0 < bears (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) z a m j) :
    GainsMotion (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl) z a
      (fun n => levyAt e x0 (amend f noLevy (nodeList m.1)) (nodeList n.1) * u)
      (fun n => switchAt e x0 (amend f noLevy (nodeList m.1)) (nodeList n.1)) m j := by
  set V := voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u cl with hV
  have hle : ∀ n : RHist P T, 0 ≤ V.lam n
      - levyAt e x0 (amend f noLevy (nodeList m.1)) (nodeList n.1) * u := fun n => by
    by_cases hs : nodeList m.1 <:+ nodeList n.1
    · rw [noLevy_at hs, Nat.cast_zero, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hu
    · rw [(amend_off hs).2]; exact (sub_self _).ge
  refine free_gate (hσ j) (fun n => mul_pos (pow_pos (hβ j) _) ((histProb_pos_iff hP0 _).2 n.2))
    (hv.best j) (fun n _ => ?_) (fun n => mul_nonneg (mul_nonneg (hle n) (hY n).le) (hB n))
    (k0 := m) ?_
  · rw [h0]
    refine mul_nonneg (sub_nonneg.2 hδ) ?_
    rcases hp : V.tr.par n with _ | i
    · rw [ain_first hp]; exact hx
    · rw [ain_next hp]; exact le_rfl
  · rw [noLevy_at (List.suffix_refl _), Nat.cast_zero, zero_mul, sub_zero]
    exact mul_pos (mul_pos hlev (hY m)) hpay

/-- **NEGATIVE: arrears do not protect the levy, even with a charge on top.** Let
a household that skips its levy owe it at the next date times `ρ`. The
household of `wealth_ranking_NEGATIVE` holds no claims and would like to
borrow. It earns 1 now and 2 next, and the return on claims is 1. A levy of
one half falls on it now. Skipping it and paying later is better than its
best plan for every `ρ` below 16/7. So a debt of dues works like a loan, and
those who cannot borrow take it. -/
theorem arrears_NEGATIVE :
    BestN lone 2 (fun _ => 1) (fun _ => ![1, 2]) () 0 ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 16 / 7 →
      ∃ b, Limits lone () b ∧
        (∀ n, 0 < cN lone (fun _ => 1) (fun _ => ![1 + 1 / 2, 2 - ρ * (1 / 2)]) () b n) ∧
        uN lone 2 (fun _ => 1) (fun _ => ![1, 2]) () 0
          < uN lone 2 (fun _ => 1) (fun _ => ![1 + 1 / 2, 2 - ρ * (1 / 2)]) () b := by
  refine ⟨wealth_ranking_NEGATIVE.1, fun ρ h0 h1 => ⟨0, wealth_ranking_NEGATIVE.1.1, ?_, ?_⟩⟩
  · intro n; fin_cases n
    · show (0 : ℝ) < 1 * 0 + (1 + 1 / 2) - 0; norm_num
    · show (0 : ℝ) < 1 * 0 + (2 - ρ * (1 / 2)) - 0; linarith
  · rw [(lone_u wealth_ranking_NEGATIVE.1.2.1).1, (lone_u (y := fun _ =>
      ![1 + 1 / 2, 2 - ρ * (1 / 2)]) (b := 0) (fun n => by
        fin_cases n
        · show (0 : ℝ) < 1 * 0 + (1 + 1 / 2) - 0; norm_num
        · show (0 : ℝ) < 1 * 0 + (2 - ρ * (1 / 2)) - 0; linarith)).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    have h2 : 1 / (0 + (2 - ρ * (1 / 2)) - 0) < 7 / 6 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    norm_num at h2 ⊢
    linarith

end Protect

/-! ## Two dates: which rules stand -/

section TwoDates

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
  {e : St → Disturbance} {x0 : InstitutionalState} {f g : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u : ℝ} {cl : RHist P 1 → ℝ}

/-- **With two dates a rule that charges nothing stands (PROVED).** No challenge
by any other rule carries. It can only raise dues, and an open gate at the
last date is of no use. -/
theorem no_levy_stands [Fintype (RHist P 1)] (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hδ : D.P.δ ≤ 1) (hP : MktReg D.prod) (hℓ : ∀ j, 0 < D.ℓ j) (hK0 : 0 < D.P.K0)
    (hx : ∀ j, 0 ≤ D.x0 j) (hτ : 0 ≤ D.tlo ∧ D.thi ≤ 1) (hu : 0 ≤ u)
    (hq : 1 / 2 ≤ D.rule.quota) (hx0 : InstitutionalViability x0) (hP0 : ∀ h s, 0 ≤ P h s)
    {z : Plan (RHist P 1)} {a : I → RHist P 1 → ℝ}
    (hv : VoteEq (voteOn (reachTree P 1) (fun n => nodeList n.1) e x0 (lastFree 1 f) P D u cl)
      plain z a)
    (hch : ∀ n, VoteAt (voteOn (reachTree P 1) (fun n => nodeList n.1) e x0 (lastFree 1 f) P D u cl)
      z a n) {m : RHist P 1} (hm : nodeList m.1 = []) (hlev : levyAt e x0 f [] = 0) :
    ¬ ChallengeCarries e x0 (lastFree 1 f) g D u cl z a m := by
  classical
  rintro ⟨G, hG, hg⟩
  set V := voteOn (reachTree P 1) (fun n => nodeList n.1) e x0 (lastFree 1 f) P D u cl with hV
  have hπ : ∀ (j : I) (n : RHist P 1), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (hβ j) _) ((histProb_pos_iff hP0 _).2 n.2)
  have hs : ∀ n i, 0 ≤ xN V plain z a n i := fun n =>
    share_nonneg hv.best hx hK0.le (hch n).owned.1.le
  obtain ⟨i, hi⟩ := decisive_nonempty hq (hs m) hG
  obtain ⟨b, hl, -, hc, hlt⟩ := hg i hi
  have hkids : ∀ k : RHist P 1, k ≠ m → (reachTree P 1).par k = some m ∧
      (nodeList k.1).length = 1 := fun k hk => by
    have h1 := len_le k
    rcases hk' : nodeList k.1 with _ | ⟨s, t⟩
    · exact absurd (Subtype.ext (nodeList_injective (hk'.trans hm.symm))) hk
    · rw [hk'] at h1
      have h2 : t = [] := List.length_eq_zero_iff.1 (by simpa using h1)
      subst h2
      exact ⟨par_of_cons (s := s) (by rw [hk', hm]), rfl⟩
  have hroot : (reachTree P 1).par m = none := by
    rcases hp : (reachTree P 1).par m with _ | i'
    · rfl
    · obtain ⟨s, hs'⟩ := reach_follows.step m i' hp
      rw [hm] at hs'
      exact absurd hs' (by simp)
  have hlam : ∀ k, V.lam k = 0 := fun k => by
    show (levyAt e x0 (lastFree 1 f) (nodeList k.1) : ℝ) * u = 0
    by_cases hk : k = m
    · rw [hk, hm, levy_lastFree (by simp), hlev]; simp
    · rw [levy_last (hkids k hk).2]; simp
  -- carrying nothing out of the last date is better still
  set b' : RHist P 1 → ℝ := fun k => if k = m then b m else 0 with hb'
  have hbm : 0 ≤ b m := (hl m).1
  have ha : ∀ k, ain (frame V fun j => crraUtility (V.σ j)) i b' k
      = ain (frame V fun j => crraUtility (V.σ j)) i b k := fun k => by
    by_cases hk : k = m
    · rw [hk, ain_first hroot, ain_first hroot]
    · rw [ain_next (hkids k hk).1, ain_next (hkids k hk).1]
      exact ite_eq_left rfl
  have hle : ∀ k, b' k ≤ b k := fun k => by
    show (if k = m then b m else 0) ≤ b k
    split_ifs with hk
    · rw [hk]
    · exact (hl k).1
  have hcle : ∀ k, cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (yMotion V z a
        (fun n => levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u)) i b k
      ≤ cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (yMotion V z a
        (fun n => levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u)) i b' k :=
    fun k => by unfold cN; rw [ha]; linarith [hle k]
  have hL : Limits (frame V fun j => crraUtility (V.σ j)) i b' := fun k => by
    by_cases hk : k = m
    · refine ⟨by rw [hk]; exact hbm.trans (ite_eq_left rfl).ge, fun h0 => absurd h0 ?_⟩
      show switchAt e x0 (lastFree 1 f) (nodeList k.1) ≠ 0
      rw [hk, hm]
      unfold switchAt
      rw [ite_eq_left (viable_open hx0 : FinancingOpen (stateAt e x0 (lastFree 1 f) []))]
      exact one_ne_zero
    · have h1 : b' k = 0 := ite_eq_right hk
      rw [h1]
      refine ⟨le_rfl, fun _ => mul_nonneg (sub_nonneg.2 hδ) ?_⟩
      rw [ha, ain_next (hkids k hk).1]
      exact hbm
  have h1 := gain_le (one_pos.trans (hσ i)) (hσ i).ne' (hπ i) (hv.best i) hL
    fun k => (hc k).trans_le (hcle k)
  have h2 : uN (frame V fun j => crraUtility (V.σ j)) (V.σ i) (nums V plain z).1 (yMotion V z a
        (fun n => levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u)) i b
      ≤ uN (frame V fun j => crraUtility (V.σ j)) (V.σ i) (nums V plain z).1 (yMotion V z a
        (fun n => levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u)) i b' :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (CompleteLoopTreeRange.crra_mono (one_pos.trans (hσ i)) (hσ i).ne' (hc k) (hcle k)) (hπ i k).le
  have h3 : ∑ k, V.P.β i ^ V.tr.rank k * V.pr k
      * (cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 i (a i) k
        ^ (-V.σ i) * (yMotion V z a (fun n =>
          levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u) i k
          - (nums V plain z).2 i k)) ≤ 0 := by
    refine sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hπ i k).le
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ((hv.best i).2.1 k).le _) ?_)
    have hY : 0 < yN V plain z k := hP.Y_pos (hch k).room (hch k).owned.1
    have hB : 0 ≤ bears V z a k i := by
      have := hv.split_mem k
      exact add_nonneg (mul_nonneg (hs k i) (hτ.1.trans this.1))
        (mul_nonneg (hℓ i).le (sub_nonneg.2 (this.2.trans hτ.2)))
    unfold yMotion
    rw [hlam k]
    have h4 : 0 ≤ (levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList k.1) : ℝ) * u :=
      mul_nonneg (Nat.cast_nonneg _) hu
    have h5 := mul_nonneg (mul_nonneg h4 hY.le) hB
    linarith
  have h4 : ∑ k, (frame V fun j => crraUtility (V.σ j)).π i k
      * (cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 i (a i) k
        ^ (-V.σ i) * (yMotion V z a (fun n =>
          levyAt e x0 (amend (lastFree 1 f) g (nodeList m.1)) (nodeList n.1) * u) i k
          - (nums V plain z).2 i k)) ≤ 0 := h3
  have h5 := h1.trans h4
  exact absurd (hlt.trans_le h2) (not_lt.2 (sub_nonpos.1 h5))

end TwoDates

end CompleteLoopAmendMotion

#print axioms CompleteLoopAmendMotion.owes_eq
#print axioms CompleteLoopAmendMotion.ain_first
#print axioms CompleteLoopAmendMotion.ain_next
#print axioms CompleteLoopAmendMotion.share_nonneg
#print axioms CompleteLoopAmendMotion.motion_gain_le
#print axioms CompleteLoopAmendMotion.free_gate
#print axioms CompleteLoopAmendMotion.amend_off
#print axioms CompleteLoopAmendMotion.noLevy_at
#print axioms CompleteLoopAmendMotion.last_levy_falls
#print axioms CompleteLoopAmendMotion.payers_decide
#print axioms CompleteLoopAmendMotion.last_levy_falls_claims
#print axioms CompleteLoopAmendMotion.tight_levy_falls
#print axioms CompleteLoopAmendMotion.no_claims_NEGATIVE
#print axioms CompleteLoopAmendMotion.arrears_NEGATIVE
#print axioms CompleteLoopAmendMotion.no_levy_stands
