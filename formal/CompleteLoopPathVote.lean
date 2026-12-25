/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtToOwnership
import CompleteLoopRulePath
import CompleteLoopGroupExit

/-!
# A vote on the way out of debt

`CompleteLoopDebtToOwnership.path_loop` gives a path from old loans to ownership for any pledged parts of claims and any last date of payment. Which path
is taken was given there. Here people vote on it, once, before the first date.

## PROVED

- `path_votes`: take a finite list of `p` paths. They differ in the claims that are pledged and in the date up to which wages are paid. Each
  household counts what its whole endless future is worth on each path, with the prices that path brings. Every such worth is a finite number. With a quota of at
  least `1 - 1 / p`, some path is beaten by no other. For two paths one half is enough.
- `path_votes_exist`: every path on the list has an outcome, so the vote is about something.
- `new_start`: take any node after the last payment and any shock that comes next. The economy that starts there with its own first date, from the capital, the capacity and the claims
  that the path left, is an economy of the core, and it has a vote equilibrium with no last date. So the path does reach a start from which the core's loop goes on for ever.
- `path_vote_witness`: yearly numbers and real shocks. A worker owes more than the whole first capital. The choice is between payments up to date 10 and up to date 30.

## NEGATIVE

- `one_lender_NEGATIVE`: when votes go by claims and one lender holds more than the quota, that lender alone decides. A path that gives it more beats one that is better for
  everybody else. So a path that stands need not be good for debtors.
- `CompleteLoopMissedPayments.full_payment_NEGATIVE`: to pay loans that are large enough in full is not a path at all, so it can't be on the list.

## Limits

- The list is given, and so is the way to pick the parts of wages on each path.
- Votes are counted at the shares before claims are handed over. The vote is held once and the path is kept.
- To stand is not to be agreed on by all. Whether some path is better for every lender and every debtor than some other is OPEN.
- `new_start` gives an equilibrium of the new economy. That it is the one that the path itself goes on with is not claimed: there may be more than one.
- The limits of `CompleteLoopDebtToOwnership` and `CompleteLoopRulePath` hold.
-/

namespace CompleteLoopPathVote

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopVoteTreeJoin
open CompleteLoopDebtOverhang (shared shared_base)
open CompleteLoopMissedPayments CompleteLoopDebtToOwnership
open CompleteLoopConstitution (BeatsBy some_stands)
open CompleteLoopRulePath (IsWorth worth_exists)
open CompleteLoopGroupExit (goesOn left exit_again)
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open VotingRulesOnMenu (VotingRule)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} {face : I → I → ℝ}

/-- **On a path every household has a worth (PROVED).** -/
theorem path_worth [Nonempty I] {g : I → ℝ} {T : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i < 1) {pay c : I → ℝ} {W' : VInf S I κ J} {cT : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (h : OnPath W face g T k pay c W' cT z a) (hz : Floors cT z) : ∃ v, IsWorth W' cT z a v := by
  obtain ⟨-, -, -, -, x1, x2, x3⟩ := who_bears hf h0 h1 b.x0_nonneg b.reg.K0_pos h.settles b.x0_sum
  have hb : VoteBase (shared W (after face W.x0 W.P.K0 pay)).toVData lbar :=
    shared_base b x2 x1 fun j => (b.able j).imp_right (x3 j)
  obtain ⟨e1, e2, e3, e4⟩ := h.same
  have hb' : VoteBase W'.toVData lbar := by rw [e1]; exact hb
  have hok : InfOK W' lbar k := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2]; exact ho.lam_nonneg
    · rw [e2]; exact ho.lam_le
    · rw [e3]; exact ho.open_or
    · rw [e3]; exact ho.rows
    · rw [e4]; exact ho.pr_pos
    · rw [e4]; exact ho.pr_root
    · rw [e4]; exact ho.pr_sum
  have hj' : ∀ j, 0 < W'.ℓ j ∨ W'.P.β j * (1 - W'.P.δ) ^ (1 - W'.σ j) < 1 := by rw [e1]; exact hj
  obtain ⟨hc, ⟨m0, hm, hB⟩, hC⟩ := hz
  exact worth_exists hb' hok hj' h.votes h.nodes hc hm hB hC

/-- **Every path on the list can be taken (PROVED).** -/
theorem path_votes_exist [DecidableEq S] [Nonempty S] [Nonempty I] {Q : Type*} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hf : ∀ i j, 0 ≤ face i j) {g : Q → I → ℝ}
    (h0 : ∀ q i, 0 ≤ g q i) (h1 : ∀ q i, g q i < 1) (T : Q → ℕ) (q : Q) :
    ∃ pay c W' cT z a, OnPath W face (g q) (T q) k pay c W' cT z a ∧ Floors cT z :=
  path_loop b ho hj hf (h0 q) (h1 q) (T q)

/-- **Some path stands (PROVED).** There are `p` paths `q`, each with its pledged parts `g q` and its last date `T q`, and the first vote has a quota of at least
`1 - 1 / p`. For a long list that is close to unanimity. Pick any outcome on each path. Every worth is a finite number, and some path
is beaten by no other. Votes are counted at the shares before claims are handed over. -/
theorem path_votes [Nonempty I] {Q : Type*} [Fintype Q] [Nonempty Q] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hf : ∀ i j, 0 ≤ face i j) {g : Q → I → ℝ}
    (h0 : ∀ q i, 0 ≤ g q i) (h1 : ∀ q i, g q i < 1) {T : Q → ℕ} {R : VotingRule I}
    (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) {pay c : Q → I → ℝ} {W' : Q → VInf S I κ J} {cT : Q → ℝ}
    {z : Q → Plan (IHist S)} {a : Q → I → IHist S → ℝ}
    (h : ∀ q, OnPath W face (g q) (T q) k (pay q) (c q) (W' q) (cT q) (z q) (a q) ∧ Floors (cT q) (z q)) :
    ∃ v : Q → I → ℝ, (∀ q, IsWorth (W' q) (cT q) (z q) (a q) (v q)) ∧ ∃ q, ∀ q', ¬ BeatsBy R W.x0 v q' q := by
  choose v hv using fun q => path_worth b ho hj hf (h0 q) (h1 q) (h q).1 (h q).2
  exact ⟨v, hv, some_stands b.x0_nonneg (R := fun _ => R) (fun _ _ => rfl) (fun _ => hR) v⟩

/-- **The path ends at a start of the core (PROVED).** Take a path, a node `m` at date `T + k` or later, and any shock `s` that comes next. The economy that starts at that next node, from the capital, the capacity and the
claims that the path carried out of `m`, meets the conditions of the core. It has a vote equilibrium with no last date. -/
theorem new_start [DecidableEq S] [Nonempty S] [Nonempty I] {g : I → ℝ} {T : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {pay c : I → ℝ} {W' : VInf S I κ J} {cT : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : OnPath W face g T k pay c W' cT z a) (hz : Floors cT z) {m : IHist S} (hm : T + k ≤ m.1) (s : S) :
    left a ∅ m = z m 0 ∧ VoteBase (goesOn W z a ∅ m s).toVData lbar ∧ InfOK (goesOn W z a ∅ m s) lbar k ∧
      ∃ c1 z1 a1, 0 < c1 ∧ (goesOn W z a ∅ m s).VoteEq c1 z1 a1 := by
  have hl : left a ∅ m = z m 0 := by unfold left; rw [sdiff_empty]; exact (h.votes.clear m).symm
  obtain ⟨hc, ⟨m0, hm0, hB⟩, hC⟩ := hz
  have hO : ∀ j ∉ (∅ : Finset I), 0 < W.ℓ j ∨ 0 < a j m := fun j _ => by
    rcases (b.ℓ_nonneg j).lt_or_eq with h1 | h1
    · exact Or.inl h1
    right
    have h2 := h.votes.pos j (ich m s)
    have h3 := (h.votes.limits j (ich m s)).1
    have h4 : W'.y cT z j (ich m s) = 0 := by
      have e := (h.ended (ich m s) (Nat.lt_succ_of_le hm)).2.1 j
      show W'.lab j (ich m s) * _ = 0
      rw [e, ← h1, zero_mul]
    have h5 : (W'.house cT).tr.par (ich m s) = some m := ipar_ich m s
    unfold cN ain at h2
    rw [h4, h5] at h2
    refine (h.votes.limits j m).1.lt_of_ne fun h6 => ?_
    have h7 : a j m = 0 := h6.symm
    simp only [h7, mul_zero] at h2
    linarith
  obtain ⟨b1, ho1⟩ := exit_again b ho (z := z) (a := a) (fun j => (h.votes.limits j m).1) (hc.trans_le (hC m)) (G := ∅)
    (fun j hj' => absurd hj' (notMem_empty j)) hO (by rw [hl]; exact hm0.trans_le (hB m)) s
  obtain ⟨-, -, c1, -, z1, a1, -, h2, hv, -⟩ := vote_equilibrium_no_last_date (W := goesOn W z a ∅ m s) b1 ho1 hj
  exact ⟨hl, b1, ho1, c1, z1, a1, h2, hv⟩

omit [Fintype κ] [Fintype J] [Fintype S] in
/-- **NEGATIVE: one lender decides (PROVED).** Votes go by claims, one half is needed, and the shares `x` add up to one. The lender `j` holds more than one half. Then an option
that gives `j` more beats any other, whatever everybody else would lose. -/
theorem one_lender_NEGATIVE {Q : Type*} {x : I → ℝ} (hx : ∑ i, x i = 1) {j : I} (hj : 1 / 2 < x j) {v : Q → I → ℝ} {q q' : Q}
    (h : v q j < v q' j) : BeatsBy VotingRulesOnMenu.majorityRule x v q' q := by
  refine ⟨{j}, ?_, fun i hi => by rw [mem_singleton.1 hi]; exact h⟩
  show 1 / 2 * ∑ i, x i < ∑ i ∈ {j}, x i
  rw [hx, sum_singleton, mul_one]; exact hj

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopLongShare CompleteLoopLongShareRisk

/-- Payments out of wages up to date 10, or up to date 30. -/
def lastDate (q : Fin 2) : ℕ := if q = 0 then 10 else 30

/-- **Witness (PROVED).** Yearly numbers and real shocks. The worker owes twenty times the first capital to the second owner and pledges nine tenths of its claims. Both paths can be
taken. Whichever outcomes are picked, one of the two is not beaten by the other when votes go by claims and one half is
needed. On both paths the worker misses more than the whole first capital and pays a part of its wages. -/
theorem path_vote_witness :
    let F := workersLoan (20 * debtorW.P.K0)
    (∀ q, ∃ pay c W' cT z a, OnPath debtorW F (fun _ => 9 / 10) (lastDate q) 1 pay c W' cT z a ∧ Floors cT z) ∧
    ∀ (pay c : Fin 2 → Fin 4 → ℝ) (W' : Fin 2 → VInf Bool (Fin 4) (Fin 1) (Fin 1)) (cT : Fin 2 → ℝ)
      (z : Fin 2 → Plan (IHist Bool)) (a : Fin 2 → Fin 4 → IHist Bool → ℝ),
      (∀ q, OnPath debtorW F (fun _ => 9 / 10) (lastDate q) 1 (pay q) (c q) (W' q) (cT q) (z q) (a q) ∧ Floors (cT q) (z q)) →
      (∀ q, debtorW.P.K0 < missed F (pay q) 0 ∧ 0 < c q 0) ∧
      ∃ v : Fin 2 → Fin 4 → ℝ, (∀ q, IsWorth (W' q) (cT q) (z q) (a q) (v q)) ∧
        ∃ q, ∀ q', ¬ BeatsBy VotingRulesOnMenu.majorityRule debtorW.x0 v q' q := by
  intro F
  have hK : 0 < debtorW.P.K0 := debtorW_base.reg.K0_pos
  have hf : ∀ i j, 0 ≤ F i j := fun i j => by
    show 0 ≤ workersLoan _ i j
    unfold workersLoan; split_ifs; exacts [by linarith, le_rfl]
  have hj : ∀ j, 0 < debtorW.ℓ j ∨ debtorW.P.β j * (1 - debtorW.P.δ) ^ (1 - debtorW.σ j) < 1 := four_means
  refine ⟨fun q => path_votes_exist (Q := Fin 2) (g := fun _ _ => 9 / 10) debtorW_base debtorW_ok hj hf (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) lastDate q, fun pay c W' cT z a h => ⟨fun q => ?_, ?_⟩⟩
  · have d0 : due F 0 = 20 * debtorW.P.K0 := by simp [due, workersLoan, F]
    have r0 : received F (pay q) 0 = 0 := by simp [received, part, workersLoan, F]
    have p0 : pay q 0 ≤ 9 / 10 * (3 / 10 * debtorW.P.K0 + 0) := by
      have := (h q).1.settles 0
      rw [this, r0]; exact min_le_right _ _
    have hm : debtorW.P.K0 < missed F (pay q) 0 := by unfold missed; rw [d0]; linarith
    exact ⟨hm, ((h q).1.parts 0).2.2.2 (hK.trans hm)⟩
  · exact path_votes debtorW_base debtorW_ok hj hf (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (R := VotingRulesOnMenu.majorityRule) (by rw [Fintype.card_fin]; show _ ≤ (1 / 2 : ℝ); norm_num) h

end Witness

end CompleteLoopPathVote

#print axioms CompleteLoopPathVote.path_worth
#print axioms CompleteLoopPathVote.path_votes_exist
#print axioms CompleteLoopPathVote.path_votes
#print axioms CompleteLoopPathVote.new_start
#print axioms CompleteLoopPathVote.one_lender_NEGATIVE
#print axioms CompleteLoopPathVote.path_vote_witness
