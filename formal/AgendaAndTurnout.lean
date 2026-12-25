/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstitutionalChoiceAggregation1874

/-!
# Who sets the order, who votes, and who tells the truth

Stage 1874 adds up rankings and shows a majority cycle. Stages 1993 and 2030 count items
on an agenda and people in a vote. All three leave open what the order of votes does,
what absent voters do, and whether voters gain by a false ranking. This file treats
the three, within the limits below.

`MedianStrategyProof` has the good case: with choices on a line and one peak each, no
one gains by a false report. The cases here have no such line.

## Results

- `last_wins` (**PROVED**): votes are taken two at a time, and the winner meets the next
  proposal. When each proposal beats the one before it, the last one wins. So in a
  majority cycle, whoever sets the order can bring any proposal of the cycle through.
- `top_wins` (**PROVED**): a proposal that beats every other one wins under every order.
  So the power over the order lives only where there is no such proposal.
- `turnout_iff` (**PROVED**): the result among those who voted stands, whatever the absent
  would have said, exactly when the winning side is more than half of everyone.

## Witness and NEGATIVE

- `order_witness`: the cycle of Stage 1874, with three orders and three winners.
- `false_ranking_NEGATIVE`: under the count of Stage 1874 a voter gets a better result
  with a false ranking than with the true one.
- `low_turnout_NEGATIVE`: three to two among five of eleven voters, and the absent could
  turn it.

## Limits

- Votes two at a time are cast as people prefer at that vote. Looking ahead along the
  order is not treated.
- That every fair way of adding up rankings has some such fault is the theorem of
  Gibbard and Satterthwaite. It is not proved here.
-/

namespace AgendaAndTurnout

open InstitutionalAccessControl

variable {P : Type*}

/-- The proposal standing after votes two at a time: `beats c d` says that `c` beats `d`,
and the standing proposal meets the next one on the list. -/
def standing (beats : P → P → Bool) (first : P) (rest : List P) : P :=
  rest.foldl (fun w c => if beats c w then c else w) first

/-- **The last one wins (PROVED).** -/
theorem last_wins (beats : P → P → Bool) (first : P) (rest : List P)
    (h : List.IsChain (fun d c => beats c d = true) (first :: rest)) :
    standing beats first rest = (first :: rest).getLast (List.cons_ne_nil _ _) := by
  induction rest generalizing first with
  | nil => rfl
  | cons c rest ih =>
    rw [List.isChain_cons_cons] at h
    have := ih c h.2
    simp only [standing, List.foldl_cons, h.1, ite_true] at this ⊢
    rw [this, List.getLast_cons_cons]

/-- **One that beats all the others wins (PROVED).** Whatever the order. -/
theorem top_wins (beats : P → P → Bool) {x : P} (first : P) (rest : List P)
    (hx : x ∈ first :: rest) (h1 : ∀ c ∈ first :: rest, c ≠ x → beats x c = true)
    (h2 : ∀ c, beats c x = false) : standing beats first rest = x := by
  classical
  have stay : ∀ rest : List P, standing beats x rest = x := by
    intro rest
    induction rest with
    | nil => rfl
    | cons c rest ih => simpa [standing, h2] using ih
  induction rest generalizing first with
  | nil => simp at hx; exact hx.symm
  | cons c rest ih =>
    by_cases hf : first = x
    · subst hf; exact stay _
    · have hx' : x ∈ c :: rest := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm hf
        · exact h
      by_cases hc : c = x
      · subst hc
        have : beats c first = true := h1 first (by simp) hf
        simp only [standing, List.foldl_cons, this, ite_true]
        exact stay rest
      · have hx2 : x ∈ rest := (List.mem_cons.1 hx').resolve_left fun h => hc h.symm
        simp only [standing, List.foldl_cons]
        by_cases hb : beats c first = true
        · simp only [hb, ite_true]
          exact ih c hx' fun d hd hne => h1 d (by simp at hd ⊢; tauto) hne
        · simp only [hb]
          exact ih first (by simp [hx2]) fun d hd hne => h1 d (by simp at hd ⊢; tauto) hne

/-- **When a result stands (PROVED).** Of `n` people, `yes` voted for and `no` against,
and `yes` won. The result stands however the absent would have voted exactly when
`yes` is more than half of everyone. -/
theorem turnout_iff {n yes no : ℕ} (hn : yes + no ≤ n) :
    (∀ a b, a + b = n - (yes + no) → no + b < yes + a) ↔ n < 2 * yes := by
  constructor
  · intro h
    have := h 0 (n - (yes + no)) (by omega)
    omega
  · intro h a b hab
    omega

/-! ## Witness and NEGATIVE, with the count of Stage 1874 -/

/-- One proposal beats another by majority in the cycle of Stage 1874. -/
def cycleBeats (a b : ℕ) : Bool :=
  decide (pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]] b a <
    pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]] a b)

/-- **Witness (PROVED).** The same three voters and the same three proposals. Each order
brings another proposal through. -/
theorem order_witness : standing cycleBeats 2 [1, 0] = 0 ∧ standing cycleBeats 0 [2, 1] = 1 ∧
    standing cycleBeats 1 [0, 2] = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **NEGATIVE: a false ranking pays (PROVED).** The first voter prefers proposal 4 to 1
and 1 to 0. With the true ranking the count of Stage 1874 picks 0, the worst for this
voter. With a false one, 1 first, it picks 1. Everyone else votes as before. -/
theorem false_ranking_NEGATIVE :
    aggregateChoice hollowMechanism [[4, 1, 0], [0, 1, 4], [0, 1, 4]]
        [proposalA, proposalB, proposalE] = some proposalA ∧
      aggregateChoice hollowMechanism [[1, 4, 0], [0, 1, 4], [0, 1, 4]]
        [proposalA, proposalB, proposalE] = some proposalB ∧
      proposalA.id = 0 ∧ proposalB.id = 1 ∧ [4, 1, 0].idxOf 1 < [4, 1, 0].idxOf 0 := by
  refine ⟨by decide, by decide, rfl, rfl, by decide⟩

/-- **NEGATIVE: too few voted (PROVED).** Of eleven people five voted, three for and two
against. The absent could turn it. With six for, they could not. -/
theorem low_turnout_NEGATIVE : ¬ (∀ a b, a + b = 11 - (3 + 2) → 2 + b < 3 + a) ∧
    ∀ a b, a + b = 11 - (6 + 2) → 2 + b < 6 + a :=
  ⟨fun h => absurd ((turnout_iff (by norm_num)).1 h) (by norm_num),
    (turnout_iff (by norm_num)).2 (by norm_num)⟩

end AgendaAndTurnout

#print axioms AgendaAndTurnout.last_wins
#print axioms AgendaAndTurnout.top_wins
#print axioms AgendaAndTurnout.turnout_iff
#print axioms AgendaAndTurnout.order_witness
#print axioms AgendaAndTurnout.false_ranking_NEGATIVE
#print axioms AgendaAndTurnout.low_turnout_NEGATIVE
