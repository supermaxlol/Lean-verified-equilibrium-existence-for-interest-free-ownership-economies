/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalDataBoundary1827

/-!
# What a view reveals: inference from the fields that are shown

Stages 1824, 1827 and 1978 control which fields an institution sees. They say nothing of
what it can infer about a field it does not see. This file counts, over the people an
institution deals with, how well the best guess about a hidden field does.

The projection and the fields are those of Stage 1824. `AttackerSuccessBound` and the
view files of the proof stages bound a cheat or a check. They do not count a guess about
a hidden field, so a count is needed here.

## Results

- `reveals_iff` (**PROVED**): a view settles the hidden field of a person exactly when
  everyone who looks the same shares it.
- `blank_no_gain` (**PROVED**): when the hidden field is spread in the same way within
  each look as in the whole group, no guess from the view beats the best guess made
  without it.
- `coarser_blank` (**PROVED**): whatever is worked out from such a view tells no more.

## Witness and NEGATIVE

- `blank_witness`: four people, a lending view that tells nothing about health.
- `proxy_NEGATIVE`: the lending view of Stage 1824 hides health, and in this group
  repayment gives it away for everyone. So the boundary on fields is not a boundary on
  knowledge.
- `joined_views_NEGATIVE`: two views that each tell nothing settle the hidden field for
  everyone once they are put side by side.

## Limits

- Counts are over a given group. Whether real repayment tracks real health is a matter
  of evidence.
- The guesser may use the view and knows how the group is spread. Outside knowledge is
  one more view.
-/

namespace WhatAViewReveals

open Finset InstitutionalAccessControl

variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- How many people a guess `g` from the view `v` gets right about `s`. -/
def hits (v : Ω → A) (s : Ω → B) (g : A → B) : ℕ := #{w | s w = g (v w)}

/-- How many people have the value `b`. -/
def count (s : Ω → B) (b : B) : ℕ := #{w | s w = b}

/-- How many look like `a` and have the value `b`. -/
def both (v : Ω → A) (s : Ω → B) (a : A) (b : B) : ℕ := #{w | v w = a ∧ s w = b}

/-- The view tells nothing about `s`: within each look the values are spread as in the
whole group. -/
def Blank (v : Ω → A) (s : Ω → B) : Prop :=
  ∀ a b, both v s a b * Fintype.card Ω = count v a * count s b

instance (v : Ω → A) (s : Ω → B) : Decidable (Blank v s) := by unfold Blank; infer_instance

omit [Fintype A] [Fintype B] [DecidableEq A] [Fintype Ω] [DecidableEq B] in
/-- **When a view settles the hidden field (PROVED).** Some guess is right about everyone
who looks like `w` exactly when they all share the field. -/
theorem reveals_iff (v : Ω → A) (s : Ω → B) (w : Ω) :
    (∃ g : A → B, ∀ w', v w' = v w → s w' = g (v w')) ↔ ∀ w', v w' = v w → s w' = s w := by
  constructor
  · rintro ⟨g, hg⟩ w' h
    rw [hg w' h, hg w rfl, h]
  · exact fun h => ⟨fun _ => s w, fun w' hw => h w' hw⟩

omit [Fintype B] in
theorem hits_eq (v : Ω → A) (s : Ω → B) (g : A → B) : hits v s g = ∑ a, both v s a (g a) := by
  unfold hits both
  rw [card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => congrArg card ?_
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩

omit [DecidableEq B] [Fintype B] in
theorem count_sum (v : Ω → A) : ∑ a, count v a = Fintype.card Ω := by
  unfold count
  rw [← card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _), card_univ]

/-- **A blank view gives no better guess (PROVED).** Every guess from the view is right
about at most as many people as one constant guess. -/
theorem blank_no_gain [Nonempty Ω] {v : Ω → A} {s : Ω → B} (h : Blank v s) :
    ∃ b, ∀ g : A → B, hits v s g ≤ count s b := by
  have : Nonempty B := ⟨s (Classical.arbitrary Ω)⟩
  obtain ⟨b, -, hb⟩ := exists_max_image univ (count s) univ_nonempty
  refine ⟨b, fun g => ?_⟩
  have hc : 0 < Fintype.card Ω := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ hc
  rw [hits_eq, sum_mul]
  calc ∑ a, both v s a (g a) * Fintype.card Ω = ∑ a, count v a * count s (g a) :=
        sum_congr rfl fun a _ => h a (g a)
    _ ≤ ∑ a, count v a * count s b :=
        sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hb _ (mem_univ _))
    _ = count s b * Fintype.card Ω := by rw [← sum_mul, count_sum, mul_comm]

omit [Fintype B] in
/-- **Working on a blank view tells no more (PROVED).** Scores, sums or any other
function of the view stay blank. -/
theorem coarser_blank {C : Type*} [Fintype C] [DecidableEq C] {v : Ω → A} {s : Ω → B}
    (h : Blank v s) (f : A → C) : Blank (f ∘ v) s := by
  classical
  intro c b
  have e1 : both (f ∘ v) s c b = ∑ a ∈ univ.filter (fun a => f a = c), both v s a b := by
    unfold both
    rw [← card_biUnion]
    · congr 1; ext w; simp
    · intro a _ a' _ hne
      rw [Function.onFun, disjoint_left]
      intro w h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have e2 : count (f ∘ v) c = ∑ a ∈ univ.filter (fun a => f a = c), count v a := by
    unfold count
    rw [← card_biUnion]
    · congr 1; ext w; simp
    · intro a _ a' _ hne
      rw [Function.onFun, disjoint_left]
      intro w h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [e1, e2, sum_mul, sum_mul]
  exact sum_congr rfl fun a _ => h a b

/-! ## Witness and NEGATIVE, with the lending view of Stage 1824 -/

/-- A person of the common path with the given repayment and health. -/
def person (repayment health : ℕ) : ActorData :=
  { farmerData with repayment := repayment, health := health }

/-- What the lender sees of repayment, through the projection of Stage 1824. -/
def lender (d : ActorData) : Bool := lendingClassifyProjected (project Purpose.lending d) =
  Classification.eligible

/-- Four people, repayment and health unrelated. -/
def mixed : Fin 4 → ActorData := ![person 2 1, person 2 9, person 6 1, person 6 9]

/-- Four people, where those in good health repay. -/
def tied : Fin 4 → ActorData := ![person 2 1, person 2 1, person 6 9, person 6 9]

/-- In good health. -/
def well (d : ActorData) : Bool := 5 ≤ d.health

/-- **Witness (PROVED).** In the first group the lending view tells nothing about health,
and the best guess is right about two of four. -/
theorem blank_witness : Blank (fun w => lender (mixed w)) (fun w => well (mixed w)) ∧
    ∀ g, hits (fun w => lender (mixed w)) (fun w => well (mixed w)) g = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **NEGATIVE: a hidden field shown by another one (PROVED).** The same view, the same
rule on fields: the bank may not see health, and changing a person's health changes
nothing that it sees. In the second group its guess is right about all four, against
two without the view. -/
theorem proxy_NEGATIVE : ¬ CanAccess bank DataField.health Purpose.lending ∧
    (∀ d h, project Purpose.lending { d with health := h } = project Purpose.lending d) ∧
    hits (fun w => lender (tied w)) (fun w => well (tied w)) id = 4 ∧
    ∀ b, count (fun w => well (tied w)) b = 2 := by
  refine ⟨by decide, fun _ _ => rfl, by decide, by decide⟩

/-- **NEGATIVE: two blank views side by side (PROVED).** Take two bits and their
difference as the hidden field. Each bit alone tells nothing. Together they settle it
for everyone. So each boundary may hold and the sharing of views still break it. -/
theorem joined_views_NEGATIVE :
    Blank (fun w : Bool × Bool => w.1) (fun w => xor w.1 w.2) ∧
      Blank (fun w : Bool × Bool => w.2) (fun w => xor w.1 w.2) ∧
      hits (fun w : Bool × Bool => (w.1, w.2)) (fun w => xor w.1 w.2)
        (fun p => xor p.1 p.2) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end WhatAViewReveals

#print axioms WhatAViewReveals.reveals_iff
#print axioms WhatAViewReveals.blank_no_gain
#print axioms WhatAViewReveals.coarser_blank
#print axioms WhatAViewReveals.blank_witness
#print axioms WhatAViewReveals.proxy_NEGATIVE
#print axioms WhatAViewReveals.joined_views_NEGATIVE
