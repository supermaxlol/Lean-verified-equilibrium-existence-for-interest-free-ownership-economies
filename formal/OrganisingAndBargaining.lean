/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoalitionBargaining

/-!
# Who organises, who holds out, and what a measure rewards

Stages 1965, 1975, 1982, 1988, 1991, 1996, 1998 and 2025 count members, vetoes and
powers. They leave out the cost of joining, free riding, what a threat is worth, holding
out, and gaming of a measure. Each is treated here as a small game with its exact
answer. The split of a surplus is that of `CoalitionBargaining`.

`RepeatedContribution` treats contributions with a smooth payoff. Joining is a yes or no
with a threshold, so it needs its own lemma.

## Results

- `stable_iff` (**PROVED**): joining costs something, and once `m` have joined everyone
  gains, members or not. The groups that nobody wants to leave or join are exactly
  those of `m` members, and the empty one when `m` is two or more.
- `members_only` (**PROVED**): when only members gain, the full group is stable too.
- `threat_unused` (**PROVED**): the part a side gets rises by half of what its way out
  gains, though it never takes that way. So power that is never used still counts.
- `breakdown_iff` (**PROVED**): holders of a veto each name a part. With two or more
  holders there is a stable outcome where nothing passes. With one there is none.
- `gaming_iff` (**PROVED**): when pay follows a measure, all effort goes into the measure
  and none into the thing itself exactly when gaming is the cheaper way to move it.

## Witness and NEGATIVE

- `union_witness`: ten people and a threshold of three.
- `everyone_joins_NEGATIVE`: the group of all ten is not stable, since each can leave
  and still gain. So a count of ten against a threshold of three, as in Stage 1998, does
  not show that the group forms.
- `no_way_out_NEGATIVE`: with no way out for either side the split is even, whatever
  the number of members.

## Limits

- One date, and people who know the game. Trust and custom are not in it.
- The gain of joining is the same for all.
-/

namespace OrganisingAndBargaining

open Finset CoalitionBargaining

section Join

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- What person `i` gets when the group is `S`: the gain `b` once `m` have joined, less
the cost `c` for those who join. -/
noncomputable def pay (m : ℕ) (b c : ℝ) (S : Finset N) (i : N) : ℝ :=
  (if m ≤ #S then b else 0) - if i ∈ S then c else 0

/-- Nobody in the group wants to leave, and nobody outside wants to join. -/
def Stable (u : Finset N → N → ℝ) (S : Finset N) : Prop :=
  (∀ i ∈ S, u (S.erase i) i ≤ u S i) ∧ ∀ i ∉ S, u (insert i S) i ≤ u S i

/-- **Which groups last (PROVED).** -/
theorem stable_iff {m : ℕ} {b c : ℝ} (hc : 0 < c) (hb : c < b) (hm : 1 ≤ m)
    (hN : m ≤ Fintype.card N) (S : Finset N) :
    Stable (pay m b c) S ↔ #S = m ∨ (S = ∅ ∧ 2 ≤ m) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (#S) m with h | h | h
    · right
      have hS : S = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have := h1 i hi
        have e : #(S.erase i) = #S - 1 := card_erase_of_mem hi
        simp only [pay, hi, notMem_erase, ite_true, ite_false, e] at this
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
        linarith
      refine ⟨hS, ?_⟩
      by_contra hm2
      have : m = 1 := by omega
      subst this
      subst hS
      obtain ⟨i⟩ : Nonempty N := Fintype.card_pos_iff.1 (by omega)
      have := h2 i (notMem_empty i)
      simp only [pay, insert_empty_eq, card_singleton, le_refl, ite_true, mem_singleton,
        card_empty, notMem_empty, ite_false] at this
      norm_num at this
      linarith
    · exact Or.inl h
    · exfalso
      obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #S)
      have := h1 i hi
      have e : #(S.erase i) = #S - 1 := card_erase_of_mem hi
      simp only [pay, hi, notMem_erase, ite_true, ite_false, e] at this
      rw [ite_eq_left (by omega), ite_eq_left (by omega)] at this
      linarith
  · rintro (h | ⟨rfl, hm2⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have e : #(S.erase i) = #S - 1 := card_erase_of_mem hi
        simp only [pay, hi, notMem_erase, ite_true, ite_false, e]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        linarith
      · simp only [pay, hi, mem_insert_self, ite_true, ite_false, card_insert_of_notMem hi]
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        linarith
    · refine ⟨fun i hi => absurd hi (notMem_empty i), fun i _ => ?_⟩
      simp only [pay, insert_empty_eq, card_singleton, mem_singleton, ite_true, card_empty,
        notMem_empty, ite_false]
      simp only [show ¬ m ≤ 0 by omega, show ¬ m ≤ 1 by omega, ite_false]
      linarith

/-- What person `i` gets when only members gain. -/
noncomputable def clubPay (m : ℕ) (b c : ℝ) (S : Finset N) (i : N) : ℝ :=
  if i ∈ S then (if m ≤ #S then b else 0) - c else 0

/-- **When only members gain, all can stay (PROVED).** -/
theorem members_only {m : ℕ} {b c : ℝ} (hb : c < b) (hN : m ≤ Fintype.card N) :
    Stable (clubPay m b c) (univ : Finset N) := by
  refine ⟨fun i _ => ?_, fun i hi => absurd (mem_univ i) hi⟩
  simp only [clubPay, notMem_erase, ite_false, mem_univ, ite_true, card_univ, hN]
  linarith

end Join

/-- **A threat that is never used (PROVED).** Two sides split `S`, and the first side's
way out rises from `d1` to `d1'`. As long as staying together gives more in total, both
stay, and the first side's part rises by half of the rise. -/
theorem threat_unused {S d1 d1' d2 : ℝ} (h : d1' + d2 ≤ S) :
    d1' ≤ split S d1' d2 ∧ d2 ≤ S - split S d1' d2 ∧
      split S d1' d2 - split S d1 d2 = (d1' - d1) / 2 :=
  ⟨(nash_split_ir h).1, (nash_split_ir h).2, outside_option_helps S d2 d1 d1'⟩

section Veto

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- What holder `i` of a veto gets when each names a part `x`: its part when the parts
fit into the surplus `S`, and nothing otherwise. -/
noncomputable def take (S : ℝ) (x : H → ℝ) (i : H) : ℝ := if ∑ j, x j ≤ S then x i else 0

/-- The parts named are at least zero, and no holder gains by naming another part. -/
def Settled (S : ℝ) (x : H → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i y, 0 ≤ y → take S (Function.update x i y) i ≤ take S x i

/-- **Holding out (PROVED).** A stable outcome in which nothing passes exists exactly
when at least two hold a veto. -/
theorem breakdown_iff [Nonempty H] {S : ℝ} (hS : 0 < S) :
    (∃ x : H → ℝ, Settled S x ∧ ¬ ∑ j, x j ≤ S) ↔ 2 ≤ Fintype.card H := by
  constructor
  · rintro ⟨x, ⟨h0, hx⟩, hn⟩
    by_contra h
    have h1 : Fintype.card H = 1 := by have := Fintype.card_pos (α := H); omega
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h1
    have hu : (univ : Finset H) = {i} := by ext j; simp [hi j]
    have := hx i S hS.le
    unfold take at this
    rw [ite_eq_right hn, hu, sum_singleton, Function.update_self, ite_eq_left le_rfl] at this
    linarith
  · intro h
    refine ⟨fun _ => 2 * S, ⟨fun _ => by positivity, fun i y hy => ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      have hs : ¬ ∑ j, Function.update (fun _ : H => 2 * S) i y j ≤ S := by
        intro hle
        have : Function.update (fun _ : H => 2 * S) i y k
            ≤ ∑ j, Function.update (fun _ : H => 2 * S) i y j :=
          single_le_sum (fun j _ => by
            by_cases hj : j = i
            · subst hj; simpa using hy
            · simp [Function.update_of_ne hj, hS.le]) (mem_univ k)
        rw [Function.update_of_ne hk] at this
        linarith
      have hs2 : ¬ ∑ _j : H, 2 * S ≤ S := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h
        nlinarith
      unfold take
      rw [ite_eq_right hs, ite_eq_right hs2]
    · rw [sum_const, card_univ, nsmul_eq_mul]
      have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h
      nlinarith

end Veto

/-! ## A measure and the thing itself -/

/-- **When a measure is gamed (PROVED).** Effort `E` can go into the thing itself, `x`,
at cost one, or into gaming the measure, `g`, at cost `k`. Pay follows the measure,
`x + g`. Every best use of effort leaves the thing itself at zero exactly when gaming
is cheaper. -/
theorem gaming_iff {E k : ℝ} (hE : 0 < E) (hk : 0 < k) :
    (∀ x g, 0 ≤ x → 0 ≤ g → x + k * g ≤ E →
      (∀ x' g', 0 ≤ x' → 0 ≤ g' → x' + k * g' ≤ E → x' + g' ≤ x + g) → x = 0) ↔ k < 1 := by
  constructor
  · intro h
    by_contra hk1
    push Not at hk1
    have := h E 0 hE.le le_rfl (by simp) fun x' g' hx hg hle => by nlinarith
    linarith
  · intro h x g hx hg hle hbest
    have := hbest 0 (E / k) le_rfl (by positivity) (by rw [mul_div_cancel₀ _ hk.ne', zero_add])
    by_contra hne
    have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    have h2 : x + g < E / k := by rw [lt_div_iff₀ hk]; nlinarith
    linarith

/-! ## Witness and NEGATIVE -/

/-- **Witness (PROVED).** Ten people, a threshold of three as in Stage 1998, a cost of
one and a gain of four. A group of three lasts. So does the empty group: the same
people may stay unorganised, though each would gain. -/
theorem union_witness : Stable (pay 3 4 1) (univ.filter fun i : Fin 10 => i.1 < 3) ∧
    Stable (pay 3 4 1) (∅ : Finset (Fin 10)) :=
  ⟨(stable_iff (by norm_num) (by norm_num) (by norm_num) (by simp) _).2 (Or.inl (by decide)),
    (stable_iff (by norm_num) (by norm_num) (by norm_num) (by simp) _).2 (Or.inr ⟨rfl, by norm_num⟩)⟩

/-- **NEGATIVE: everyone joins (PROVED).** The same people, the same numbers. The group
of all ten passes the threshold, and it does not last. It does last when only members
gain. -/
theorem everyone_joins_NEGATIVE : ¬ Stable (pay 3 4 1) (univ : Finset (Fin 10)) ∧
    Stable (clubPay 3 4 1) (univ : Finset (Fin 10)) := by
  refine ⟨fun h => ?_, members_only (by norm_num) (by simp)⟩
  rcases (stable_iff (by norm_num) (by norm_num) (by norm_num) (by simp) _).1 h with h | ⟨h, _⟩
  · simp at h
  · exact univ_nonempty.ne_empty h

/-- **NEGATIVE: no way out (PROVED).** Ten to split and no way out for either side: five
each. A way out worth four moves two to that side. So what moves the split is the way
out, not the count. -/
theorem no_way_out_NEGATIVE : split 10 0 0 = 5 ∧ split 10 4 0 = 7 := by
  constructor <;> norm_num [split]

end OrganisingAndBargaining

#print axioms OrganisingAndBargaining.stable_iff
#print axioms OrganisingAndBargaining.members_only
#print axioms OrganisingAndBargaining.threat_unused
#print axioms OrganisingAndBargaining.breakdown_iff
#print axioms OrganisingAndBargaining.gaming_iff
#print axioms OrganisingAndBargaining.union_witness
#print axioms OrganisingAndBargaining.everyone_joins_NEGATIVE
#print axioms OrganisingAndBargaining.no_way_out_NEGATIVE
