/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Mathlib

/-!
# When access feeds back on itself: the trap derived from production

Stages 1854 to 1860 show a loop: who is approved earns more, and who earns more is
approved. The steps of the loop, five more income and two more repayment, are given
there by hand. Here they come from production. A person puts back a part of output each
date and loses a part of capital to wear, as the capital law of the core has it. A gate
asks for a least capital, and gives a facility to those who have it.

`EndogenousEntryScale` treats fixed costs of a firm at one date. It has no path over
dates, so the paths are treated here.

## Results

- `never_in` (**PROVED**): when a person's own growth stops below the threshold, that
  person never gets access, whatever the facility would do for them.
- `gets_in` (**PROVED**): when own growth would carry a person past the threshold, that
  person gets access at some date without help.
- `access_iff` (**PROVED**): with output `A x^α`, a part `s` put back and wear `δ`, a
  person who starts below the threshold ever gets access exactly when the threshold is
  below `(s A / δ)^(1 / (1 - α))`. The start does not matter, only that it is not zero.
- `stays_in` (**PROVED**): when the facility keeps a person at the threshold above it,
  access once had is never lost.

## Witness and NEGATIVE

- `trap_witness`: own growth stops at 4 and the threshold is 5. A person at 1 is out for
  ever. The same person given capital 5 once is in for ever.
- `low_gate_NEGATIVE`: with the threshold at 3 the same person gets in alone. So the
  trap needs a threshold above what a person can reach.
- `no_facility_NEGATIVE`: without the facility a person lifted to 5 falls below 5 at the
  next date. So the gift alone does not do it.

## Limits

- One person, at given prices and with a given part put back. The core chooses that
  part. This file does not.
- The gate looks at capital only.
-/

namespace AccessTrap

open Filter Topology

section General

variable {F G : ℝ → ℝ} {θ r x0 : ℝ}

/-- Capital over dates: own growth `F` below the threshold `θ`, growth with the
facility `G` from the threshold on. -/
noncomputable def path (F G : ℝ → ℝ) (θ x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => if θ ≤ path F G θ x0 t then G (path F G θ x0 t) else F (path F G θ x0 t)

/-- **Never in (PROVED).** Own growth rests at `r`, below the threshold, and the person
starts at `r` or below. Then access never comes, for any facility `G`. -/
theorem never_in (hF : Monotone F) (hr : F r = r) (hrθ : r < θ) (h0 : x0 ≤ r) (t : ℕ) :
    path F G θ x0 t ≤ r ∧ ¬ θ ≤ path F G θ x0 t := by
  have key : path F G θ x0 t ≤ r := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [path, ite_eq_right (not_le.2 (ih.trans_lt hrθ))]
      exact (hF ih).trans_eq hr
  exact ⟨key, not_le.2 (key.trans_lt hrθ)⟩

/-- **Gets in alone (PROVED).** Own growth goes up at every level between the start and
the threshold. Then access comes at some date. -/
theorem gets_in (hc : Continuous F) (hup : ∀ x, x0 ≤ x → x ≤ θ → x < F x) :
    ∃ t, θ ≤ path F G θ x0 t := by
  by_contra h
  push Not at h
  have hs : ∀ t, path F G θ x0 (t + 1) = F (path F G θ x0 t) := fun t => by
    rw [path, ite_eq_right (not_le.2 (h t))]
  have hlo : ∀ t, x0 ≤ path F G θ x0 t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [hs]; exact ih.trans (hup _ ih (h t).le).le
  have hm : Monotone (path F G θ x0) := monotone_nat_of_le_succ fun t => by
    rw [hs]; exact (hup _ (hlo t) (h t).le).le
  have hb : BddAbove (Set.range (path F G θ x0)) := ⟨θ, by rintro _ ⟨t, rfl⟩; exact (h t).le⟩
  have hl := tendsto_atTop_ciSup hm hb
  set l := ⨆ t, path F G θ x0 t
  have h1 : Tendsto (fun t => path F G θ x0 (t + 1)) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
  simp only [hs] at h1
  have h2 := tendsto_nhds_unique h1 ((hc.tendsto l).comp hl)
  have l1 : x0 ≤ l := ge_of_tendsto' hl hlo
  have l2 : l ≤ θ := le_of_tendsto' hl fun t => (h t).le
  exact absurd h2 (hup l l1 l2).ne

/-- **Access lasts (PROVED).** The facility keeps a person at the threshold on or above
it. Then a person on or above it at one date is so at every later one. -/
theorem stays_in (hG : Monotone G) (hθ : θ ≤ G θ) {t : ℕ} (h : θ ≤ path F G θ x0 t) (n : ℕ) :
    θ ≤ path F G θ x0 (t + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [← add_assoc, path, ite_eq_left ih]
    exact hθ.trans (hG ih)

end General

/-! ## Growth from production -/

section Production

variable {A s α δ : ℝ}

/-- Own growth: what is left after wear, and the part `s` of output `A x^α` put back. -/
noncomputable def own (A s α δ : ℝ) (x : ℝ) : ℝ := (1 - δ) * x + s * (A * x ^ α)

/-- Where own growth rests. -/
noncomputable def rest (A s α δ : ℝ) : ℝ := (s * A / δ) ^ (1 / (1 - α))

/-- Growth with the facility: a further amount `g` at each date. -/
noncomputable def helped (A s α δ g : ℝ) (x : ℝ) : ℝ := own A s α δ x + g

theorem own_cont (hα : 0 < α) : Continuous (own A s α δ) := by
  unfold own
  have : Continuous fun x : ℝ => x ^ α := Real.continuous_rpow_const hα.le
  fun_prop

theorem rest_pos (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) : 0 < rest A s α δ :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Own growth goes up below the rest point, and down above it. -/
theorem own_cmp (hA : 0 < A) (hs : 0 < s) (hα1 : α < 1) (hδ : 0 < δ) {x : ℝ}
    (hx : 0 < x) : (x < own A s α δ x ↔ x < rest A s α δ) ∧
      (own A s α δ x = x ↔ x = rest A s α δ) := by
  have h1α : 0 < 1 - α := by linarith
  have hp := Real.rpow_pos_of_pos hx α
  have e : x = x ^ (1 - α) * x ^ α := by
    rw [← Real.rpow_add hx]; norm_num
  have hq : (rest A s α δ) ^ (1 - α) = s * A / δ := by
    unfold rest
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
  have hd : own A s α δ x - x = (s * A - δ * x ^ (1 - α)) * x ^ α := by
    unfold own
    have : δ * x = δ * x ^ (1 - α) * x ^ α := by rw [mul_assoc, ← e]
    linear_combination -this
  have hlt : x ^ (1 - α) < (rest A s α δ) ^ (1 - α) ↔ x < rest A s α δ :=
    Real.rpow_lt_rpow_iff hx.le (rest_pos hA hs hδ).le h1α
  constructor
  · rw [← hlt, hq, lt_div_iff₀ hδ, ← sub_pos, hd, mul_pos_iff_of_pos_right hp, sub_pos, mul_comm]
  · rw [← sub_eq_zero, hd, mul_eq_zero, or_iff_left hp.ne', sub_eq_zero]
    constructor
    · intro h
      have : x ^ (1 - α) = (rest A s α δ) ^ (1 - α) := by
        rw [hq, eq_div_iff hδ.ne', mul_comm]; exact h.symm
      exact (Real.rpow_left_inj hx.le (rest_pos hA hs hδ).le h1α.ne').1 this
    · intro h
      rw [h, hq, mul_div_cancel₀ _ hδ.ne']

/-- Own growth put in order: more capital now means more next. -/
theorem own_mono (hA : 0 < A) (hs : 0 < s) (hα : 0 < α) (hδ1 : δ ≤ 1) {x y : ℝ} (hx : 0 ≤ x)
    (h : x ≤ y) : own A s α δ x ≤ own A s α δ y := by
  unfold own
  have := Real.rpow_le_rpow hx h hα.le
  have h2 : 0 < s * A := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hδ1), mul_le_mul_of_nonneg_left this h2.le]

/-- **Who ever gets access (PROVED).** A person starts with some capital, below the
threshold. Access comes at some date exactly when the threshold is below the rest point
of own growth. What the facility would do does not enter, and neither does the start. -/
theorem access_iff (hA : 0 < A) (hs : 0 < s) (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {θ x0 : ℝ} (h0 : 0 < x0) (hθ : x0 < θ) (G : ℝ → ℝ) :
    (∃ t, θ ≤ path (own A s α δ) G θ x0 t) ↔ θ < rest A s α δ := by
  have hr := rest_pos (α := α) hA hs hδ
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    push Not at h
    have key : ∀ t, 0 < path (own A s α δ) G θ x0 t ∧ path (own A s α δ) G θ x0 t < θ := by
      intro t
      induction t with
      | zero => exact ⟨h0, hθ⟩
      | succ t ih =>
        obtain ⟨p, q⟩ := ih
        rw [path, ite_eq_right (not_le.2 q)]
        set x := path (own A s α δ) G θ x0 t
        have ho : 0 < own A s α δ x := by
          unfold own
          have := Real.rpow_pos_of_pos p α
          have := mul_nonneg (sub_nonneg.2 hδ1) p.le
          positivity
        refine ⟨ho, ?_⟩
        rcases lt_or_ge x (rest A s α δ) with hx | hx
        · have h1 := own_mono (A := A) (s := s) hA hs hα hδ1 p.le hx.le
          rw [(own_cmp hA hs hα1 hδ hr).2.2 rfl] at h1
          refine lt_of_le_of_ne (h1.trans h) fun he => ?_
          -- equality would need equal powers
          have h2 : own A s α δ x < own A s α δ (rest A s α δ) := by
            unfold own
            have a := Real.rpow_lt_rpow p.le hx hα
            have h2 : 0 < s * A := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 hδ1), mul_lt_mul_of_pos_left a h2]
          rw [(own_cmp hA hs hα1 hδ hr).2.2 rfl] at h2
          linarith
        · have := (own_cmp (A := A) (s := s) hA hs hα1 hδ p).1.not.2 (not_lt.2 hx)
          exact (not_lt.1 this).trans_lt q
    exact absurd ht (not_le.2 (key t).2)
  · intro h
    exact gets_in (own_cont hα) fun x h1 h2 =>
      (own_cmp hA hs hα1 hδ (h0.trans_le h1)).1.2 (h2.trans_lt h)

end Production

/-! ## Witness and NEGATIVE: output the square root of capital, a fifth put back, a tenth
of capital worn out. Own growth rests at 4. -/

theorem rest_four : rest 1 (1 / 5) (1 / 2) (1 / 10) = 4 := by
  unfold rest
  rw [show (1 / 5 * 1 / (1 / 10) : ℝ) = 2 by norm_num, show (1 / (1 - 1 / 2) : ℝ) = 2 by norm_num]
  norm_num

/-- **Witness (PROVED).** The threshold is 5 and the facility adds a tenth at each date.
A person who starts at 1 never gets access. The same person started once at 5 has it
at every date. -/
theorem trap_witness :
    (∀ t, ¬ 5 ≤ path (own 1 (1 / 5) (1 / 2) (1 / 10)) (helped 1 (1 / 5) (1 / 2) (1 / 10) (1 / 10)) 5 1 t) ∧
    ∀ t, 5 ≤ path (own 1 (1 / 5) (1 / 2) (1 / 10)) (helped 1 (1 / 5) (1 / 2) (1 / 10) (1 / 10)) 5 5 t := by
  constructor
  · intro t ht
    have := (access_iff (A := 1) (s := 1 / 5) (α := 1 / 2) (δ := 1 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (θ := 5) (x0 := 1)
      (by norm_num) (by norm_num) (helped 1 (1 / 5) (1 / 2) (1 / 10) (1 / 10))).1 ⟨t, ht⟩
    rw [rest_four] at this
    norm_num at this
  · have hs : (2 : ℝ) ≤ 5 ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [path, ite_eq_left ih]
      have := own_mono (A := 1) (s := 1 / 5) (α := 1 / 2) (δ := 1 / 10) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 5) ih
      have h5 : 49 / 10 ≤ own 1 (1 / 5) (1 / 2) (1 / 10) 5 := by unfold own; linarith
      calc (5 : ℝ) = 49 / 10 + 1 / 10 := by norm_num
        _ ≤ _ := by unfold helped; exact add_le_add (h5.trans this) le_rfl

/-- **NEGATIVE: a threshold within reach (PROVED).** The same person, the same growth, a
threshold of 3. Access comes without help. -/
theorem low_gate_NEGATIVE (G : ℝ → ℝ) :
    ∃ t, 3 ≤ path (own 1 (1 / 5) (1 / 2) (1 / 10)) G 3 1 t :=
  (access_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) G).2 (by rw [rest_four]; norm_num)

/-- **NEGATIVE: a gift without the facility (PROVED).** A person lifted to 5 with own
growth only is below 5 at the next date. -/
theorem no_facility_NEGATIVE :
    path (own 1 (1 / 5) (1 / 2) (1 / 10)) (own 1 (1 / 5) (1 / 2) (1 / 10)) 5 5 1 < 5 := by
  have hs : (5 : ℝ) ^ (1 / 2 : ℝ) < 5 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
  rw [path, path, ite_eq_left le_rfl]
  unfold own; linarith

end AccessTrap

#print axioms AccessTrap.never_in
#print axioms AccessTrap.gets_in
#print axioms AccessTrap.stays_in
#print axioms AccessTrap.access_iff
#print axioms AccessTrap.trap_witness
#print axioms AccessTrap.low_gate_NEGATIVE
#print axioms AccessTrap.no_facility_NEGATIVE
