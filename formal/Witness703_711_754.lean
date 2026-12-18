/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import NetMaster
import ReserveMaster

/-! Stages 703 / 711 / 754 capstone witnesses + NEGATIVEs (PARTIAL witness module).

Headlines: `MasterLoop.mpath_exists_unique` (703),
`NetMaster.nmpath_exists_unique` (711), `ReserveMaster.rpath_exists_unique`
(754).  All take a supplied family of setups `P` (703/711: `FullCycle.Setup`;
754: `ReserveMaster.RSetup`) over the menu `Av X`.

Witness data (shared): two states, two households with distinct beliefs
`π h s = 2/3` if `h = s` else `1/3`, distinct saving rates `β = ![1, 2]`,
one project on the menu (`Av = univ`, `J = Fin 1` — the menu is a singleton,
stated honestly; states and households are not degenerate), payoff
`R s j = s + 1` (state-dependent), failure in state 1, depreciation bound
`dS = 1/2`, learning rate `lr = 1/2`, pooling `lam = Lam = 1/2`, alternating
realised states, admissible initial state.  The 703/711 `Setup` is obtained
from `FullCycle.setup_exists` applied to the concrete economy (so every
`Setup` field, including covering/payoff/injectivity, is discharged by that
theorem, not supplied); the 754 `RSetup` is constructed field by field.

NEGATIVEs: same data with initial savings `-1`, dropping the named
admissibility hypothesis `hp0 : MOk p0` (703/711) / `hp0 : ROk p0` (754).
The conclusion demands an admissible path starting at `p0`, impossible since
admissibility requires positive savings at date 0. -/

open Finset

namespace CapstoneWitness703

/-- Household beliefs: each household puts weight 2/3 on its own state. -/
noncomputable def π703 : Fin 2 → Fin 2 → ℝ := fun h s => if h = s then 2 / 3 else 1 / 3

theorem π703_pos : ∀ h s, 0 < π703 h s := by
  intro h s
  unfold π703
  split_ifs <;> norm_num

theorem π703_sum : ∀ h, ∑ s, π703 h s = 1 := by
  intro h
  fin_cases h <;> norm_num [π703, Fin.sum_univ_two]

/-- The concrete economy on the singleton menu: two states, two households. -/
noncomputable def econ703 :
    EndogenousCycle.Economy (Fin 2) (↥(Finset.univ : Finset (Fin 1))) (Fin 2) where
  θ := fun _ => 1
  K := fun _ => 1
  c := fun _ => 0
  R := fun s _ => (s.val : ℝ) + 1
  π := π703
  ς := ![1 / 3, 2 / 3]
  β := ![1, 2]
  τ := 1 / 2
  b := 2
  hθ := fun _ => one_pos
  hK := fun _ => one_pos
  hc := fun _ => le_rfl
  hR := fun s _ => by positivity
  hcov := fun s => ⟨⟨0, Finset.mem_univ 0⟩, by positivity⟩
  hpay := fun _ => ⟨0, by norm_num⟩
  hπ := π703_pos
  hπ1 := π703_sum
  hς := by intro h; fin_cases h <;> norm_num
  hς1 := by norm_num [Fin.sum_univ_two]
  hβ := by intro h; fin_cases h <;> norm_num
  hβb := by intro h; fin_cases h <;> norm_num
  hτ0 := by norm_num
  hτ1 := by norm_num

/-- Holdings are recoverable from wealth: at state 0 the payoff is 1. -/
theorem econ703_inj : ∀ x y : ↥(Finset.univ : Finset (Fin 1)) → ℝ,
    (∀ s, OverlapUniqueness.W econ703.R x s = OverlapUniqueness.W econ703.R y s) →
    x = y := by
  intro x y h
  funext j
  have hj : j = ⟨0, Finset.mem_univ 0⟩ :=
    Subtype.ext (Subsingleton.elim j.1 0)
  subst hj
  have h0 := h 0
  simp only [OverlapUniqueness.W, econ703] at h0
  simpa using h0

/-- The setup supplied by `FullCycle.setup_exists`, not by hand. -/
noncomputable def setup703 :
    FullCycle.Setup (Fin 2) (↥(Finset.univ : Finset (Fin 1))) (Fin 2) :=
  Classical.choose (FullCycle.setup_exists econ703 econ703_inj)

theorem setup703_spec : setup703.E = econ703 ∧
    (∀ s j, setup703.C.φ s j * setup703.C.D s j = econ703.R s j) ∧
    (∀ h s, setup703.C.z h s = 1 / 2) ∧ 0 < setup703.C.τ ∧
    ∀ s j, setup703.B s j = 2 * econ703.R s j :=
  Classical.choose_spec (FullCycle.setup_exists econ703 econ703_inj)

/-- Shared witness data. -/
noncomputable def P703 : ∀ X : Fin 1 → ℝ, ℕ → (Fin 1 → ℝ) →
    FullCycle.Setup (Fin 2) (↥((fun _ => (Finset.univ : Finset (Fin 1))) X)) (Fin 2) :=
  fun _ _ _ => setup703

noncomputable def oc703 : ∀ X : Fin 1 → ℝ, ℕ → Fin 2 → ↥((fun _ => (Finset.univ : Finset (Fin 1))) X) → ℝ :=
  fun _ _ _ _ => 0

noncomputable def ω703 : Fin 1 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨1 / 2, by norm_num⟩

def F703 : Fin 2 → Fin 1 → Prop := fun s _ => s = 1

noncomputable def dS703 : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 2

noncomputable def lr703 : Fin 1 → ℝ := fun _ => 1 / 2

noncomputable def p0703 : MasterLoop.MSt (Fin 2) (Fin 1) :=
  (fun h => (h.val : ℝ) + 1, fun _ _ => 1, 1, fun _ => 2)

noncomputable def p0bad : MasterLoop.MSt (Fin 2) (Fin 1) :=
  (fun _ => -1, fun _ _ => 1, 1, fun _ => 2)

def ξ703 : ℕ → ℕ := fun t => t

def σ703 : ℕ → Fin 2 := fun t => ⟨t % 2, Nat.mod_lt t (by norm_num)⟩

theorem p0703_ok : MasterLoop.MOk p0703 := by
  refine ⟨fun h => ?_, fun _ _ => by norm_num [p0703], by norm_num [p0703],
    fun _ => by norm_num [p0703]⟩
  fin_cases h <;> norm_num [p0703]

/-- **703 witness.** Hypotheses and the unique-path conclusion together. -/
theorem witness703 :
    (∀ s j, dS703 s j ≤ 1) ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ j, 0 ≤ lr703 j) ∧ (∀ j, lr703 j < 1) ∧ MasterLoop.MOk p0703 ∧
    ∃ Pa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
      (Pa 0 = p0703 ∧ ∀ t, MasterLoop.MStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
        F703 dS703 lr703 (1 / 2) (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, MasterLoop.MOk (Pa t)) ∧
      ∀ Qa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
        (Qa 0 = p0703 ∧ ∀ t, MasterLoop.MStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
          F703 dS703 lr703 (1 / 2) (Qa t) (ξ703 t) (σ703 t) (Qa (t + 1))) → Qa = Pa :=
  ⟨fun _ _ => by norm_num [dS703], by norm_num, by norm_num,
    fun _ => by norm_num [lr703], fun _ => by norm_num [lr703], p0703_ok,
    MasterLoop.mpath_exists_unique (fun _ _ => by norm_num [dS703])
      (by norm_num) (by norm_num) (fun _ => by norm_num [lr703])
      (fun _ => by norm_num [lr703]) p0703_ok ξ703 σ703⟩

/-- **703 NEGATIVE (drops `hp0`).** Initial savings `-1`: no admissible path. -/
theorem witness703_NEGATIVE :
    (∀ s j, dS703 s j ≤ 1) ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ j, 0 ≤ lr703 j) ∧ (∀ j, lr703 j < 1) ∧
    ¬ ∃ Pa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
      (Pa 0 = p0bad ∧ ∀ t, MasterLoop.MStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
        F703 dS703 lr703 (1 / 2) (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, MasterLoop.MOk (Pa t)) ∧
      ∀ Qa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
        (Qa 0 = p0bad ∧ ∀ t, MasterLoop.MStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
          F703 dS703 lr703 (1 / 2) (Qa t) (ξ703 t) (σ703 t) (Qa (t + 1))) → Qa = Pa := by
  refine ⟨fun _ _ => by norm_num [dS703], by norm_num, by norm_num,
    fun _ => by norm_num [lr703], fun _ => by norm_num [lr703], ?_⟩
  rintro ⟨Pa, ⟨h0, _hstep⟩, hok, _huniq⟩
  have hpos := (hok 0).1 0
  rw [h0] at hpos
  norm_num [p0bad] at hpos

/-- **711 witness.** Same data, state-dependent pooling rate `Lam = 1/2`. -/
theorem witness711 :
    (∀ s j, dS703 s j ≤ 1) ∧
    (∀ (p : MasterLoop.MSt (Fin 2) (Fin 1)) (ξ : ℕ) (s : Fin 2),
      (0 : ℝ) ≤ (fun _ _ _ => (1 / 2 : ℝ)) p ξ s) ∧
    (∀ (p : MasterLoop.MSt (Fin 2) (Fin 1)) (ξ : ℕ) (s : Fin 2),
      (fun _ _ _ => (1 / 2 : ℝ)) p ξ s ≤ 1) ∧
    (∀ j, 0 ≤ lr703 j) ∧ (∀ j, lr703 j < 1) ∧ MasterLoop.MOk p0703 ∧
    ∃ Pa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
      (Pa 0 = p0703 ∧ ∀ t, NetMaster.NMStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
        F703 dS703 lr703 (fun _ _ _ => 1 / 2) (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, MasterLoop.MOk (Pa t)) ∧
      ∀ Qa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
        (Qa 0 = p0703 ∧ ∀ t, NetMaster.NMStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
          F703 dS703 lr703 (fun _ _ _ => 1 / 2) (Qa t) (ξ703 t) (σ703 t)
          (Qa (t + 1))) → Qa = Pa :=
  ⟨fun _ _ => by norm_num [dS703], fun _ _ _ => by norm_num,
    fun _ _ _ => by norm_num, fun _ => by norm_num [lr703],
    fun _ => by norm_num [lr703], p0703_ok,
    NetMaster.nmpath_exists_unique (fun _ _ => by norm_num [dS703])
      (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num)
      (fun _ => by norm_num [lr703]) (fun _ => by norm_num [lr703])
      p0703_ok ξ703 σ703⟩

/-- **711 NEGATIVE (drops `hp0`).** -/
theorem witness711_NEGATIVE :
    ¬ ∃ Pa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
      (Pa 0 = p0bad ∧ ∀ t, NetMaster.NMStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
        F703 dS703 lr703 (fun _ _ _ => 1 / 2) (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, MasterLoop.MOk (Pa t)) ∧
      ∀ Qa : ℕ → MasterLoop.MSt (Fin 2) (Fin 1),
        (Qa 0 = p0bad ∧ ∀ t, NetMaster.NMStep (fun _ => (Finset.univ : Finset (Fin 1))) P703 oc703 ω703
          F703 dS703 lr703 (fun _ _ _ => 1 / 2) (Qa t) (ξ703 t) (σ703 t)
          (Qa (t + 1))) → Qa = Pa := by
  rintro ⟨Pa, ⟨h0, _hstep⟩, hok, _huniq⟩
  have hpos := (hok 0).1 0
  rw [h0] at hpos
  norm_num [p0bad] at hpos

/-- 754 setup, constructed field by field. -/
noncomputable def rsetup754 :
    ReserveMaster.RSetup (Fin 2) (↥(Finset.univ : Finset (Fin 1))) (Fin 2) where
  θ := fun _ => 1
  K := fun _ => 1
  c := fun _ => 0
  π := π703
  R := fun s _ => (s.val : ℝ) + 1
  hθ := fun _ => one_pos
  hK := fun _ => one_pos
  hπ := π703_pos
  hπ1 := π703_sum
  hR := fun s _ => by positivity
  hpay := fun _ => ⟨0, by norm_num⟩

noncomputable def P754 : ∀ X : Fin 1 → ℝ, ℕ → (Fin 1 → ℝ) →
    ReserveMaster.RSetup (Fin 2) (↥((fun _ => (Finset.univ : Finset (Fin 1))) X)) (Fin 2) :=
  fun _ _ _ => rsetup754

noncomputable def y754 : Fin 2 → ℝ := fun h => (h.val : ℝ) + 1

noncomputable def p0754 : ReserveMaster.RSt (Fin 2) (Fin 1) :=
  (fun h => (h.val : ℝ) + 1, fun _ => 1, fun _ => 2)

noncomputable def p0754bad : ReserveMaster.RSt (Fin 2) (Fin 1) :=
  (fun _ => -1, fun _ => 1, fun _ => 2)

theorem p0754_ok : ReserveMaster.ROk p0754 := by
  refine ⟨fun h => ?_, fun _ => by norm_num [p0754], fun _ => by norm_num [p0754]⟩
  fin_cases h <;> norm_num [p0754]

/-- **754 witness.** Hypotheses and the unique-path conclusion together. -/
theorem witness754 :
    (∀ X : Fin 1 → ℝ, ((fun _ => (Finset.univ : Finset (Fin 1))) X).Nonempty) ∧
    (∀ h, 0 < y754 h) ∧ (0 : ℝ) < 1 / 2 ∧
    (∀ s j, dS703 s j ≤ 1) ∧ (∀ j, 0 ≤ lr703 j) ∧ (∀ j, lr703 j < 1) ∧
    ReserveMaster.ROk p0754 ∧
    ∃ Pa : ℕ → ReserveMaster.RSt (Fin 2) (Fin 1),
      (Pa 0 = p0754 ∧ ∀ t, ReserveMaster.RStep (fun _ => (Finset.univ : Finset (Fin 1))) P754 y754
        (1 / 2) F703 dS703 lr703 (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, ReserveMaster.ROk (Pa t)) ∧
      ∀ Qa : ℕ → ReserveMaster.RSt (Fin 2) (Fin 1),
        (Qa 0 = p0754 ∧ ∀ t, ReserveMaster.RStep (fun _ => (Finset.univ : Finset (Fin 1))) P754 y754
          (1 / 2) F703 dS703 lr703 (Qa t) (ξ703 t) (σ703 t) (Qa (t + 1))) → Qa = Pa :=
  ⟨fun _ => ⟨0, Finset.mem_univ 0⟩,
    fun h => by fin_cases h <;> norm_num [y754], by norm_num,
    fun _ _ => by norm_num [dS703], fun _ => by norm_num [lr703],
    fun _ => by norm_num [lr703], p0754_ok,
    ReserveMaster.rpath_exists_unique (fun _ => ⟨0, Finset.mem_univ 0⟩)
      (fun h => by fin_cases h <;> norm_num [y754]) (by norm_num)
      (fun _ _ => by norm_num [dS703]) (fun _ => by norm_num [lr703])
      (fun _ => by norm_num [lr703]) p0754_ok ξ703 σ703⟩

/-- **754 NEGATIVE (drops `hp0`).** -/
theorem witness754_NEGATIVE :
    ¬ ∃ Pa : ℕ → ReserveMaster.RSt (Fin 2) (Fin 1),
      (Pa 0 = p0754bad ∧ ∀ t, ReserveMaster.RStep (fun _ => (Finset.univ : Finset (Fin 1))) P754 y754
        (1 / 2) F703 dS703 lr703 (Pa t) (ξ703 t) (σ703 t) (Pa (t + 1))) ∧
      (∀ t, ReserveMaster.ROk (Pa t)) ∧
      ∀ Qa : ℕ → ReserveMaster.RSt (Fin 2) (Fin 1),
        (Qa 0 = p0754bad ∧ ∀ t, ReserveMaster.RStep (fun _ => (Finset.univ : Finset (Fin 1))) P754 y754
          (1 / 2) F703 dS703 lr703 (Qa t) (ξ703 t) (σ703 t) (Qa (t + 1))) → Qa = Pa := by
  rintro ⟨Pa, ⟨h0, _hstep⟩, hok, _huniq⟩
  have hpos := (hok 0).1 0
  rw [h0] at hpos
  norm_num [p0754bad] at hpos

#print axioms CapstoneWitness703.witness703
#print axioms CapstoneWitness703.witness703_NEGATIVE
#print axioms CapstoneWitness703.witness711
#print axioms CapstoneWitness703.witness711_NEGATIVE
#print axioms CapstoneWitness703.witness754
#print axioms CapstoneWitness703.witness754_NEGATIVE

end CapstoneWitness703
