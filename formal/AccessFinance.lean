/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IssuanceLevers
import GrantKeepsEveryone

/-!
# Access to assets and finance (Stage 1085)

An asset is sold in whole units at price `P > 0`, or in fractions.

* `whole_unit_excludes` (NEGATIVE): with whole units only, a household with wealth `0 ≤ m < P`
  can buy nothing.
* `fractional_access`: with fractions, every household with `m > 0` holds a positive share
  `m / P` and spends exactly `m`.
* `fractional_proportional`: fractional holdings are proportional to wealth, so the asset's
  return reaches each holder in proportion to what it put in.
* `pooled_access`: households pooling wealth `∑ m` into one fund that buys the asset hold
  shares `m i / ∑ m` of it.

**Built on earlier stages.** The equal grant keeps every household's share positive (Stage 904,
`floor_pos_904`); the issuance floor rises with the issuance rate and vanishes exactly without
the equal part (Stage 933, `floor_mono_933`, `floor_zero_933`).

**Not claimed here.** Transaction costs of fractional ownership, or credit for buying whole units.
-/

noncomputable section
open scoped BigOperators

namespace AccessFinance

/-- **NEGATIVE.** -/
theorem whole_unit_excludes {P m : ℝ} (hm : m < P) {k : ℕ} (hk : (k : ℝ) * P ≤ m) (hm0 : 0 ≤ m) : k = 0 := by
  by_contra h
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  nlinarith

theorem fractional_access {P m : ℝ} (hP : 0 < P) (hm : 0 < m) : 0 < m / P ∧ m / P * P = m :=
  ⟨div_pos hm hP, div_mul_cancel₀ m hP.ne'⟩

theorem fractional_proportional (P m m' R : ℝ) :
    m / P * R * m' = m' / P * R * m := by ring

theorem pooled_access {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : 0 < ∑ i, m i) :
    ∑ i, m i / ∑ j, m j = 1 := by
  rw [← Finset.sum_div, div_self hm.ne']

alias floor_pos_904 := GrantKeepsEveryone.floor_pos
alias floor_mono_933 := IssuanceLevers.floor_mono_gamma
alias floor_zero_933 := IssuanceLevers.floor_zero_iff

/-- Composition (fix-brief alias round): `fractional_access` composed with Stage 933's
`floor_mono_gamma` (`floor_mono_933`), applied in the proof: a positive amount buys a
positive fractional share, and a larger issuance rate strictly raises the floor. -/
theorem fractional_floor_composition {P m n g1 g2 lam : ℝ} (hP : 0 < P) (hm : 0 < m)
    (hn : 0 < n) (hl : lam < 1) (h0 : 0 ≤ g1) (h : g1 < g2) :
    (0 < m / P ∧ m / P * P = m) ∧
      IssuanceLevers.floor n g1 lam < IssuanceLevers.floor n g2 lam :=
  ⟨fractional_access hP hm, floor_mono_933 n g1 g2 lam hn hl h0 h⟩

/-- Witness for `fractional_floor_composition` at `P = 4`, `m = 1`, `n = 2`, `g1 = 0`,
`g2 = 1`, `lam = 1/2`; hypotheses checked and the composition applied. -/
theorem fractional_floor_composition_witness :
    (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 ∧ ((0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 * 4 = 1) ∧
      IssuanceLevers.floor 2 0 (1 / 2) < IssuanceLevers.floor 2 1 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact fractional_floor_composition (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `fractional_floor_composition`: dropping the named hypothesis `hl`
(`lam < 1`) in the same model breaks floor monotonicity: at `lam = 2`, `n = 2`, `g1 = 0`,
`g2 = 1`, the floor falls from `0` to `-1/4`, while the other hypotheses still hold. -/
theorem fractional_floor_composition_NEGATIVE :
    ¬ ∀ P m n g1 g2 lam : ℝ, 0 < P → 0 < m → 0 < n → 0 ≤ g1 → g1 < g2 →
      (0 < m / P ∧ m / P * P = m) ∧
        IssuanceLevers.floor n g1 lam < IssuanceLevers.floor n g2 lam := by
  intro h
  have h1 := (h 4 1 2 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2
  norm_num [IssuanceLevers.floor] at h1

end AccessFinance

#print axioms AccessFinance.whole_unit_excludes
#print axioms AccessFinance.fractional_access
#print axioms AccessFinance.fractional_proportional
#print axioms AccessFinance.pooled_access
#print axioms AccessFinance.fractional_floor_composition
#print axioms AccessFinance.fractional_floor_composition_witness
#print axioms AccessFinance.fractional_floor_composition_NEGATIVE
