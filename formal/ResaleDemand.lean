import FavouriteContinuity
import ResalePrice

/-! Stage 727: continuity of resale excess demand derived from household problems (717's open item).

717 proved a clearing resale price exists in `[0, q]` IF excess demand is continuous with the right boundary signs.
Here continuity is derived. Household `k` chooses a trade share `x ∈ [0, 1]` of its trade capacity `Xb k`
(`Xb k > 0`: a buyer of installed units; `Xb k < 0`: a seller of its installed units) to maximise `V k (p, x)`,
continuous in `(p, x)` and strictly concave in `x` (e.g. log of wealth affine in the trade). Other supply `sup p`
(e.g. 0) is continuous.

`resale_clears`: each household has a unique optimal share `g k p`, continuous in the price (FavouriteContinuity),
so excess demand `E p = Σ_k Xb k · g k p − sup p` is continuous, and when `E 0 ≥ 0 ≥ E q` a clearing resale price
exists in `[0, q]` (717 `clearing_exists`).
Not claimed: the boundary signs (assumed: at price 0 buyers want at least what is offered; at the new-unit price `q`
they prefer new units, so net demand for installed units is at most 0); uniqueness (needs excess demand strictly
falling in the price, a monotone-comparative-statics property not derived here).
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: uniqueness given strictly rising outside supply (731); boundary signs (734) (731, 734).
-/
noncomputable section
open scoped BigOperators
open Set

namespace ResaleDemand

theorem resale_clears {ι : Type*} [Fintype ι] {V : ι → ℝ × ℝ → ℝ} (hV : ∀ k, Continuous (V k))
    (hsc : ∀ k p, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V k (p, x))) (Xb : ι → ℝ)
    {sup : ℝ → ℝ} (hs : Continuous sup) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : ι → ℝ → ℝ, (∀ k, Continuous (g k)) ∧
      (∀ k p, g k p ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, V k (p, x) ≤ V k (p, g k p)) ∧
      (0 ≤ ∑ k, Xb k * g k 0 - sup 0 → ∑ k, Xb k * g k q - sup q ≤ 0 →
        ∃ p ∈ Icc 0 q, ∑ k, Xb k * g k p - sup p = 0) := by
  choose g hgc hg using fun k => FavouriteContinuity.favourite_continuous (hV k) (hsc k)
  refine ⟨g, hgc, hg, fun h0 hq' => ?_⟩
  have hc : Continuous fun p => ∑ k, Xb k * g k p - sup p :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hgc k)).sub hs
  exact ResalePrice.clearing_exists (E := fun p => ∑ k, Xb k * g k p - sup p) hq hc.continuousOn h0 hq'

/-- Witness: one household (`Fin 1`) with value `-(x - (1 - p)) ^ 2`, so the
optimal trade share peaks at `1 - p`; trade capacity `1`, outside supply
`1 / 2`, `q = 1`. `resale_clears` gives the continuous optimal share `g`;
optimality forces `g 0 0 = 1` and `g 0 1 = 0`, so the boundary signs
`E 0 = 1 / 2 ≥ 0 ≥ -1 / 2 = E 1` hold and a clearing price exists in
`Icc 0 1`. -/
theorem resale_clears_witness :
    ∃ g : Fin 1 → ℝ → ℝ, (∀ k : Fin 1, Continuous (g k)) ∧
      (∀ (k : Fin 1) (p : ℝ), g k p ∈ Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          -(x - (1 - p)) ^ 2 ≤ -(g k p - (1 - p)) ^ 2) ∧
      ∃ p ∈ Icc (0 : ℝ) 1, (∑ k : Fin 1, (1 : ℝ) * g k p) - 1 / 2 = 0 := by
  obtain ⟨g, hgc, hg, hclear⟩ := resale_clears (ι := Fin 1)
    (V := fun (_ : Fin 1) (q : ℝ × ℝ) => -(q.2 - (1 - q.1)) ^ 2)
    (fun _ : Fin 1 => by fun_prop)
    (fun (_ : Fin 1) (p : ℝ) => FavouriteContinuity.quad_strict (1 - p))
    (fun _ : Fin 1 => (1 : ℝ))
    (sup := fun _ : ℝ => (1 / 2 : ℝ)) continuous_const
    (q := (1 : ℝ)) zero_le_one
  have hg0 : g 0 0 = 1 := by
    have h := (hg 0 0).2 1 ⟨zero_le_one, le_rfl⟩
    nlinarith [sq_nonneg (g 0 0 - 1)]
  have hg1 : g 0 1 = 0 := by
    have h := (hg 0 1).2 0 ⟨le_rfl, zero_le_one⟩
    nlinarith [sq_nonneg (g 0 1)]
  refine ⟨g, hgc, hg, hclear ?_ ?_⟩
  · simp only [Fin.sum_univ_one, one_mul]
    rw [hg0]
    norm_num
  · simp only [Fin.sum_univ_one, one_mul]
    rw [hg1]
    norm_num

/-- NEGATIVE: dropping the named hypothesis `hV` (joint continuity of the
household value) in `resale_clears`, in the same one-household model
(capacity `1`, supply `1 / 2`, `q = 1`) but with the peak jumping from `1`
to `0` at price `1 / 2`. Strict concavity in the share is retained
(`FavouriteContinuity.quad_strict`), so any optimal share is forced to be
the peak; the boundary signs hold (`E 0 = 1 / 2`, `E 1 = -1 / 2`) yet
excess demand is always `±1 / 2`, never `0`, so the clearing conclusion
of `resale_clears` fails. -/
theorem resale_clears_without_continuity_NEGATIVE :
    (∀ (_k : Fin 1) (p : ℝ), StrictConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun x : ℝ => -(x - (if p < 1 / 2 then (1 : ℝ) else 0)) ^ 2)) ∧
      ¬ ∃ g : Fin 1 → ℝ → ℝ, (∀ k : Fin 1, Continuous (g k)) ∧
        (∀ (k : Fin 1) (p : ℝ), g k p ∈ Icc (0 : ℝ) 1 ∧
          ∀ x ∈ Icc (0 : ℝ) 1,
            -(x - (if p < 1 / 2 then (1 : ℝ) else 0)) ^ 2 ≤
              -(g k p - (if p < 1 / 2 then (1 : ℝ) else 0)) ^ 2) ∧
        ((0 : ℝ) ≤ (∑ k : Fin 1, (1 : ℝ) * g k 0) - 1 / 2 →
          (∑ k : Fin 1, (1 : ℝ) * g k 1) - 1 / 2 ≤ 0 →
          ∃ p ∈ Icc (0 : ℝ) 1, (∑ k : Fin 1, (1 : ℝ) * g k p) - 1 / 2 = 0) := by
  refine ⟨fun (_ : Fin 1) (p : ℝ) =>
    FavouriteContinuity.quad_strict (if p < 1 / 2 then (1 : ℝ) else 0), ?_⟩
  rintro ⟨g, _hgc, hg, hclear⟩
  have hpeak : ∀ p : ℝ, g 0 p = if p < 1 / 2 then (1 : ℝ) else 0 := by
    intro p
    by_cases hp : p < 1 / 2
    · rw [ite_eq_left hp]
      have h := (hg 0 p).2 1 ⟨zero_le_one, le_rfl⟩
      rw [ite_eq_left hp] at h
      nlinarith [sq_nonneg (g 0 p - 1)]
    · rw [ite_eq_right hp]
      have h := (hg 0 p).2 0 ⟨le_rfl, zero_le_one⟩
      rw [ite_eq_right hp] at h
      nlinarith [sq_nonneg (g 0 p)]
  have hsum : ∀ p : ℝ, (∑ k : Fin 1, (1 : ℝ) * g k p) - 1 / 2 = g 0 p - 1 / 2 := by
    intro p
    simp only [Fin.sum_univ_one, one_mul]
  obtain ⟨p, _hpIcc, hp0⟩ := hclear (by rw [hsum, hpeak]; norm_num)
    (by rw [hsum, hpeak]; norm_num)
  rw [hsum, hpeak] at hp0
  by_cases hp : p < 1 / 2
  · rw [ite_eq_left hp] at hp0
    norm_num at hp0
  · rw [ite_eq_right hp] at hp0
    norm_num at hp0

end ResaleDemand

end

#print axioms ResaleDemand.resale_clears
#print axioms ResaleDemand.resale_clears_witness
#print axioms ResaleDemand.resale_clears_without_continuity_NEGATIVE
