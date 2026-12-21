import NonLogLoop
import EquilibriumContinuity

/-! Stage 706: non-log households with EIS below one (`ρ < 0`), and the wiring of 696 (696's open items).

696 solved the within-period saving fixed point `S = Σ_h sr ρ (γ h) (m S) · W h` for any `ρ < 1, ρ ≠ 0`, and
proved uniqueness only for `0 < ρ < 1`. For `ρ < 0` the savings rate FALLS with the return (`sr_anti`), so a
return that falls with saving pushes saving up, and the monotone argument of 696 fails.

(i)   `kap_split`: `kap γ ρ m = γ^{1/(1−ρ)} · m^{ρ/(1−ρ)}`; for `ρ < 0` the exponent `e = ρ/(1−ρ)` lies in `(−1, 0)`.
(ii)  `kap_cross`: if `0 < S1 < S2` and the TOTAL return does not fall, `m(S1)·S1 ≤ m(S2)·S2`, then
      `kap(m(S2))·S1 < kap(m(S1))·S2`: the savings propensity grows strictly slower than saving itself
      (because `|e| < 1`). `sr_cross`: the same for the savings rate `sr = kap/(1+kap)`.
(iii) `loop_unique_neg`: for `ρ < 0`, if `S ↦ m(S)·S` is nondecreasing on `[0, ΣW]` and some household has
      positive wealth, the saving fixed point is UNIQUE. Saving per unit, `agg(S)/S`, falls strictly, so it
      crosses one at most once. The condition says the period's total certainty-equivalent payoff on aggregate
      saving does not fall when more is saved (return elasticity `≥ −1`). It holds whenever the return is the
      average product of a technology whose output rises with input (concave production included).
(iv)  `wired_exists`, `wired_unique`: the wiring of 696. Let `x(S)` be the period's equilibrium outcome when
      aggregate saving is `S` (prices, holdings; 490/507), and `m(S) = V(x(S))` the best certainty-equivalent
      return read off it (693). If the period equilibrium is unique for each `S`, its graph is closed, and outcomes
      lie in a compact set (as in 651), then `m` is continuous (`cont_of_unique`). With `m > 0` a saving fixed point
      exists (696's `loop_exists`). It is unique if `0 < ρ < 1` and `m` does not rise with `S` (696), or if `ρ < 0`
      and `m(S)·S` does not fall (iii).

Not claimed: uniqueness for `ρ < 0` when the total return FALLS with saving (no counterexample constructed); the
instance check of uniqueness + closed graph + compact range for every 507 setup in Lean (on paper, as in 651).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Finset Set

namespace NegRhoLoop
open EISBox NonLogLoop EquilibriumContinuity

variable {H : Type*} [Fintype H]

/-- (i) `kap` as a power of the return. -/
lemma kap_split {ρ γ m : ℝ} (hγ : 0 < γ) (hm : 0 < m) :
    kap γ ρ m = γ ^ (1 / (1 - ρ)) * m ^ (ρ / (1 - ρ)) := by
  unfold kap
  rw [Real.mul_rpow hγ.le (Real.rpow_nonneg hm.le ρ), ← Real.rpow_mul hm.le,
    show ρ * (1 / (1 - ρ)) = ρ / (1 - ρ) by ring]

/-- (ii) The propensity grows strictly slower than saving. -/
lemma kap_cross {ρ γ m1 m2 S1 S2 : ℝ} (hρ0 : ρ < 0) (hγ : 0 < γ) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hS1 : 0 < S1) (hS12 : S1 < S2) (hel : m1 * S1 ≤ m2 * S2) :
    kap γ ρ m2 * S1 < kap γ ρ m1 * S2 := by
  have hS2 : 0 < S2 := hS1.trans hS12
  have h1ρ : 0 < 1 - ρ := by linarith
  set e := ρ / (1 - ρ) with he_def
  have he0 : e < 0 := div_neg_of_neg_of_pos hρ0 h1ρ
  have he1 : -1 < e := by rw [he_def, lt_div_iff₀ h1ρ]; linarith
  set x := S1 / S2 with hx_def
  have hx0 : 0 < x := div_pos hS1 hS2
  have hx1 : x < 1 := (div_lt_one hS2).2 hS12
  have hmx : m1 * x ≤ m2 := by
    rw [hx_def, ← mul_div_assoc, div_le_iff₀ hS2]; linarith
  have hA : m2 ^ e ≤ (m1 * x) ^ e := Real.rpow_le_rpow_of_nonpos (mul_pos hm1 hx0) hmx he0.le
  have hB : (m1 * x) ^ e = m1 ^ e * x ^ e := Real.mul_rpow hm1.le hx0.le
  have hC : x ^ e < x⁻¹ := by
    rw [← Real.rpow_neg_one x]; exact Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 he1
  have hx' : x⁻¹ * S1 = S2 := by rw [hx_def, inv_div, div_mul_cancel₀ _ hS1.ne']
  have hE : m2 ^ e * S1 < m1 ^ e * S2 :=
    calc m2 ^ e * S1 ≤ (m1 * x) ^ e * S1 := mul_le_mul_of_nonneg_right hA hS1.le
      _ = m1 ^ e * (x ^ e * S1) := by rw [hB]; ring
      _ < m1 ^ e * (x⁻¹ * S1) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hC hS1) (Real.rpow_pos_of_pos hm1 e)
      _ = m1 ^ e * S2 := by rw [hx']
  rw [kap_split hγ hm1, kap_split hγ hm2]
  have hg : 0 < γ ^ (1 / (1 - ρ)) := Real.rpow_pos_of_pos hγ _
  have := mul_lt_mul_of_pos_left hE hg
  linarith

/-- (ii) The same for the savings rate. -/
lemma sr_cross {ρ γ m1 m2 S1 S2 : ℝ} (hρ0 : ρ < 0) (hγ : 0 < γ) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hS1 : 0 < S1) (hS12 : S1 < S2) (hel : m1 * S1 ≤ m2 * S2) :
    sr ρ γ m2 * S1 < sr ρ γ m1 * S2 := by
  have k1 := kap_pos (ρ := ρ) hγ hm1
  have k2 := kap_pos (ρ := ρ) hγ hm2
  have hS2 : 0 < S2 := hS1.trans hS12
  unfold sr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by linarith)]
  rcases le_or_gt (kap γ ρ m2) (kap γ ρ m1) with hk | hk
  · have a := mul_le_mul_of_nonneg_left hk hS1.le
    have b := mul_lt_mul_of_pos_left hS12 (mul_pos k1 (by linarith : (0 : ℝ) < 1 + kap γ ρ m2))
    nlinarith
  · have hc := kap_cross hρ0 hγ hm1 hm2 hS1 hS12 hel
    have a := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 + kap γ ρ m1)
    have b := mul_le_mul_of_nonneg_left hk.le (mul_pos k1 hS2).le
    nlinarith

lemma agg_pos {ρ : ℝ} {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    {h0 : H} (hW0 : 0 < W h0) {S : ℝ} (hmS : 0 < m S) : 0 < agg ρ γ W m S :=
  Finset.sum_pos' (fun h _ => mul_nonneg (sr_bounds (hγ h) hmS).1.le (hW h))
    ⟨h0, Finset.mem_univ _, mul_pos (sr_bounds (hγ h0) hmS).1 hW0⟩

/-- (iii) Uniqueness for EIS below one. -/
theorem loop_unique_neg {ρ : ℝ} (hρ0 : ρ < 0) {γ W : H → ℝ} {m : ℝ → ℝ}
    (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h) (hWp : 0 < ∑ h, W h)
    (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x)
    (hel : ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m x * x ≤ m y * y)
    {S1 S2 : ℝ} (h1 : S1 ∈ Icc 0 (∑ h, W h)) (h2 : S2 ∈ Icc 0 (∑ h, W h))
    (hf1 : agg ρ γ W m S1 = S1) (hf2 : agg ρ γ W m S2 = S2) : S1 = S2 := by
  obtain ⟨h0, hW0⟩ : ∃ h0, 0 < W h0 := by
    by_contra hc
    simp only [not_exists, not_lt] at hc
    have := Finset.sum_nonpos fun h (_ : h ∈ Finset.univ) => hc h
    linarith
  have key : ∀ x y, x ∈ Icc 0 (∑ h, W h) → y ∈ Icc 0 (∑ h, W h) → x < y →
      agg ρ γ W m x = x → agg ρ γ W m y = y → False := by
    intro x y hx hy hxy hfx hfy
    have hx0 : 0 < x := hfx ▸ agg_pos hγ hW hW0 (hpos x hx)
    have hlt : agg ρ γ W m y * x < agg ρ γ W m x * y := by
      unfold agg
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_lt_sum
      · intro h _
        have c := sr_cross hρ0 (hγ h) (hpos x hx) (hpos y hy) hx0 hxy (hel x hx y hy hxy.le)
        have := mul_le_mul_of_nonneg_right c.le (hW h)
        linarith
      · refine ⟨h0, Finset.mem_univ _, ?_⟩
        have c := sr_cross hρ0 (hγ h0) (hpos x hx) (hpos y hy) hx0 hxy (hel x hx y hy hxy.le)
        have := mul_lt_mul_of_pos_right c hW0
        linarith
    rw [hfx, hfy] at hlt
    linarith [mul_comm x y]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key S1 S2 h1 h2 h hf1 hf2
  · exact key S2 S1 h2 h1 h hf2 hf1

/-- (iv) Wiring: the return read off a unique period equilibrium is continuous, so a saving fixed point exists. -/
theorem wired_exists {ρ : ℝ} {γ W : H → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    {X : Type*} [TopologicalSpace X] {Eq : ℝ → X → Prop} (hE : IsClosed {p : ℝ × X | Eq p.1 p.2})
    {x : ℝ → X} (hU : ∀ S y, Eq S y ↔ y = x S) {K : Set X} (hK : IsCompact K) (hxK : ∀ S, x S ∈ K)
    {V : X → ℝ} (hV : Continuous V) (hpos : ∀ S ∈ Icc 0 (∑ h, W h), 0 < V (x S)) :
    ∃ S ∈ Icc 0 (∑ h, W h), agg ρ γ W (fun S => V (x S)) S = S :=
  loop_exists hγ hW (hV.comp (cont_of_unique hE hU hK hxK)).continuousOn hpos

/-- (iv) Wiring: uniqueness of the saving fixed point on either side of `ρ = 0`. -/
theorem wired_unique {ρ : ℝ} {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    (hWp : 0 < ∑ h, W h) (hpos : ∀ S ∈ Icc 0 (∑ h, W h), 0 < m S)
    (hcase : (0 < ρ ∧ ρ < 1 ∧
        ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m y ≤ m x) ∨
      (ρ < 0 ∧ ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m x * x ≤ m y * y))
    {S1 S2 : ℝ} (h1 : S1 ∈ Icc 0 (∑ h, W h)) (h2 : S2 ∈ Icc 0 (∑ h, W h))
    (hf1 : agg ρ γ W m S1 = S1) (hf2 : agg ρ γ W m S2 = S2) : S1 = S2 := by
  rcases hcase with ⟨a, b, c⟩ | ⟨a, c⟩
  · exact loop_unique a b hγ hW hpos c h1 h2 hf1 hf2
  · exact loop_unique_neg a hγ hW hWp hpos c h1 h2 hf1 hf2

/-! ## Concrete witness and NEGATIVE for `loop_unique_neg`

One household (`Fin 1`), `ρ = -1`, patience `γ = 1`, wealth
`W = 1`. The witness takes the constant return `m = 1`, so
`m x * x = x` is nondecreasing. The NEGATIVE keeps the same
`ρ`, `γ` and `W`, retaining `hρ0`, `hγ`, `hW`, `hWp` and
`hel`, but takes `m S = if S = 0 then 0 else 1`, dropping the
named hypothesis `hpos` (it fails at `S = 0`); then both
`S = 0` and `S = 1 / 2` are saving fixed points, so the
uniqueness conclusion fails. -/

/-- Non-vacuity witness: `loop_unique_neg` applied by name at
`ρ = -1`, `γ = W = m = 1`, one household. -/
theorem loop_unique_neg_witness :
    ∀ S1 S2 : ℝ, S1 ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)) →
      S2 ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)) →
      agg (-1 : ℝ) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : ℝ => (1 : ℝ)) S1 = S1 →
      agg (-1 : ℝ) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : ℝ => (1 : ℝ)) S2 = S2 →
      S1 = S2 :=
  fun S1 S2 h1 h2 hf1 hf2 =>
    loop_unique_neg (ρ := (-1 : ℝ)) (γ := fun _ : Fin 1 => (1 : ℝ))
      (W := fun _ : Fin 1 => (1 : ℝ)) (m := fun _ : ℝ => (1 : ℝ))
      (by norm_num : (-1 : ℝ) < 0) (fun _ => one_pos) (fun _ => zero_le_one)
      (by norm_num [Fin.sum_univ_one]) (fun _ _ => one_pos)
      (fun x _ y _ hxy => by
        show (1 : ℝ) * x ≤ 1 * y
        linarith) h1 h2 hf1 hf2

/-- NEGATIVE: the same `ρ = -1`, `γ = W = 1` with return
`m S = if S = 0 then 0 else 1`. `hρ0`, `hγ`, `hW`, `hWp`
and `hel` are retained, the named hypothesis `hpos` is
dropped, and `0` and `1 / 2` are both fixed points. -/
theorem loop_unique_neg_hpos_drop_NEGATIVE :
    (-1 : ℝ) < 0 ∧ (∀ _h : Fin 1, (0 : ℝ) < 1) ∧
    (∀ _h : Fin 1, (0 : ℝ) ≤ 1) ∧ 0 < ∑ _h : Fin 1, (1 : ℝ) ∧
    (∀ x ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)),
      ∀ y ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)), x ≤ y →
        (if x = 0 then (0 : ℝ) else 1) * x ≤
          (if y = 0 then (0 : ℝ) else 1) * y) ∧
    ¬ (∀ x ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)),
        0 < if x = 0 then (0 : ℝ) else 1) ∧
    ∃ S1 S2 : ℝ, S1 ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)) ∧
      S2 ∈ Icc (0 : ℝ) (∑ _h : Fin 1, (1 : ℝ)) ∧
      agg (-1 : ℝ) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun S : ℝ => if S = 0 then (0 : ℝ) else 1) S1 = S1 ∧
      agg (-1 : ℝ) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun S : ℝ => if S = 0 then (0 : ℝ) else 1) S2 = S2 ∧
      S1 ≠ S2 := by
  refine ⟨by norm_num, fun _ => one_pos, fun _ => zero_le_one,
    by norm_num [Fin.sum_univ_one], fun x hx y hy hxy => ?_,
    fun hpos => ?_, 0, 1 / 2,
    ⟨le_rfl, by norm_num [Fin.sum_univ_one]⟩,
    ⟨by norm_num, by norm_num [Fin.sum_univ_one]⟩, ?_, ?_,
    by norm_num⟩
  · by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0
        norm_num
      · rw [ite_eq_left rfl, ite_eq_right hy0]
        simp only [zero_mul, one_mul]
        exact hy.1
    · have hy0 : y ≠ 0 := by
        rintro rfl
        exact hx0 (le_antisymm hxy hx.1)
      rw [ite_eq_right hx0, ite_eq_right hy0]
      simp only [one_mul]
      exact hxy
  · have h0 := hpos 0 ⟨le_rfl, by norm_num [Fin.sum_univ_one]⟩
    rw [ite_eq_left rfl] at h0
    exact lt_irrefl 0 h0
  · have hk : kap (1 : ℝ) (-1) 0 = 0 := by
      unfold kap
      rw [Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0), mul_zero,
        Real.zero_rpow (by norm_num : (1 / (1 - -1) : ℝ) ≠ 0)]
    unfold agg
    rw [Fin.sum_univ_one]
    show sr (-1 : ℝ) 1 (if (0 : ℝ) = 0 then (0 : ℝ) else 1) * 1 = 0
    rw [ite_eq_left rfl]
    unfold sr
    rw [hk]
    norm_num
  · have hk : kap (1 : ℝ) (-1) 1 = 1 := by
      unfold kap
      rw [Real.one_rpow, mul_one, Real.one_rpow]
    unfold agg
    rw [Fin.sum_univ_one]
    show sr (-1 : ℝ) 1 (if (1 / 2 : ℝ) = 0 then (0 : ℝ) else 1) * 1 = 1 / 2
    rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    unfold sr
    rw [hk]
    norm_num

end NegRhoLoop

end

#print axioms NegRhoLoop.loop_unique_neg
#print axioms NegRhoLoop.wired_exists
#print axioms NegRhoLoop.wired_unique
#print axioms NegRhoLoop.loop_unique_neg_witness
#print axioms NegRhoLoop.loop_unique_neg_hpos_drop_NEGATIVE
