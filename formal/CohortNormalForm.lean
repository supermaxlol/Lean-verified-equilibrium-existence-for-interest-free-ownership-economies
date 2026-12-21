import IssuanceReduction
import CohortBox

/-! Stage 569: the stage-364 equilibrium with issuance satisfies stage 565's normal form (link (a)).

Stage 568 gives the forward cohort form. Here it is solved and rescaled (finding 45). Put
`κ = (γ−1)/γ`, `a = amp g σ/(1+g)`, `e = gσc/(1+g)`, `α = a^κ`, and

  `ρ̂ t = ρ t / α^t`,  `b̂ h = b h · α`,  `π̂ h = x0 h / a`,  `ē = e / a`.

`to_normal`: then `ρ̂` solves `CohortBox.IsFix N π̂ b̂ (1/κ) ē`, the system stage 565 bounds:
`ρ̂ 0 = 1`, `ρ̂ > 0`, and `ρ̂_t^{1/κ} = ∑_h π̂_h T̂_h(t)/T̂_h(0) + ē ∑_{1≤j<t} ρ̂_j^{1/κ} ∑_h T̂_h(t)/T̂_h(j)`.
Tails are unchanged by the rescaling (`T̂_h = T_h`), and `ρ̂_t^{1/κ} = P_t / a^t`.

`box`: so every equilibrium (with `γ > 1`, `g, σ, c ≥ 0`, `x0 ≥ 0` not all zero, `b > 0`, positive returns) has its
rescaled path in a box `[m, M]` with `m > 0` and `M` depending only on the data. This is the compactness input of
stage 564, now for the model itself.

Status: PROVED. With stages 564–568 this leaves one link of finding 52: the derivative of the map (stage 570). -/
noncomputable section
open Finset PathUniquenessNoIssuance

namespace CohortNormalForm

variable {H : Type*} [Fintype H]

open IssuanceReduction in
theorem to_normal (g σ c γ : ℝ) (b x0 : H → ℝ) (hb : ∀ h, 0 < b h) (hg : 0 < 1 + g)
    (ham : 0 < amp g σ) (hγ : 1 < γ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    CohortBox.IsFix N (fun h => x0 h / (amp g σ / (1 + g)))
      (fun h => b h * (amp g σ / (1 + g)) ^ ((γ - 1) / γ)) ((γ - 1) / γ)⁻¹
      (g * σ * c / (1 + g) / (amp g σ / (1 + g)))
      (fun t => rho (rr γ Q) t / ((amp g σ / (1 + g)) ^ ((γ - 1) / γ)) ^ t) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨h0, hP, hv, hρ⟩ := eq_to_forward g σ c γ b x0 hb hg.ne' hγ0 N x Q he hQ
  set a := amp g σ / (1 + g) with hadef
  have ha : 0 < a := div_pos ham hg
  set κ := (γ - 1) / γ with hκdef
  have hκ : κ ≠ 0 := (div_pos (by linarith) hγ0).ne'
  set α := a ^ κ with hαdef
  have hα : 0 < α := Real.rpow_pos_of_pos ha κ
  set e := g * σ * c / (1 + g) with hedef
  set PP := IssuanceReduction.P γ b N Q x with hPPdef
  have hBpos : ∀ t < N, 0 < Bp γ b N Q x t := by
    intro t ht
    have := (he.2 t ht).2
    have h1 : 0 < 1 / Bp γ b N Q x t := by rw [Bp, ← this]; exact hQ t ht
    exact one_div_pos.mp h1
  have hPnn : ∀ t ≤ N, 0 ≤ PP t := fun t ht => prod_nonneg fun j hj =>
    (hBpos j (by have := mem_range.1 hj; omega)).le
  have hTm := fun h {t : ℕ} (ht : t ≤ N) => (Tm_pos (γ := γ) hb hQ h ht).ne'
  -- tails unchanged
  have hTeq : ∀ h t, CohortBox.T N (b h * α) (fun t => rho (rr γ Q) t / α ^ t) t = Tm γ b N Q h t := by
    intro h t
    unfold CohortBox.T Tm Tc
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    field_simp [(pow_pos hα k).ne']
  -- powers of the rescaled path
  have hpow : ∀ t ≤ N, (rho (rr γ Q) t / α ^ t) ^ κ⁻¹ = PP t / a ^ t := by
    intro t ht
    rw [Real.div_rpow (rho_pos hQ ht).le (pow_pos hα t).le, hρ t ht,
      Real.rpow_rpow_inv (hPnn t ht) hκ, hαdef, Real.rpow_pow_comm ha.le,
      Real.rpow_rpow_inv (pow_nonneg ha.le t) hκ]
  -- solved forward recursion
  have hV : ∀ t ≤ N, ∀ h, v γ b N Q x h t / a ^ t =
      v γ b N Q x h 0 + e * ∑ j ∈ Ico 1 (t + 1), PP j / a ^ j / Tm γ b N Q h j := by
    intro t
    induction t with
    | zero => intro _ h; simp
    | succ t ih =>
      intro ht h
      have hstep : v γ b N Q x h (t + 1) / a ^ (t + 1) = v γ b N Q x h t / a ^ t
          + e * (PP (t + 1) / a ^ (t + 1) / Tm γ b N Q h (t + 1)) := by
        rw [hv t (by omega) h, pow_succ]
        field_simp [hTm h ht]
      rw [hstep, ih (by omega) h, sum_Ico_succ_top (by omega : 1 ≤ t + 1)]
      ring
  refine ⟨by simp [rho], fun k hk => div_pos (rho_pos hQ hk) (pow_pos hα k), ?_⟩
  intro t ht1 htN
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : s < N := by omega
  rw [hpow (s + 1) htN]
  unfold CohortBox.RHS
  simp only [hTeq]
  refine Eq.trans ?_ (congrArg (fun S => ∑ h, x0 h / a * (Tm γ b N Q h (s + 1) / Tm γ b N Q h 0) + e / a * S)
    (sum_congr rfl fun j hj => by rw [hpow j (by have := mem_Ico.1 hj; omega)] :
      ∑ j ∈ Ico 1 (s + 1), PP j / a ^ j * ∑ h, Tm γ b N Q h (s + 1) / Tm γ b N Q h j
      = ∑ j ∈ Ico 1 (s + 1), (rho (rr γ Q) j / α ^ j) ^ κ⁻¹ * ∑ h, Tm γ b N Q h (s + 1) / Tm γ b N Q h j))
  have e1 : PP (s + 1) / a ^ (s + 1)
      = ∑ h, v γ b N Q x h s / a ^ s * (Tm γ b N Q h (s + 1) / a) := by
    rw [hP s hs, sum_div]
    refine sum_congr rfl fun h _ => ?_
    rw [pow_succ]
    field_simp
  rw [e1]
  rw [sum_congr rfl fun h _ => by rw [hV s hs.le h]]
  simp only [add_mul, sum_add_distrib]
  have A : ∑ h, v γ b N Q x h 0 * (Tm γ b N Q h (s + 1) / a)
      = ∑ h, x0 h / a * (Tm γ b N Q h (s + 1) / Tm γ b N Q h 0) :=
    sum_congr rfl fun h _ => by rw [h0 h]; ring
  have B : ∑ h, (e * ∑ j ∈ Ico 1 (s + 1), PP j / a ^ j / Tm γ b N Q h j) * (Tm γ b N Q h (s + 1) / a)
      = e / a * ∑ j ∈ Ico 1 (s + 1), PP j / a ^ j * ∑ h, Tm γ b N Q h (s + 1) / Tm γ b N Q h j := by
    simp only [mul_sum, sum_mul]
    refine sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_)
    ring
  linear_combination A + B

/-- Every equilibrium's rescaled path lies in a box fixed by the data. -/
theorem box (g σ c γ : ℝ) (b x0 : H → ℝ) (hb : ∀ h, 0 < b h) (hg0 : 0 ≤ g) (hσ : 0 ≤ σ)
    (hc : 0 ≤ c) (ham : 0 < amp g σ) (hγ : 1 < γ) (hx0 : ∀ h, 0 ≤ x0 h)
    (hx0p : 0 < ∑ h, x0 h) (N : ℕ) (hN : 1 ≤ N) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    ∃ m > 0, ∃ M, ∀ t, 1 ≤ t → t ≤ N →
      m ≤ rho (rr γ Q) t / ((amp g σ / (1 + g)) ^ ((γ - 1) / γ)) ^ t ∧
      rho (rr γ Q) t / ((amp g σ / (1 + g)) ^ ((γ - 1) / γ)) ^ t ≤ M := by
  have hg : 0 < 1 + g := by linarith
  have ha : 0 < amp g σ / (1 + g) := div_pos ham hg
  have hf := to_normal g σ c γ b x0 hb hg ham hγ N x Q he hQ
  have hb' : ∀ h, 0 < b h * (amp g σ / (1 + g)) ^ ((γ - 1) / γ) := fun h =>
    mul_pos (hb h) (Real.rpow_pos_of_pos ha _)
  have hπ : ∀ h, 0 ≤ x0 h / (amp g σ / (1 + g)) := fun h => div_nonneg (hx0 h) ha.le
  have he' : 0 ≤ g * σ * c / (1 + g) / (amp g σ / (1 + g)) :=
    div_nonneg (div_nonneg (mul_nonneg (mul_nonneg hg0 hσ) hc) hg.le) ha.le
  have hp : 1 < ((γ - 1) / γ)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (div_pos (by linarith) (by linarith)), one_mul,
      div_lt_one (by linarith)]
    linarith
  have hπp : 0 < ∑ h, x0 h / (amp g σ / (1 + g)) := by
    rw [← sum_div]; exact div_pos hx0p ha
  obtain ⟨hm0, -⟩ := CohortBox.lower_box hb' hπ le_rfl hπp he' hp hf hN le_rfl hN
  refine ⟨_, hm0, _, fun t h1 hN' => ⟨(CohortBox.lower_box hb' hπ le_rfl hπp he' hp hf hN h1
    hN').2, CohortBox.le_M hb' hπ le_rfl he' hp hf hN'⟩⟩

/-- Concrete equilibrium path from `witness_unique_noissuance`. -/
def witnessX (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then ![3 / 64, 1 / 32] else ![1 / 2, 1 / 2]

/-- Concrete return path from `witness_unique_noissuance`. -/
def witnessQ (t : ℕ) : ℝ := if t = 0 then 32 else 1

/-- Witness for `box`: the concrete equilibrium of `witness_unique_noissuance`
(`g = 0`, `σ = 2`, `c = 6 / 7`, `γ = 5 / 4`, patience `![1, 2]`, start
`![3 / 64, 1 / 32]`, horizon `1`); its rescaled path lies in a box `[m, M]`
with `m > 0`. -/
theorem box_witness :
    ∃ m > 0, ∃ M, ∀ t, 1 ≤ t → t ≤ 1 →
      m ≤ rho (rr (5 / 4) witnessQ) t / ((amp 0 2 / (1 + 0)) ^ (((5 / 4 : ℝ) - 1) / (5 / 4))) ^ t ∧
      rho (rr (5 / 4) witnessQ) t / ((amp 0 2 / (1 + 0)) ^ (((5 / 4 : ℝ) - 1) / (5 / 4))) ^ t ≤ M := by
  obtain ⟨_, _, _, _, he, hQ, _⟩ := witness_unique_noissuance
  refine box 0 2 (6 / 7) (5 / 4) ![1, 2] ![3 / 64, 1 / 32] ?_ (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) ?_ ?_ 1 (by norm_num) witnessX witnessQ he hQ
  · intro h
    fin_cases h <;> norm_num
  · norm_num [amp]
  · intro h
    fin_cases h <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- NEGATIVE for `box`, dropping the named hypothesis `ham` (`0 < amp g σ`) in
the same model with `g = 1`, `σ = 2`, `c = 1 / 2`, so `amp g σ = 0`: the same
path is still an equilibrium, but the rescaling divides by `0`, the rescaled
path is `0`, and no box with `m > 0` contains it. -/
theorem box_NEGATIVE :
    ¬ 0 < amp 1 2 ∧
      IsEqN 1 2 (1 / 2) (5 / 4) ![1, 2] ![3 / 64, 1 / 32] 1 witnessX witnessQ ∧
      ¬ ∃ m > 0, ∃ M, ∀ t, 1 ≤ t → t ≤ 1 →
        m ≤ rho (rr (5 / 4) witnessQ) t / ((amp 1 2 / (1 + 1)) ^ (((5 / 4 : ℝ) - 1) / (5 / 4))) ^ t ∧
        rho (rr (5 / 4) witnessQ) t / ((amp 1 2 / (1 + 1)) ^ (((5 / 4 : ℝ) - 1) / (5 / 4))) ^ t ≤ M := by
  have hex : ex (5 / 4 : ℝ) = -1 / 5 := by norm_num [ex]
  have hpow : (32 : ℝ) ^ (-1 / 5 : ℝ) = 1 / 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (-1 / 5) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hsav : savN (5 / 4) ![1, 2] 1 witnessQ 0 = ![1 / 3, 1 / 2] := by
    funext h
    fin_cases h <;> norm_num [savN, F, rr, witnessQ, hex, hpow]
  refine ⟨by norm_num [amp], ⟨rfl, ?_⟩, ?_⟩
  · intro t ht
    interval_cases t
    refine ⟨?_, ?_⟩
    · show witnessX 1 = T 1 2 (1 / 2) (savN (5 / 4) ![1, 2] 1 witnessQ 0) ![3 / 64, 1 / 32]
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [witnessX, T, amp, B, Fin.sum_univ_two]
    · show witnessQ 0 = 1 / B (savN (5 / 4) ![1, 2] 1 witnessQ 0) ![3 / 64, 1 / 32]
      rw [hsav]
      norm_num [witnessQ, B, Fin.sum_univ_two]
  · rintro ⟨m, hm, M, h⟩
    have h1 := (h 1 (by norm_num) (by norm_num)).1
    have hκ : (((5 / 4 : ℝ) - 1) / (5 / 4)) ≠ 0 := by norm_num
    rw [show amp 1 2 = 0 by norm_num [amp]] at h1
    norm_num [rho, rr, witnessQ, hex, hpow, Real.zero_rpow hκ] at h1
    linarith

end CohortNormalForm

end

#print axioms CohortNormalForm.to_normal
#print axioms CohortNormalForm.box
#print axioms CohortNormalForm.box_witness
#print axioms CohortNormalForm.box_NEGATIVE
