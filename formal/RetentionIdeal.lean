import RetentionVote

/-! Stage 723: ideal retention rates from household values (712's "ideal points taken as given").

712 votes on the retention rate by a weighted median of ideal points and assumes single-peaked preferences. Here
both come from the households' own values: household `k` values rate `λ ∈ [0,1]` by `V k λ`, concave on `[0,1]`
(e.g. log of payouts affine in `λ`: consumption `(1 − λ)·y` now, `λ·r·y` later).

(i)   `ideal_exists`: a continuous value has an ideal (maximising) rate in `[0,1]`.
(ii)  `peak_up`, `peak_down`: a concave value falls (weakly) moving away from its maximiser, on either side.
(iii) `sp_of_concave`: preferences extended to all reals by clamping into `[0,1]` satisfy 712's single-peakedness
      hypothesis exactly.
(iv)  `voted_undefeated`: so the weighted median of ideal rates is undefeated by majority for the households' own
      values: 712's preference assumption is derived, not assumed, whenever values are concave in the rate.
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: partly closed by later stages: concavity derived for CRRA one-period affine payouts; loop continuation values OPEN (745). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionIdeal
open ControlVotesForeseen RetentionVote

/-- (i) An ideal rate exists. -/
theorem ideal_exists {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hV
  exact ⟨t, ht, fun x hx => hmax hx⟩

variable {V : ℝ → ℝ} {t : ℝ}

/-- (ii) Above the peak, a concave value falls. -/
lemma peak_up (hV : ConcaveOn ℝ (Icc 0 1) V) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t) {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hta : t ≤ a) (hab : a ≤ b) : V b ≤ V a := by
  rcases eq_or_lt_of_le (hta.trans hab) with h | h
  · have : a = b := le_antisymm hab (h ▸ hta)
    rw [this]
  · have hbt : 0 < b - t := by linarith
    set θ := (a - t) / (b - t) with hθ
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hbt.le
    have h1 : θ ≤ 1 := (div_le_one hbt).2 (by linarith)
    have hc := hV.2 ht hb (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
    have ha : (1 - θ) • t + θ • b = a := by
      simp only [smul_eq_mul]; rw [hθ]; field_simp; ring
    rw [ha] at hc
    simp only [smul_eq_mul] at hc
    have := hmax b hb
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (sub_nonneg.2 this)]

/-- (ii) Below the peak, a concave value falls. -/
lemma peak_down (hV : ConcaveOn ℝ (Icc 0 1) V) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t) {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hba : b ≤ a) (hat : a ≤ t) : V b ≤ V a := by
  rcases eq_or_lt_of_le (hba.trans hat) with h | h
  · have : a = b := le_antisymm (h ▸ hat) hba
    rw [this]
  · have hbt : 0 < t - b := by linarith
    set θ := (t - a) / (t - b) with hθ
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hbt.le
    have h1 : θ ≤ 1 := (div_le_one hbt).2 (by linarith)
    have hc := hV.2 ht hb (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
    have ha : (1 - θ) • t + θ • b = a := by
      simp only [smul_eq_mul]; rw [hθ]; field_simp; ring
    rw [ha] at hc
    simp only [smul_eq_mul] at hc
    have := hmax b hb
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (sub_nonneg.2 this)]

/-- Clamp into `[0, 1]`. -/
def cl (x : ℝ) : ℝ := max 0 (min x 1)

lemma cl_mem (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma cl_mono {x y : ℝ} (h : x ≤ y) : cl x ≤ cl y := by
  unfold cl; exact max_le_max le_rfl (min_le_min h le_rfl)

lemma cl_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- (iii) Clamped concave values are single-peaked in 712's sense. -/
theorem sp_of_concave {Vk : ι → ℝ → ℝ} {tk : ι → ℝ} (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k))
    (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1) (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) :
    ∀ k a b, (tk k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ tk k) → Vk k (cl b) ≤ Vk k (cl a) := by
  rintro k a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have h1' : tk k ≤ cl a := (cl_of_mem (ht k)).symm.le.trans (cl_mono h1)
    exact peak_up (hV k) (ht k) (hmax k) (cl_mem b) h1' (cl_mono h2)
  · have h2' : cl a ≤ tk k := (cl_mono h2).trans (cl_of_mem (ht k)).le
    exact peak_down (hV k) (ht k) (hmax k) (cl_mem b) (cl_mono h1) h2'

/-- (iv) The median of ideal rates is undefeated for the households' own concave values. -/
theorem voted_undefeated {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {Vk : ι → ℝ → ℝ} {tk : ι → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k)) (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => Vk k x ≤ Vk k (rmed w tk)), w k := by
  have h := rmed_undefeated hw ht (U := fun k y => Vk k (cl y)) (sp_of_concave hV ht hmax) x
  simp only [cl_of_mem hx, cl_of_mem (rmed_mem hw ht)] at h
  exact h

/-! ## Concrete witness and NEGATIVE for `voted_undefeated`

Three households (`Fin 3`), unit weights, ideal rates
`![0, 1 / 2, 1]`, alternative rate `x = 1`. The witness takes
constant values `Vk = 0`, which are concave and maximised at
every ideal rate. The NEGATIVE keeps the same weights, ideal
rates, `ht`, `hmax` and `x`, but takes spike values
`Vk k y = if y = tk k then 2 else if y = 1 then 1 else 0`,
dropping the named hypothesis `hV` (concavity: for household
`0`, concavity at `0` and `1` would force
`(1 / 2) * 2 + (1 / 2) * 1 ≤ Vk 0 (1 / 2) = 0`). The voted
median is `rmed = 1 / 2` (proved from the `sInf` definition:
`1 / 2` satisfies the lower median condition, and no smaller
rate in `[0, 1]` does), and only household `1` weakly prefers
it to `x = 1`, so the undefeated conclusion `3 ≤ 2 * 1` fails. -/

/-- Non-vacuity witness: `voted_undefeated` applied by name to
three households with unit weights, ideal rates `![0, 1 / 2, 1]`,
constant values `Vk = 0` and alternative rate `x = 1`. -/
theorem voted_undefeated_witness :
    ∑ _k : Fin 3, (1 : ℝ) ≤
      2 * ∑ _k ∈ Finset.univ.filter
        (fun k => (fun (_ : Fin 3) (_ : ℝ) => (0 : ℝ)) k 1 ≤
          (fun (_ : Fin 3) (_ : ℝ) => (0 : ℝ)) k
            (rmed (fun _ : Fin 3 => (1 : ℝ)) ![0, 1 / 2, 1])), (1 : ℝ) :=
  voted_undefeated (ι := Fin 3) (w := fun _ : Fin 3 => (1 : ℝ))
    (Vk := fun (_ : Fin 3) (_ : ℝ) => (0 : ℝ)) (tk := ![0, 1 / 2, 1])
    (fun _ => zero_le_one)
    (fun _ => ⟨convex_Icc (0 : ℝ) 1,
      fun _x _ _y _ _a _b _ _ _ => by simp⟩)
    (fun k => by fin_cases k <;> refine ⟨?_, ?_⟩ <;> norm_num)
    (fun _k _x _hx => le_rfl) 1 ⟨zero_le_one, le_rfl⟩

/-- NEGATIVE: spike values
`Vk k y = if y = tk k then 2 else if y = 1 then 1 else 0` with
the same unit weights and ideal rates `![0, 1 / 2, 1]`. `hw`,
`ht`, `hmax` and `x = 1 ∈ Icc 0 1` are retained, the named
hypothesis `hV` (concavity of each `Vk k`) is dropped, the
voted median is `1 / 2`, and the undefeated conclusion fails. -/
theorem voted_undefeated_without_concavity_NEGATIVE :
    (∀ _k : Fin 3, (0 : ℝ) ≤ 1) ∧
    (∀ k : Fin 3, ![0, 1 / 2, 1] k ∈ Icc (0 : ℝ) 1) ∧
    (∀ (k : Fin 3) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      (fun (k : Fin 3) (y : ℝ) =>
        if y = ![0, 1 / 2, 1] k then (2 : ℝ)
        else if y = 1 then 1 else 0) k x ≤
        (fun (k : Fin 3) (y : ℝ) =>
          if y = ![0, 1 / 2, 1] k then (2 : ℝ)
          else if y = 1 then 1 else 0) k (![0, 1 / 2, 1] k)) ∧
    (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
    ¬ (∀ k : Fin 3, ConcaveOn ℝ (Icc 0 1)
      (fun y : ℝ => if y = ![0, 1 / 2, 1] k then (2 : ℝ)
        else if y = 1 then 1 else 0)) ∧
    rmed (fun _ : Fin 3 => (1 : ℝ)) ![0, 1 / 2, 1] = 1 / 2 ∧
    ¬ ∑ _k : Fin 3, (1 : ℝ) ≤
      2 * ∑ _k ∈ Finset.univ.filter
        (fun k => (fun (k : Fin 3) (y : ℝ) =>
            if y = ![0, 1 / 2, 1] k then (2 : ℝ)
            else if y = 1 then 1 else 0) k 1 ≤
          (fun (k : Fin 3) (y : ℝ) =>
            if y = ![0, 1 / 2, 1] k then (2 : ℝ)
            else if y = 1 then 1 else 0) k
            (rmed (fun _ : Fin 3 => (1 : ℝ)) ![0, 1 / 2, 1])), (1 : ℝ) := by
  have hmem : (1 / 2 : ℝ) ∈
      {m | m ∈ Icc (0 : ℝ) 1 ∧
        Low (fun _ : Fin 3 => (1 : ℝ)) ![0, 1 / 2, 1] m} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    unfold Low
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  have hrmed : rmed (fun _ : Fin 3 => (1 : ℝ)) ![0, 1 / 2, 1] = 1 / 2 := by
    unfold rmed
    refine le_antisymm
      (csInf_le ⟨0, fun _m hm => hm.1.1⟩ hmem) (le_csInf ⟨1 / 2, hmem⟩ ?_)
    rintro m ⟨hmI, hmL⟩
    by_contra hlt
    push Not at hlt
    unfold Low at hmL
    simp only [Finset.sum_filter, Fin.sum_univ_three] at hmL
    have h0 : (0 : ℝ) ≤ m := hmI.1
    have h1 : ¬ (1 / 2 : ℝ) ≤ m := not_le.2 hlt
    have h2 : ¬ (1 : ℝ) ≤ m := by linarith
    norm_num [h0, h1, h2] at hmL
  refine ⟨fun _ => zero_le_one,
    fun k => by fin_cases k <;> refine ⟨?_, ?_⟩ <;> norm_num,
    fun k x _hx => ?_, ⟨zero_le_one, le_rfl⟩, fun hV => ?_, hrmed, ?_⟩
  · show (if x = ![(0 : ℝ), 1 / 2, 1] k then (2 : ℝ)
        else if x = 1 then 1 else 0) ≤
        (if ![(0 : ℝ), 1 / 2, 1] k = ![(0 : ℝ), 1 / 2, 1] k then (2 : ℝ)
        else if ![(0 : ℝ), 1 / 2, 1] k = 1 then 1 else 0)
    rw [ite_eq_left rfl]
    split_ifs <;> norm_num
  · have hc := (hV (0 : Fin 3)).2
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [Matrix.cons_val_zero, smul_eq_mul] at hc
    norm_num at hc
  · rw [hrmed]
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num

end RetentionIdeal

end

#print axioms RetentionIdeal.sp_of_concave
#print axioms RetentionIdeal.voted_undefeated
#print axioms RetentionIdeal.voted_undefeated_witness
#print axioms RetentionIdeal.voted_undefeated_without_concavity_NEGATIVE
