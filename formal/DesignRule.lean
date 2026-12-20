import Mathlib

/-! Stage 526: when majority voting over three or more designs has a winner.

Stage 521 shows that, with different beliefs, every mixture of three designs can be beaten by a two-thirds
majority. Here the designs are ordered on a line (for example by the share paid to outside claimants) and each
voter's preference is single-peaked: it rises up to the voter's favourite design and falls after it.

(i) `low_median`, `median_exists`: the lower weighted median of the favourites is a weighted median;
    `low_mono`: it rises weakly when every favourite rises.
(ii) `median_undefeated`: the weighted median is beaten by no design, by any majority of weight.
(iii) `beats_iff`: no design strictly beats the median.

Limits: single-peakedness is an assumption about preferences; stage 521's preferences are not single-peaked. Ties
are counted for the median. Designs are finite and ordered. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace DesignRule

variable {D V : Type*} [LinearOrder D] [Fintype V]

/-- Single-peaked preferences with favourite `p`. -/
def SinglePeaked (U : D → ℝ) (p : D) : Prop :=
  (∀ a b, a ≤ b → b ≤ p → U a ≤ U b) ∧ (∀ a b, p ≤ b → b ≤ a → U a ≤ U b)

/-- A weighted median of the favourites. -/
def Median (w : V → ℝ) (p : V → D) (m : D) : Prop :=
  ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => p k ≤ m), w k ∧
    ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => m ≤ p k), w k

/-- Designs whose lower set holds at least half the weight. -/
def G (w : V → ℝ) (p : V → D) (m : D) : Prop :=
  ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => p k ≤ m), w k

theorem G_nonempty [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) (p : V → D) :
    (Finset.univ.filter (G w p)).Nonempty := by
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image (Finset.univ : Finset D) id Finset.univ_nonempty
  refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  have e : Finset.univ.filter (fun k => p k ≤ t) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ => ht (p k) (Finset.mem_univ _)
  show ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => p k ≤ t), w k
  rw [e]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k]

/-- The lowest design whose lower set holds half the weight (the lower weighted median). -/
def low [Fintype D] [Nonempty D] (w : V → ℝ) (p : V → D) : D :=
  if h : (Finset.univ.filter (G w p)).Nonempty then (Finset.univ.filter (G w p)).min' h
  else Classical.arbitrary D

theorem low_spec [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) (p : V → D) :
    G w p (low w p) ∧ ∀ m', G w p m' → low w p ≤ m' := by
  have hne := G_nonempty hw p
  unfold low
  rw [dite_eq_left hne]
  exact ⟨(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun m' h' =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩

/-- (i) The lower weighted median is a weighted median. -/
theorem low_median [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) (p : V → D) :
    Median w p (low w p) := by
  obtain ⟨hmG, hmin⟩ := low_spec hw p
  set m := low w p
  refine ⟨hmG, ?_⟩
  have hsplit : ∑ k, w k = ∑ k ∈ Finset.univ.filter (fun k => p k < m), w k
      + ∑ k ∈ Finset.univ.filter (fun k => m ≤ p k), w k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => p k < m)]
    congr 1
    exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hlow : ∑ k, w k < 2 * ∑ k ∈ Finset.univ.filter (fun k => p k < m), w k := by linarith
  have hlne : (Finset.univ.filter (fun k => p k < m)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hlow
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k]
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image _ p hlne
  have hk0m : p k0 < m := (Finset.mem_filter.1 hk0).2
  have heq : Finset.univ.filter (fun k => p k ≤ p k0) = Finset.univ.filter (fun k => p k < m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact lt_of_le_of_lt h hk0m
    · intro h; exact hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hG0 : G w p (p k0) := by
    show ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => p k ≤ p k0), w k
    rw [heq]; exact hlow.le
  exact absurd (hmin _ hG0) (not_le.2 hk0m)

/-- A weighted median exists. -/
theorem median_exists [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) (p : V → D) :
    ∃ m, Median w p m :=
  ⟨low w p, low_median hw p⟩

/-- Raising every favourite weakly raises the lower median. -/
theorem low_mono [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) {p q : V → D}
    (hpq : ∀ k, p k ≤ q k) : low w p ≤ low w q := by
  obtain ⟨hq, -⟩ := low_spec hw q
  refine (low_spec hw p).2 _ ?_
  have hsub : Finset.univ.filter (fun k => q k ≤ low w q)
      ⊆ Finset.univ.filter (fun k => p k ≤ low w q) := fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hpq k).trans hk
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
  unfold G at hq ⊢
  linarith

/-- (ii) The median is beaten by no design. -/
theorem median_undefeated {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) {p : V → D} {U : V → D → ℝ}
    (hU : ∀ k, SinglePeaked (U k) (p k)) {m : D} (hm : Median w p m) (x : D) :
    ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => U k x ≤ U k m), w k := by
  rcases lt_trichotomy x m with h | h | h
  · refine le_trans hm.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun k _ _ => hw k) zero_le_two)
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hU k).1 x m h.le hk'⟩
  · subst h
    have e : Finset.univ.filter (fun k => U k x ≤ U k x) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => le_rfl
    rw [e]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k]
  · refine le_trans hm.1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun k _ _ => hw k) zero_le_two)
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hU k).2 x m hk' h.le⟩

/-- (iii) No design wins a strict majority of weight against the median. -/
theorem beats_iff {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) {p : V → D} {U : V → D → ℝ}
    (hU : ∀ k, SinglePeaked (U k) (p k)) {m : D} (hm : Median w p m) (x : D) :
    ¬ (∑ k, w k < 2 * ∑ k ∈ Finset.univ.filter (fun k => U k m < U k x), w k) := by
  intro hc
  have h1 := median_undefeated hw hU hm x
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => U k m < U k x) w
  have e : Finset.univ.filter (fun k => ¬ U k m < U k x)
      = Finset.univ.filter (fun k => U k x ≤ U k m) := by
    ext k; simp
  rw [e] at hsplit
  linarith

/-- Witness: two voters of weight `1` with favourites `0` and `2` on the real
line, quadratic single-peaked values, and median `0`; `median_undefeated`
applies against the rival design `1`. -/
theorem median_undefeated_witness :
    ∃ (w : Fin 2 → ℝ) (p : Fin 2 → ℝ) (U : Fin 2 → ℝ → ℝ) (m x : ℝ),
      (∀ k, 0 ≤ w k) ∧ (∀ k, SinglePeaked (U k) (p k)) ∧ Median w p m ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => U k x ≤ U k m), w k := by
  have hsp : ∀ k : Fin 2, SinglePeaked (fun d => -((d - ![0, 2] k) ^ 2)) (![0, 2] k) := by
    intro k
    constructor
    · intro a b hab hbp
      show -((a - ![0, 2] k) ^ 2) ≤ -((b - ![0, 2] k) ^ 2)
      have h : (b - ![0, 2] k) ^ 2 ≤ (a - ![0, 2] k) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hbp) (sub_nonneg.2 hab)]
      linarith
    · intro a b hpb hba
      show -((a - ![0, 2] k) ^ 2) ≤ -((b - ![0, 2] k) ^ 2)
      have h : (b - ![0, 2] k) ^ 2 ≤ (a - ![0, 2] k) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hpb) (sub_nonneg.2 hba)]
      linarith
  have hmed : Median ![1, 1] ![0, 2] 0 := by
    constructor
    · have e : Finset.univ.filter (fun k => ![0, 2] k ≤ (0 : ℝ)) = {0} := by
        ext k; fin_cases k <;> simp
      rw [e]; simp [Fin.sum_univ_two]; norm_num
    · have e : Finset.univ.filter (fun k => (0 : ℝ) ≤ ![0, 2] k) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [e]; simp [Fin.sum_univ_two]; norm_num
  exact ⟨![1, 1], ![0, 2], fun k d => -((d - ![0, 2] k) ^ 2), 0, 1,
    fun k => by fin_cases k <;> norm_num, hsp, hmed,
    median_undefeated (fun k => by fin_cases k <;> norm_num) hsp hmed 1⟩

/-- NEGATIVE: dropping the named hypothesis `hU` (single-peakedness), with the
same weights, favourites and median but values `U k d = d`, the rival `10`
beats the median `0`: the undefeated inequality fails. -/
theorem median_undefeated_NEGATIVE :
    ∃ (w : Fin 2 → ℝ) (p : Fin 2 → ℝ) (U : Fin 2 → ℝ → ℝ) (m x : ℝ),
      (∀ k, 0 ≤ w k) ∧ ¬ (∀ k, SinglePeaked (U k) (p k)) ∧ Median w p m ∧
      ¬ ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => U k x ≤ U k m), w k := by
  have hmed : Median ![1, 1] ![0, 2] 0 := by
    constructor
    · have e : Finset.univ.filter (fun k => ![0, 2] k ≤ (0 : ℝ)) = {0} := by
        ext k; fin_cases k <;> simp
      rw [e]; simp [Fin.sum_univ_two]; norm_num
    · have e : Finset.univ.filter (fun k => (0 : ℝ) ≤ ![0, 2] k) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [e]; simp [Fin.sum_univ_two]; norm_num
  refine ⟨![1, 1], ![0, 2], fun _ d => d, 0, 10,
    fun k => by fin_cases k <;> norm_num, ?_, hmed, ?_⟩
  · intro h
    have h2 := (h 0).2 10 1 (by norm_num) (by norm_num)
    norm_num at h2
  · have e : Finset.univ.filter (fun k => (fun _ d => d) k 10 ≤ (fun _ d => d) k 0)
        = (∅ : Finset (Fin 2)) := by
      ext k; fin_cases k <;> simp
    rw [e]; simp [Fin.sum_univ_two]; norm_num

end DesignRule

end

#print axioms DesignRule.median_exists
#print axioms DesignRule.median_undefeated
#print axioms DesignRule.beats_iff
#print axioms DesignRule.low_mono
#print axioms DesignRule.median_undefeated_witness
#print axioms DesignRule.median_undefeated_NEGATIVE
