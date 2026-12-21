import RetentionIdeal

/-! Stage 755: the median retention vote is strategy-proof (711's open item "strategic voting"; T6 of
CLOSE_PLAN_2).

712 chooses the retention rate as the lowest weighted median `rmed w t` of reported ideal rates `t_k ∈ [0, 1]`.
723/745 derive single-peaked preferences over the rate. Here: no household gains by misreporting.
(i)  `rmed_strategyproof`: for any household `i` whose preference is single-peaked at its true ideal `t_i` (in 712's
     sense), and any report `r ∈ [0, 1]`, the median under the report is weakly worse for `i` than the truthful
     median. The proof is the standard one: if the truthful median `m` is below `t_i`, `m` stays a lower point after
     any report, so the median can only fall; if `m` is above `t_i`, every lower point after the report is at least
     `max(m', t_i)`, so the median can only rise. Either way it moves away from `t_i`.
(ii) `concave_strategyproof`: the same for households whose value of the retention rate is concave on `[0, 1]` with
     maximum at `t_i` (723/745's setting, through 712's `sp_of_concave`). So 711/712's voted retention is the outcome
     of truthful voting, and truth-telling is a weakly dominant strategy.
Not claimed: coalitional manipulation (a group misreporting together); strict incentives (ties allowed);
single-peakedness beyond 745's setting (T5).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace MedianStrategyProof
open ControlVotesForeseen SelectProfile RetentionVote RetentionIdeal

variable {ι : Type*} [Fintype ι]

lemma low_mono_set {w t t' : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {m m' : ℝ}
    (hsub : ∀ k, t k ≤ m → t' k ≤ m') (h : Low w t m) : Low w t' m' := by
  unfold Low at *
  have hs : univ.filter (fun k => t k ≤ m) ⊆ univ.filter (fun k => t' k ≤ m') := fun k hk =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub k (Finset.mem_filter.1 hk).2⟩
  have := sum_le_sum_of_subset_of_nonneg hs fun k _ _ => hw k
  linarith

lemma rmed_le {w t : ι → ℝ} (_hw : ∀ k, 0 ≤ w k) (_ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) {m : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (hl : Low w t m) : rmed w t ≤ m :=
  csInf_le (bdd (w := w) (t := t)) ⟨hm, hl⟩

/-- (i) Misreporting never helps under single-peaked preferences. -/
theorem rmed_strategyproof {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (i : ι) {U : ℝ → ℝ} (hsp : ∀ a b, (t i ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t i) → U b ≤ U a)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    U (rmed w (Function.update t i r)) ≤ U (rmed w t) := by
  set t' := Function.update t i r
  have ht' : ∀ k, t' k ∈ Icc (0 : ℝ) 1 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [t', hr]
    · simp [t', hk, ht k]
  set m := rmed w t
  set m' := rmed w t'
  have hm := rmed_mem hw ht
  have hm' := rmed_mem hw ht'
  rcases lt_trichotomy m (t i) with h | h | h
  · -- m below the peak: m is still a lower point, so m' ≤ m
    have hl : Low w t' m := low_mono_set hw (fun k hk => by
      by_cases hki : k = i
      · subst hki; exact absurd hk (not_le.2 h)
      · simpa [t', hki] using hk) (rmed_low hw ht)
    have : m' ≤ m := rmed_le hw ht' hm hl
    exact hsp m m' (Or.inr ⟨this, h.le⟩)
  · rcases le_total m m' with h2 | h2
    · exact hsp m m' (Or.inl ⟨h.symm.le, h2⟩)
    · exact hsp m m' (Or.inr ⟨h2, h.le⟩)
  · -- m above the peak: every lower point after the report is ≥ m
    have hc : m ≤ max m' (t i) := by
      refine rmed_le hw ht ⟨le_trans hm'.1 (le_max_left _ _), max_le hm'.2 (ht i).2⟩ ?_
      refine low_mono_set hw (fun k hk => ?_) (rmed_low hw ht')
      by_cases hki : k = i
      · subst hki; exact le_max_right _ _
      · exact le_trans (by simpa [t', hki] using hk) (le_max_left _ _)
    have : m ≤ m' := by
      rcases le_total m' (t i) with h3 | h3
      · rw [max_eq_right h3] at hc; exact absurd hc (not_le.2 h)
      · rwa [max_eq_left h3] at hc
    exact hsp m m' (Or.inl ⟨h.le, this⟩)

/-- (ii) With concave values maximised at the true ideal rate, truth-telling is weakly dominant. -/
theorem concave_strategyproof {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {Vk : ι → ℝ → ℝ} {tk : ι → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k)) (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) (i : ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Vk i (rmed w (Function.update tk i r)) ≤ Vk i (rmed w tk) := by
  have hsp := sp_of_concave hV ht hmax i
  have ht' : ∀ k, Function.update tk i r k ∈ Icc (0 : ℝ) 1 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [hr]
    · simp [hk, ht k]
  have h := rmed_strategyproof (w := w) (t := tk) (U := fun y => Vk i (cl y)) (r := r) hw ht i hsp hr
  simp only [cl_of_mem (rmed_mem hw ht), cl_of_mem (rmed_mem hw ht')] at h
  exact h


/-- Witness: two voters (`Fin 2`) with weights `![1, 1]` and ideal
rates `![0, 1]`; voter `0`, whose utility `U a = -|a|` is
single-peaked at its true ideal `0`, reports `r = 1` instead.
`rmed_strategyproof` applied by name gives that the median under
the misreport is weakly worse for voter `0` than the truthful
median. -/
theorem rmed_strategyproof_witness :
    (fun a : ℝ => -|a|)
        (rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
          (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1)) ≤
      (fun a : ℝ => -|a|)
        (rmed (![(1 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 1] : Fin 2 → ℝ)) := by
  have hw : ∀ k : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) k := by
    intro k
    fin_cases k
    · exact zero_le_one
    · exact zero_le_one
  have ht : ∀ k : Fin 2, (![(0 : ℝ), 1] : Fin 2 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
    intro k
    fin_cases k
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hsp : ∀ a b : ℝ,
      ((![(0 : ℝ), 1] : Fin 2 → ℝ) 0 ≤ a ∧ a ≤ b) ∨
        (b ≤ a ∧ a ≤ (![(0 : ℝ), 1] : Fin 2 → ℝ) 0) →
      (fun x : ℝ => -|x|) b ≤ (fun x : ℝ => -|x|) a := by
    intro a b hab
    show -|b| ≤ -|a|
    rcases hab with ⟨ha, hab⟩ | ⟨hba, ha⟩
    · simp only [Matrix.cons_val_zero] at ha
      exact neg_le_neg (by
        rw [abs_of_nonneg ha]
        exact le_trans hab (le_abs_self b))
    · simp only [Matrix.cons_val_zero] at ha
      exact neg_le_neg (by
        rw [abs_of_nonpos ha]
        exact le_trans (neg_le_neg hba) (neg_le_abs b))
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  show -|rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
          (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1)| ≤
      -|rmed (![(1 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 1] : Fin 2 → ℝ)|
  -- `rmed_strategyproof` is stated for a generic `ι` with no
  -- `DecidableEq ι` instance, so its `Function.update` uses
  -- `Classical.propDecidable`, while the witness goal above, at
  -- concrete `Fin 2`, uses `instDecidableEqFin`; the two updates
  -- are equal by funext but not definitionally, so transport the
  -- goal along that equality before applying the headline.
  have hupd : Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1
      = @Function.update (Fin 2) (fun a => ℝ)
          (fun a b => Classical.propDecidable (a = b))
          (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1 := by
    funext k
    -- `simp [Function.update, hk]` reduces both updates without
    -- synthesising a `DecidableEq (Fin 2)` instance, so it works
    -- for the `Classical.propDecidable` update as well (whereas
    -- `rw [Function.update_self]` synthesises `instDecidableEqFin`
    -- and fails to match, and `Function.update_noteq` does not
    -- exist in this Mathlib -- it is `Function.update_of_ne`).
    by_cases hk : k = 0 <;> simp [Function.update, hk]
  rw [hupd]
  exact rmed_strategyproof (ι := Fin 2) (w := (![(1 : ℝ), 1] : Fin 2 → ℝ))
    (t := (![(0 : ℝ), 1] : Fin 2 → ℝ)) (U := fun a : ℝ => -|a|) (r := (1 : ℝ))
    hw ht (0 : Fin 2) hsp hr

/-- NEGATIVE: dropping the named hypothesis `hsp` (single-peaked
preferences at the true ideal) of `rmed_strategyproof` in the
same two-voter model, with utility `U a = a` instead of `-|a|`
(weights `![1, 1]`, ideals `![0, 1]`, voter `0` reporting `1`
retained): voter `0` strictly gains by misreporting, since the
truthful median is at most `0` (half the weight has ideal at or
below `0`) while the median after the report `![1, 1]` is at
least `1`. So the strategy-proofness conclusion fails without
single-peakedness at the true ideal. -/
theorem rmed_strategyproof_without_single_peaked_NEGATIVE :
    ¬ (fun a : ℝ => a)
        (rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
          (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1)) ≤
      (fun a : ℝ => a)
        (rmed (![(1 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 1] : Fin 2 → ℝ)) := by
  have hw : ∀ k : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) k := by
    intro k
    fin_cases k
    · exact zero_le_one
    · exact zero_le_one
  have ht : ∀ k : Fin 2, (![(0 : ℝ), 1] : Fin 2 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
    intro k
    fin_cases k
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have ht' : ∀ k : Fin 2,
      Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1 k ∈ Icc (0 : ℝ) 1 := by
    intro k
    fin_cases k
    · show (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
    · show (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
  have htot : ∑ k : Fin 2, (![(1 : ℝ), 1] : Fin 2 → ℝ) k = 2 := by
    rw [Fin.sum_univ_two]
    norm_num
  have htruth : rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
      (![(0 : ℝ), 1] : Fin 2 → ℝ) ≤ 0 := by
    refine rmed_le hw ht ⟨le_rfl, zero_le_one⟩ ?_
    have hge : (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter
        (fun k : Fin 2 => (![(0 : ℝ), 1] : Fin 2 → ℝ) k ≤ 0),
        (![(1 : ℝ), 1] : Fin 2 → ℝ) k :=
      Finset.single_le_sum
        (s := Finset.univ.filter
          (fun k : Fin 2 => (![(0 : ℝ), 1] : Fin 2 → ℝ) k ≤ 0))
        (f := (![(1 : ℝ), 1] : Fin 2 → ℝ)) (a := (0 : Fin 2))
        (fun k _ => hw k)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (0 : Fin 2), by simp⟩)
    unfold Low
    rw [htot]
    linarith
  have hrep : (1 : ℝ) ≤ rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
      (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1) := by
    by_contra hlt
    push Not at hlt
    have hLow := rmed_low hw ht'
    unfold Low at hLow
    rw [htot] at hLow
    have hupd : ∀ k : Fin 2,
        Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1 k = 1 := by
      intro k
      fin_cases k
      · exact Function.update_self _ _ _
      · exact rfl
    have hempty : Finset.univ.filter
        (fun k : Fin 2 =>
          Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1 k ≤
            rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
              (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1)) =
        ∅ :=
      Finset.filter_false_of_mem fun k _ hk => by
        rw [hupd k] at hk
        linarith
    rw [hempty] at hLow
    norm_num at hLow
  intro hle
  change rmed (![(1 : ℝ), 1] : Fin 2 → ℝ)
      (Function.update (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 1) ≤
    rmed (![(1 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 1] : Fin 2 → ℝ) at hle
  linarith

end MedianStrategyProof

end

#print axioms MedianStrategyProof.rmed_strategyproof
#print axioms MedianStrategyProof.concave_strategyproof
#print axioms MedianStrategyProof.rmed_strategyproof_witness
#print axioms MedianStrategyProof.rmed_strategyproof_without_single_peaked_NEGATIVE
