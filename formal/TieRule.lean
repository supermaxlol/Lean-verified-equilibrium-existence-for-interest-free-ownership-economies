import UndefeatedUnique
import ForeseenFixed

/-! Stage 667: the exact-half tie in stage 524's pool vote, with a fixed tie rule (658's open item).

658 showed that, generically (no coalition holding exactly half the weight), 524's vote has a unique undefeated rate
and returns the foreseen rate. At the knife edge the undefeated rates form an interval and 653 used the rule "keep
the anticipated rate", which refers to anticipations. Here the tie rule is FIXED and anticipation-free:
"take the lowest undefeated rate" (`cselLow`).

(i)   `lmed_least`: if at least half the weight has favourite at or below `m`, then `lmed ≤ m` (550's lower median).
(ii)  `lowest_undefeated`: with strictly concave values (645 `holder_strict`), the undefeated rates have a least
      element and it is the lower weighted median `lmed` of the favourites, for ANY nonnegative weights, ties
      included (653: `lmed` is undefeated; 658: every undefeated rate is a median, hence `≥ lmed` by (i)).
(iii) `cselLow_eq`: so `cselLow = lmed w fav`.
(iv)  `foreseen_low`: with favourites continuous in the anticipated rate (550's hypothesis, 554/651), some anticipated
      rate `τ` satisfies `cselLow = τ` at the incomes it induces: the fixed tie rule returns the foreseen rate, ties
      included.

So 653's anticipation-dependent tie rule is not needed: the anticipation-free rule "lowest undefeated rate" gives a
foreseen rate for every weight vector. Any other fixed rule that picks a continuous selection works the same way;
the "highest undefeated rate" (upper median) is symmetric. Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set Finset
open scoped Classical

namespace TieRule
open ForeseenFixed UndefeatedUnique

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- (i) The lower median is at or below every rate that half the weight weakly undercuts. -/
theorem lmed_least {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) {m : ℝ}
    (hm : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k) : lmed w t ≤ m := by
  set S := univ.filter (fun k => t k ≤ m)
  have hS : S ∈ big w := mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hm⟩)
  have hne := big_ne hw hW hS
  have hle : lmed w t ≤ top t S := inf'_le (top t) hS
  rw [top, dite_eq_left hne] at hle
  exact hle.trans (sup'_le hne t fun k hk => (mem_filter.1 hk).2)

/-- The anticipation-free tie rule: the lowest undefeated rate. -/
def cselLow {Sx : Type*} [Fintype Sx] (δ : ι → ℝ) (π y y' : ι → Sx → ℝ) (w : ι → ℝ) : ℝ :=
  sInf {m | CombinedCycle.CUndef δ π y y' w m}

variable {Sx : Type*} [Fintype Sx]

omit [Nonempty ι] in
/-- (ii) The least undefeated rate is the lower weighted median, ties included. -/
theorem lowest_undefeated {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    (hdiff : ∀ k, ∃ s, 0 < π k s ∧ y k s ≠ y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k)) :
    IsLeast {m | CombinedCycle.CUndef δ π y y' w m} (lmed w fav) := by
  have hmI : lmed w fav ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨i, hi⟩ := lmed_mem hw hW fav
    rw [hi]; exact hfav i
  refine ⟨ForeseenUndefeated.foreseen_cundef hδ hπ hy hy' hw hfav hpk hmI (lmed_lower hw hW fav)
    (lmed_upper hw hW fav), fun m hm => ?_⟩
  have hmed := undefeated_median hw
    (fun k => BeliefVote.holder_strict (hδ k) (hπ k) (hy k) (hy' k) (hdiff k)) hfav hpk hm.1 hm.2
  exact lmed_least hw hW hmed.1

omit [Nonempty ι] in
/-- (iii) The tie rule returns the lower median. -/
theorem cselLow_eq {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    (hdiff : ∀ k, ∃ s, 0 < π k s ∧ y k s ≠ y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k)) :
    cselLow δ π y y' w = lmed w fav :=
  (lowest_undefeated hδ hπ hy hy' hdiff hw hW hfav hpk).csInf_eq

omit [Nonempty ι] in
/-- (iv) The fixed tie rule returns a foreseen rate, ties included. Incomes `Y τ`, `Y' τ` and favourites `f k τ`
are those induced by the anticipated rate `τ`. -/
theorem foreseen_low {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {Y Y' : ℝ → ι → Sx → ℝ} (hY : ∀ τ k s, 0 < Y τ k s) (hY' : ∀ τ k s, 0 < Y' τ k s)
    (hdiff : ∀ τ k, ∃ s, 0 < π k s ∧ Y τ k s ≠ Y' τ k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {f : ι → ℝ → ℝ} (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) (hI : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k τ ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (Y τ k) (Y' τ k) a ≤ CombinedCycle.VC (δ k) (π k) (Y τ k) (Y' τ k) (f k τ)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, cselLow δ π (Y τ) (Y' τ) w = τ := by
  obtain ⟨τ, hτ, hfix, -, -⟩ := foreseen_fixed hw hW hf hI
  refine ⟨τ, hτ, ?_⟩
  rw [cselLow_eq hδ hπ (hY τ) (hY' τ) (hdiff τ) hw hW (fun k => hI k τ hτ) (hpk τ hτ), hfix]

/-! ## Concrete witness and NEGATIVE for `foreseen_low`

One household and one state (`Fin 1`), `δ = 0`, `π = 1`, `w = 1`.
The witness takes constant incomes `Y = 1` (own) and `Y' = 2`
(pooled), so the favourite is constantly `1`: at rate `a` the
household gets `(1 - a) * 1 + a * 2 = 1 + a ≤ 2`. `foreseen_low`
is applied by name. The NEGATIVE keeps one household, `δ`, `π`
and `w`, but makes incomes and the favourite step at `τ = 1 / 2`:
for `τ < 1 / 2`, `Y = 1`, `Y' = 2` and the favourite is `1`; for
`τ ≥ 1 / 2`, `Y = 2`, `Y' = 1` and the favourite is `0`. Every
hypothesis except continuity of favourites is retained
(`hδ`, `hπ`, `hY`, `hY'`, `hdiff`, `hw`, `hW`, `hI`, `hpk`), the
named hypothesis `hf : ∀ k, ContinuousOn (f k) (Icc 0 1)` is
dropped — the step favourite jumps from `1` to `0`, so by the
intermediate value theorem it is not continuous on `Icc 0 1` —
and no foreseen rate exists: by `cselLow_eq` the rule returns the
favourite, which is `1` below `1 / 2` and `0` at or above it. -/

/-- Non-vacuity witness: `foreseen_low` applied by name to one
household with constant favourite `1`. -/
theorem foreseen_low_witness :
    ∃ τ ∈ Icc (0 : ℝ) 1,
      cselLow (fun _ : Fin 1 => (0 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
        ((fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) τ) ((fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) τ)
        (fun _ : Fin 1 => (1 : ℝ)) = τ :=
  foreseen_low (δ := fun _ : Fin 1 => (0 : ℝ)) (π := fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
    (Y := fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (Y' := fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (2 : ℝ))
    (w := fun _ : Fin 1 => (1 : ℝ)) (f := fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ))
    (fun _ => by norm_num) (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) (fun _ _ _ => by norm_num)
    (fun _ _ => ⟨0, one_pos, by norm_num⟩)
    (fun _ => zero_le_one) (by simp)
    (fun _ => continuousOn_const)
    (fun _ _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ _ a ha => by
      unfold CombinedCycle.VC
      simp only [Fin.sum_univ_one, one_mul, CombinedCycle.ut_zero,
        PoolVote.after]
      exact Real.log_le_log (by linarith [ha.1]) (by linarith [ha.2]))

/-- NEGATIVE: step favourite and step incomes as above. All
hypotheses of `foreseen_low` except `hf` are retained, `hf` is
dropped, and no foreseen rate exists. -/
theorem foreseen_low_hf_drop_NEGATIVE :
    (∀ k : Fin 1, -1 < (fun _ : Fin 1 => (0 : ℝ)) k) ∧
    (∀ k : Fin 1, ∀ s : Fin 1, 0 ≤ (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s) ∧
    (∀ τ : ℝ, ∀ k : Fin 1, ∀ s : Fin 1,
      0 < (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k s) ∧
    (∀ τ : ℝ, ∀ k : Fin 1, ∀ s : Fin 1,
      0 < (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k s) ∧
    (∀ τ : ℝ, ∀ k : Fin 1, ∃ s : Fin 1, 0 < (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s ∧
      (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k s ≠
        (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k s) ∧
    (∀ k : Fin 1, 0 ≤ (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    (0 : ℝ) < ∑ k : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) k ∧
    (∀ k : Fin 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      (fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k τ ∈ Icc (0 : ℝ) 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ k : Fin 1, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k) a ≤
        CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k)
          ((fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k τ)) ∧
    ¬ (∀ k : Fin 1, ContinuousOn
        ((fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k) (Icc (0 : ℝ) 1)) ∧
    ¬ ∃ τ ∈ Icc (0 : ℝ) 1,
      cselLow (fun _ : Fin 1 => (0 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
        ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ)
        ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ)
        (fun _ : Fin 1 => (1 : ℝ)) = τ := by
  have hδ : ∀ k : Fin 1, -1 < (fun _ : Fin 1 => (0 : ℝ)) k :=
    fun _ => by norm_num
  have hπ : ∀ k : Fin 1, ∀ s : Fin 1, 0 ≤ (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s :=
    fun _ _ => zero_le_one
  have hY : ∀ τ : ℝ, ∀ k : Fin 1, ∀ s : Fin 1,
      0 < (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k s :=
    fun τ _ _ => by
      show 0 < if τ < 1 / 2 then (1 : ℝ) else 2
      by_cases h : τ < 1 / 2
      · rw [ite_eq_left h]; norm_num
      · rw [ite_eq_right h]; norm_num
  have hY' : ∀ τ : ℝ, ∀ k : Fin 1, ∀ s : Fin 1,
      0 < (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k s :=
    fun τ _ _ => by
      show 0 < if τ < 1 / 2 then (2 : ℝ) else 1
      by_cases h : τ < 1 / 2
      · rw [ite_eq_left h]; norm_num
      · rw [ite_eq_right h]; norm_num
  have hdiff : ∀ τ : ℝ, ∀ k : Fin 1, ∃ s : Fin 1,
      0 < (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s ∧
      (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k s ≠
        (fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k s :=
    fun τ _ => ⟨0, one_pos, by
      by_cases h : τ < 1 / 2
      · simp only [ite_eq_left h]; norm_num
      · simp only [ite_eq_right h]; norm_num⟩
  have hw : ∀ k : Fin 1, 0 ≤ (fun _ : Fin 1 => (1 : ℝ)) k :=
    fun _ => zero_le_one
  have hW : (0 : ℝ) < ∑ k : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) k := by simp
  have hI : ∀ k : Fin 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      (fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k τ ∈ Icc (0 : ℝ) 1 :=
    fun _ τ _ => by
      by_cases h : τ < 1 / 2
      · simp only [ite_eq_left h]; exact ⟨by norm_num, by norm_num⟩
      · simp only [ite_eq_right h]; exact ⟨le_rfl, by norm_num⟩
  have hpk : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k : Fin 1, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k) a ≤
        CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (1 : ℝ) else 2) τ k)
          ((fun (τ : ℝ) (_ : Fin 1) (_ : Fin 1) => if τ < 1 / 2 then (2 : ℝ) else 1) τ k)
          ((fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k τ) :=
    fun τ _ _ a ha => by
      by_cases h : τ < 1 / 2
      · unfold CombinedCycle.VC
        simp only [Fin.sum_univ_one, one_mul, CombinedCycle.ut_zero,
          PoolVote.after, ite_eq_left h]
        exact Real.log_le_log (by linarith [ha.1]) (by linarith [ha.2])
      · unfold CombinedCycle.VC
        simp only [Fin.sum_univ_one, one_mul, CombinedCycle.ut_zero,
          PoolVote.after, ite_eq_right h]
        exact Real.log_le_log (by linarith [ha.1, ha.2])
          (by linarith [ha.1])
  refine ⟨hδ, hπ, hY, hY', hdiff, hw, hW, hI, hpk, ?_, ?_⟩
  · intro hf
    have hc := hf 0
    have hIV := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hc
    obtain ⟨τ, -, hfτ⟩ := hIV
      (show (1 / 2 : ℝ) ∈ Icc
          ((fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) 0 1)
          ((fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) 0 0) from
        ⟨by
          show (if (1 : ℝ) < 1 / 2 then (1 : ℝ) else 0) ≤ 1 / 2
          rw [ite_eq_right (by norm_num)]; norm_num,
         by
          show (1 / 2 : ℝ) ≤ if (0 : ℝ) < 1 / 2 then (1 : ℝ) else 0
          rw [ite_eq_left (by norm_num)]; norm_num⟩)
    by_cases h : τ < 1 / 2
    · simp only [ite_eq_left h] at hfτ; norm_num at hfτ
    · simp only [ite_eq_right h] at hfτ; norm_num at hfτ
  · rintro ⟨τ, hτ, hfix⟩
    have hcsel := cselLow_eq hδ hπ (hY τ) (hY' τ) (hdiff τ) hw hW
      (fun k => hI k τ hτ) (hpk τ hτ)
    rw [hcsel] at hfix
    obtain ⟨i, hi⟩ := lmed_mem hw hW
      (fun k => (fun (_ : Fin 1) (τ : ℝ) => if τ < 1 / 2 then (1 : ℝ) else 0) k τ)
    rw [hi] at hfix
    by_cases h : τ < 1 / 2
    · simp only [ite_eq_left h] at hfix; linarith
    · simp only [ite_eq_right h] at hfix; linarith

end TieRule

end

#print axioms TieRule.lowest_undefeated
#print axioms TieRule.cselLow_eq
#print axioms TieRule.foreseen_low
#print axioms TieRule.foreseen_low_witness
#print axioms TieRule.foreseen_low_hf_drop_NEGATIVE
