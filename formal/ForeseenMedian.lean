import ConcavePeak
import ForeseenRate

/-! Stage 534: a foreseen majority rate.

Stage 525 finds a foreseen rate (the rate everyone anticipates is the rate the vote picks) when the vote map is
continuous or increasing. Stage 533 gives a majority winner on a grid. Here voters' values depend on the anticipated
rate `r`, and we ask for `r` equal to the winner.

(i) `fav_mono`: if a voter's value has strictly increasing differences in (anticipated rate, chosen design), every
    favourite rises weakly with the anticipated rate. This is the condition in a checkable form.
(ii) `foreseen_median`: if every favourite rises weakly with `r`, some `r` equals the lower median grid rate, and that
     median is a weighted median of favourites at `r`.
(iii) `foreseen_undefeated`: with concave values as well, that foreseen rate is beaten by no grid rate.

Status: PARTIAL. (i)-(iii) are PROVED, but (ii) and (iii) are conditional on the increasing-favourites
condition, a named hypothesis. That condition can FAIL for stage 524's values: stage 542 (`ForeseenCounter`)
gives a two-household counterexample with common beliefs and log utility; stage 550 (`ForeseenFixed`) uses
continuity of favourites instead. A foreseen rate without the condition is OPEN here. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenMedian
open DesignRule ConcavePeak

variable {D V : Type*} [LinearOrder D] [Fintype V]

/-- (i) Strictly increasing differences give increasing favourites. -/
theorem fav_mono {F : ℝ → D → ℝ}
    (hID : ∀ r r', r < r' → ∀ x y : D, x < y → F r' x - F r x < F r' y - F r y)
    {p : ℝ → D} (hp : ∀ r d, F r d ≤ F r (p r)) : Monotone p := by
  intro r r' hrr
  rcases hrr.lt_or_eq with h | h
  · by_contra hc
    have hlt : p r' < p r := not_le.1 hc
    have a := hID r r' h (p r') (p r) hlt
    have b := hp r (p r')
    have c := hp r' (p r)
    linarith
  · rw [h]

/-- (ii) Increasing favourites give a foreseen median rate. -/
theorem foreseen_median [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) {g : D → ℝ}
    (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {p : ℝ → V → D}
    (hp : ∀ k, MonotoneOn (fun r => p r k) (Icc 0 1)) :
    ∃ r ∈ Icc (0 : ℝ) 1, g (low w (p r)) = r ∧ Median w (p r) (low w (p r)) := by
  obtain ⟨r, hr, hfix⟩ := ForeseenRate.fixed_of_monotone (V := fun r => g (low w (p r)))
    (fun a ha b hb hab => hg (low_mono hw fun k => hp k ha hb hab)) (fun x _ => hgI _)
  exact ⟨r, hr, hfix, low_median hw (p r)⟩

/-- (iii) With concave values, the foreseen rate is beaten by no grid rate. -/
theorem foreseen_undefeated [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k)
    {g : D → ℝ} (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {F : ℝ → V → ℝ → ℝ}
    (hF : ∀ r k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (F r k)) {p : ℝ → V → D}
    (hfav : ∀ r k d, F r k (g d) ≤ F r k (g (p r k)))
    (hp : ∀ k, MonotoneOn (fun r => p r k) (Icc 0 1)) :
    ∃ r ∈ Icc (0 : ℝ) 1, g (low w (p r)) = r ∧ ∀ x : D, ∑ k, w k ≤
      2 * ∑ k ∈ Finset.univ.filter (fun k => F r k (g x) ≤ F r k (g (low w (p r)))), w k := by
  obtain ⟨r, hr, hfix, hmed⟩ := foreseen_median hw hg hgI hp
  exact ⟨r, hr, hfix, fun x => median_undefeated (U := fun k d => F r k (g d)) hw
    (fun k => singlePeaked_of_concave (hF r k) hg hgI (hfav r k)) hmed x⟩

/-- Witness: three grid designs at rates `0, 1/2, 1`, two voters of weight `1`
whose favourites are constantly designs `0` and `1` in the anticipated rate;
`foreseen_median` gives a foreseen median rate. -/
theorem foreseen_median_witness :
    ∃ (w : Fin 2 → ℝ) (g : Fin 3 → ℝ) (p : ℝ → Fin 2 → Fin 3),
      (∀ k, 0 ≤ w k) ∧ Monotone g ∧ (∀ d, g d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, MonotoneOn (fun r => p r k) (Set.Icc 0 1)) ∧
      ∃ r ∈ Set.Icc (0 : ℝ) 1, g (DesignRule.low w (p r)) = r ∧
        DesignRule.Median w (p r) (DesignRule.low w (p r)) := by
  have hg : Monotone (fun d : Fin 3 => (d : ℕ) / 2 : Fin 3 → ℝ) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hab
  have hgI : ∀ d : Fin 3, ((d : ℕ) / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro d
    fin_cases d <;> norm_num
  exact ⟨![1, 1], fun d => (d : ℕ) / 2, fun _ k => Fin.castLT k (by omega),
    fun k => by fin_cases k <;> norm_num, hg, hgI,
    fun k a _ b _ _ => le_rfl,
    foreseen_median (fun k => by fin_cases k <;> norm_num) hg hgI
      (fun k a _ b _ _ => le_rfl)⟩

/-- NEGATIVE: dropping the named hypothesis `hgI` (grid rates in `[0,1]`) by
shifting the grid to `2, 5/2, 3` in the same economy, no anticipated rate in
`[0,1]` can equal the median grid rate, so the conclusion fails. -/
theorem foreseen_median_NEGATIVE :
    ∃ (w : Fin 2 → ℝ) (g : Fin 3 → ℝ) (p : ℝ → Fin 2 → Fin 3),
      (∀ k, 0 ≤ w k) ∧ Monotone g ∧ ¬ (∀ d, g d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, MonotoneOn (fun r => p r k) (Set.Icc 0 1)) ∧
      ¬ ∃ r ∈ Set.Icc (0 : ℝ) 1, g (DesignRule.low w (p r)) = r ∧
        DesignRule.Median w (p r) (DesignRule.low w (p r)) := by
  have hg : Monotone (fun d : Fin 3 => (d : ℕ) / 2 + 2 : Fin 3 → ℝ) := by
    intro a b hab
    have h : ((a : ℕ) : ℝ) ≤ (b : ℕ) := by exact_mod_cast hab
    linarith
  refine ⟨![1, 1], fun d => (d : ℕ) / 2 + 2, fun _ k => Fin.castLT k (by omega),
    fun k => by fin_cases k <;> norm_num, hg, ?_,
    fun k a _ b _ _ => le_rfl, ?_⟩
  · intro h
    have := (h 0).2
    norm_num at this
  · rintro ⟨r, hr, hfix, -⟩
    have hge : (2 : ℝ) ≤ r := by
      rw [← hfix]
      show (2 : ℝ) ≤ ((DesignRule.low ![1, 1]
        ((fun _ k => Fin.castLT k (by omega) : ℝ → Fin 2 → Fin 3) r) : Fin 3) : ℕ) / 2 + 2
      have hnn : (0 : ℝ) ≤ ((DesignRule.low ![1, 1]
          ((fun _ k => Fin.castLT k (by omega) : ℝ → Fin 2 → Fin 3) r) : Fin 3) : ℕ) := by
        positivity
      linarith
    linarith [hr.2]

end ForeseenMedian

end

#print axioms ForeseenMedian.fav_mono
#print axioms ForeseenMedian.foreseen_median
#print axioms ForeseenMedian.foreseen_undefeated
#print axioms ForeseenMedian.foreseen_median_witness
#print axioms ForeseenMedian.foreseen_median_NEGATIVE
