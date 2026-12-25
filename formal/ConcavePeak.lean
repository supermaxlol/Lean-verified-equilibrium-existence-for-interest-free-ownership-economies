import DesignRule

/-! Stage 533: concave voter values give a majority winner on a grid of rates.

**Status: PROVED.**

Stage 524 shows that each voter's expected value of the pooling rate is concave on `[0, 1]` (`VC_concave`), with
different beliefs and different CRRA. Stage 526 shows that single-peaked preferences over ordered designs have a
weighted median that no majority beats. This stage joins them.

(i) `singlePeaked_of_concave`: a concave function, read on any increasing grid inside `[0, 1]`, is single-peaked
    around its grid maximum.
(ii) `grid_favourite`: every voter has a favourite grid point.
(iii) `grid_condorcet`: with concave values, the weighted median of the grid favourites is beaten by no grid rate,
     by any majority of weight.
(iv) `uniform_grid`: the grid `i / n`, `i = 0..n`, satisfies the conditions.

Applied to 524: take `F k := VC (δ k) (π k) (y k) (y' k)` and `VC_concave`; see `CombinedGrid.lean`.

Limits: this stage compares grid rates only. The continuum statement (every rate in `[0, 1]` compared) is not
new: it is stage 494's `PoolVote.condorcet`, applied to 524 as `CombinedCycle.cundef_exists`. What this stage adds is
the link to stage 526's ordered-design rule (`DesignRule.median_undefeated`, `low`). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ConcavePeak
open DesignRule

variable {D V : Type*} [LinearOrder D] [Fintype V]

/-- (i) Concave on `[0, 1]` and read on an increasing grid gives single-peaked preferences. -/
theorem singlePeaked_of_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {g : D → ℝ}
    (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {p : D} (hp : ∀ d, f (g d) ≤ f (g p)) :
    SinglePeaked (fun d => f (g d)) p := by
  constructor
  · intro a b hab hbp
    have hz : g b ∈ segment ℝ (g a) (g p) := by
      rw [segment_eq_Icc (hg (hab.trans hbp))]; exact ⟨hg hab, hg hbp⟩
    have h := hf.ge_on_segment (hgI a) (hgI p) hz
    rw [min_eq_left (hp a)] at h
    exact h
  · intro a b hpb hba
    have hz : g b ∈ segment ℝ (g p) (g a) := by
      rw [segment_eq_Icc (hg (hpb.trans hba))]; exact ⟨hg hpb, hg hba⟩
    have h := hf.ge_on_segment (hgI p) (hgI a) hz
    rw [min_eq_right (hp a)] at h
    exact h

omit [LinearOrder D] in
/-- (ii) A favourite grid point exists. -/
theorem grid_favourite [Fintype D] [Nonempty D] (f : ℝ → ℝ) (g : D → ℝ) :
    ∃ p : D, ∀ d, f (g d) ≤ f (g p) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset D) (fun d => f (g d))
    Finset.univ_nonempty
  exact ⟨p, fun d => hp d (Finset.mem_univ _)⟩

/-- (iii) Concave values: the median of grid favourites is beaten by no grid rate. -/
theorem grid_condorcet [Fintype D] [Nonempty D] {F : V → ℝ → ℝ}
    (hF : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (F k)) {g : D → ℝ} (hg : Monotone g)
    (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ m : D, ∀ x : D,
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => F k (g x) ≤ F k (g m)), w k := by
  choose p hp using fun k => grid_favourite (D := D) (F k) g
  refine ⟨low w p, fun x => ?_⟩
  exact median_undefeated (U := fun k d => F k (g d)) hw
    (fun k => singlePeaked_of_concave (hF k) hg hgI (hp k)) (low_median hw p) x

/-- The uniform grid `i / n`. -/
def grid (n : ℕ) (i : Fin (n + 1)) : ℝ := ((i : ℕ) : ℝ) / n

/-- (iv) The uniform grid is increasing and lies in `[0, 1]`. -/
theorem uniform_grid {n : ℕ} (hn : 0 < n) :
    Monotone (grid n) ∧ ∀ i, grid n i ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hn'.le, fun i => ⟨?_, ?_⟩⟩
  · exact div_nonneg (Nat.cast_nonneg _) hn'.le
  · rw [grid, div_le_one hn']
    exact_mod_cast Nat.lt_succ_iff.1 i.isLt

/-- Witness: three grid designs at rates `0, 1/2, 1`, two voters of weight `1`
with concave quadratic values peaked at `0` and `1`; `grid_condorcet` gives
a grid rate beaten by no majority. -/
theorem grid_condorcet_witness :
    ∃ (F : Fin 2 → ℝ → ℝ) (g : Fin 3 → ℝ) (w : Fin 2 → ℝ),
      (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (F k)) ∧ Monotone g ∧
      (∀ d, g d ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, 0 ≤ w k) ∧
      ∃ m : Fin 3, ∀ x : Fin 3,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => F k (g x) ≤ F k (g m)), w k := by
  have hconc : ∀ c : ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => -((t - c) ^ 2)) := by
    intro c
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hkey : -((a * x + b * y - c) ^ 2)
        = a * (-(x - c) ^ 2) + b * (-(y - c) ^ 2) + a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    linarith [hkey, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hg : Monotone (fun d : Fin 3 => (d : ℕ) / 2 : Fin 3 → ℝ) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hab
  have hgI : ∀ d : Fin 3, ((d : ℕ) / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro d
    fin_cases d <;> norm_num
  exact ⟨fun k t => -((t - ![0, 1] k) ^ 2), fun d => (d : ℕ) / 2, ![1, 1],
    fun k => hconc _, hg, hgI, fun k => by fin_cases k <;> norm_num,
    grid_condorcet (fun k => hconc _) hg hgI (fun k => by fin_cases k <;> norm_num)⟩

/-- NEGATIVE: dropping the named hypothesis `hw` (nonnegative weights) with
weights `(-1, 0)` in the same grid economy, no grid rate is undefeated:
against itself the inequality would read `-1 ≤ -2`. -/
theorem grid_condorcet_NEGATIVE :
    ∃ (F : Fin 2 → ℝ → ℝ) (g : Fin 3 → ℝ) (w : Fin 2 → ℝ),
      (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (F k)) ∧ Monotone g ∧
      (∀ d, g d ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ (∀ k, 0 ≤ w k) ∧
      ¬ ∃ m : Fin 3, ∀ x : Fin 3,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => F k (g x) ≤ F k (g m)), w k := by
  have hconc : ∀ c : ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => -((t - c) ^ 2)) := by
    intro c
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hkey : -((a * x + b * y - c) ^ 2)
        = a * (-(x - c) ^ 2) + b * (-(y - c) ^ 2) + a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    linarith [hkey, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hg : Monotone (fun d : Fin 3 => (d : ℕ) / 2 : Fin 3 → ℝ) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hab
  have hgI : ∀ d : Fin 3, ((d : ℕ) / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro d
    fin_cases d <;> norm_num
  refine ⟨fun k t => -((t - ![0, 1] k) ^ 2), fun d => (d : ℕ) / 2, ![-1, 0],
    fun k => hconc _, hg, hgI, fun h => by have := h 0; norm_num at this, ?_⟩
  rintro ⟨m, hm⟩
  have h := hm m
  rw [Finset.filter_true_of_mem (fun k _ => le_rfl)] at h
  simp [Fin.sum_univ_two] at h

end ConcavePeak

end

#print axioms ConcavePeak.singlePeaked_of_concave
#print axioms ConcavePeak.grid_condorcet
#print axioms ConcavePeak.uniform_grid
#print axioms ConcavePeak.grid_condorcet_witness
#print axioms ConcavePeak.grid_condorcet_NEGATIVE
