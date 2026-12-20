import ForeseenPoolCRRA

/-! Stage 653: the foreseen pooling rate of stage 652 is an undefeated choice in stage 524's own vote.

Stage 524's pool vote picks (`csel`) a rate that no rival defeats under weights `w` (`CUndef`). Stage 652 finds a
rate `τ` that is a weighted median of the favourites of households anticipating `τ`. Here:

(i)   `concave_between`: a concave value on `[0, 1]` with its peak at `t` is at least as high at `m` as at `x`
      whenever `m` lies between `t` and `x`.
(ii)  `median_undefeated`: ANY weighted median of the favourites (not only a favourite itself, as in 494's
      `condorcet`) is undefeated: for every rival `x`, the households whose favourite lies on the far side of the
      median from `x` hold at least half the weight and weakly prefer the median.
(iii) `foreseen_cundef`: hence the 652 rate satisfies `CUndef` at the incomes it induces; it is one of the choices
      524's vote may return, so with the selection rule that keeps an anticipated undefeated rate whenever there is
      one, the anticipated rate is the voted rate.

Limit: 524's `csel` is an arbitrary fixed choice among undefeated rates; when several rates are undefeated (an even
split), it may pick another. The rule above (prefer the anticipated rate among undefeated ones) closes this.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set Finset

namespace ForeseenUndefeated

/-- (i) Between the peak and a rival, a concave value is at least the rival's value. -/
theorem concave_between {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Icc (0 : ℝ) 1) V) {t m x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hpk : V x ≤ V t)
    (hm : m ∈ uIcc t x) : V x ≤ V m := by
  rcases le_total t x with h | h
  · rw [uIcc_of_le h] at hm
    have := hV.min_le_of_mem_Icc ht hx hm
    rwa [min_eq_right hpk] at this
  · rw [uIcc_of_ge h] at hm
    have := hV.min_le_of_mem_Icc hx ht hm
    rwa [min_eq_left hpk] at this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- (ii) Every weighted median of favourites is undefeated under concave values. -/
theorem median_undefeated {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {V : ι → ℝ → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (V k)) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, V k x ≤ V k (t k)) {m : ℝ}
    (hlo : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k)
    (hhi : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m ≤ t k), w k) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => V k x ≤ V k m), w k := by
  intro x hx
  have mono : ∀ Q : ι → Prop, [DecidablePred Q] → (∀ k, Q k → V k x ≤ V k m) →
      ∑ k ∈ univ.filter Q, w k ≤ ∑ k ∈ univ.filter (fun k => V k x ≤ V k m), w k := by
    intro Q _ hQ
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hw k)
    rw [mem_filter] at hk ⊢
    exact ⟨mem_univ _, hQ k hk.2⟩
  rcases le_total m x with hmx | hxm
  · refine hlo.trans (mul_le_mul_of_nonneg_left (mono _ fun k hk => ?_) zero_le_two)
    exact concave_between (hV k) (ht k) hx (hpk k x hx) (Set.mem_uIcc.2 (Or.inl ⟨hk, hmx⟩))
  · refine hhi.trans (mul_le_mul_of_nonneg_left (mono _ fun k hk => ?_) zero_le_two)
    exact concave_between (hV k) (ht k) hx (hpk k x hx) (Set.mem_uIcc.2 (Or.inr ⟨hxm, hk⟩))

omit [DecidableEq ι] in
/-- (iii) The foreseen rate is undefeated in 524's pool vote at the incomes it induces. -/
theorem foreseen_cundef {Sx : Type*} [Fintype Sx] {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hlo : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => fav k ≤ τ), w k)
    (hhi : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => τ ≤ fav k), w k) :
    CombinedCycle.CUndef δ π y y' w τ :=
  ⟨hτ, median_undefeated hw (fun k => CombinedCycle.VC_concave (hδ k) (hπ k) (hy k) (hy' k)) hfav hpk hlo hhi⟩

/-! ## Concrete witness and NEGATIVE for `foreseen_cundef`

One household and one state (`Fin 1` throughout), `δ = 0`, beliefs
`π = 1`, weight `w = 1`, favourite and anticipated rate `fav = τ = 1`.
The witness has own income `y = 1` and pooled income `y' = 2`, so the
value `log (1 + t)` peaks at the favourite `1`. The NEGATIVE swaps
the incomes (`y = 2`, `y' = 1`, value `log (2 - t)`) and drops the
named hypothesis `hpk` (the favourite is a peak); every other
hypothesis is retained, but the rate `1` is defeated by the rival `0`. -/

/-- Non-vacuity witness. Every hypothesis of `foreseen_cundef` holds
for the one-household model above, and the headline is applied by name. -/
theorem foreseen_cundef_witness :
    CombinedCycle.CUndef (fun _ : Fin 1 => (0 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) 1 := by
  have hVC : ∀ t : ℝ, CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) t
      = Real.log (1 + t) := by
    intro t
    unfold CombinedCycle.VC
    simp only [Fin.sum_univ_one, CombinedCycle.ut_zero, PoolVote.after, one_mul]
    congr 1
    ring
  have hfilter1 : Finset.univ.filter (fun k : Fin 1 => (fun _ => (1 : ℝ)) k ≤ 1)
      = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => le_rfl)
  have hfilter2 : Finset.univ.filter (fun k : Fin 1 => (1 : ℝ) ≤ (fun _ => (1 : ℝ)) k)
      = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => le_rfl)
  refine foreseen_cundef (ι := Fin 1) (Sx := Fin 1) (δ := fun _ => 0)
    (fun _ => by norm_num) (π := fun _ _ => 1) (y := fun _ _ => 1) (y' := fun _ _ => 2)
    (fun _ _ => zero_le_one) (fun _ _ => one_pos) (fun _ _ => by norm_num)
    (w := fun _ => 1) (fun _ => zero_le_one) (fav := fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) ?_ (τ := 1) ⟨zero_le_one, le_rfl⟩ ?_ ?_
  · intro k a ha
    show CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) a
      ≤ CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) 1
    rw [hVC, hVC]
    exact Real.log_le_log (by linarith [ha.1]) (by linarith [ha.2])
  · show (∑ k : Fin 1, (fun _ => (1 : ℝ)) k)
        ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => (fun _ => (1 : ℝ)) k ≤ 1), (fun _ => (1 : ℝ)) k
    rw [hfilter1]
    norm_num [Fin.sum_univ_one]
  · show (∑ k : Fin 1, (fun _ => (1 : ℝ)) k)
        ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => (1 : ℝ) ≤ (fun _ => (1 : ℝ)) k), (fun _ => (1 : ℝ)) k
    rw [hfilter2]
    norm_num [Fin.sum_univ_one]

/-- NEGATIVE. The same one-household model with incomes swapped
(`y = 2`, `y' = 1`): `hδ`, `hπ`, `hy`, `hy'`, `hw`, `hfav`, `hτ`,
`hlo` and `hhi` are retained, but the named hypothesis `hpk` of
`foreseen_cundef` is dropped, since the value `log (2 - t)` peaks at
`0`, not at the favourite `1`; and `1` is not undefeated, as the
rival `0` defeats it. -/
theorem foreseen_cundef_hpk_drop_NEGATIVE :
    (∀ k : Fin 1, -1 < (fun _ : Fin 1 => (0 : ℝ)) k) ∧
    (∀ (k : Fin 1) (s : Fin 1), 0 ≤ (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s) ∧
    (∀ (k : Fin 1) (s : Fin 1), 0 < (fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) k s) ∧
    (∀ (k : Fin 1) (s : Fin 1), 0 < (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k s) ∧
    (∀ k : Fin 1, 0 ≤ (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    (∀ k : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) k ∈ Icc (0 : ℝ) 1) ∧
    (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
    (∑ k : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) k
      ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)) k ≤ 1), (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    (∑ k : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) k
      ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin 1 => (1 : ℝ) ≤ (fun _ : Fin 1 => (1 : ℝ)) k), (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    ¬ (∀ k : Fin 1, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k) a
        ≤ CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
          ((fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k) ((fun _ : Fin 1 => (1 : ℝ)) k)) ∧
    ¬ CombinedCycle.CUndef (fun _ : Fin 1 => (0 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) 1 := by
  have hVC : ∀ t : ℝ, CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) t
      = Real.log (2 - t) := by
    intro t
    unfold CombinedCycle.VC
    simp only [Fin.sum_univ_one, CombinedCycle.ut_zero, PoolVote.after, one_mul]
    congr 1
    ring
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfilter1 : Finset.univ.filter (fun k : Fin 1 => (fun _ => (1 : ℝ)) k ≤ 1)
      = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => le_rfl)
  have hfilter2 : Finset.univ.filter (fun k : Fin 1 => (1 : ℝ) ≤ (fun _ => (1 : ℝ)) k)
      = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => le_rfl)
  refine ⟨fun _ => by norm_num, fun _ _ => zero_le_one, fun _ _ => by norm_num,
    fun _ _ => one_pos, fun _ => zero_le_one, fun _ => ⟨zero_le_one, le_rfl⟩,
    ⟨zero_le_one, le_rfl⟩, ?_, ?_, fun hpk => ?_, fun hcon => ?_⟩
  · rw [hfilter1]
    norm_num [Fin.sum_univ_one]
  · rw [hfilter2]
    norm_num [Fin.sum_univ_one]
  · have hle := hpk 0 0 ⟨le_rfl, zero_le_one⟩
    have hle' : CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 0
        ≤ CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 := hle
    rw [hVC, hVC] at hle'
    simp only [show (2 : ℝ) - 0 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.log_one] at hle'
    exact absurd hle' (not_le.2 hlog)
  · have hle := hcon.2 0 ⟨le_rfl, zero_le_one⟩
    have hempty : Finset.univ.filter (fun k : Fin 1 =>
        CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
            ((fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k) 0
          ≤ CombinedCycle.VC ((fun _ : Fin 1 => (0 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k)
            ((fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) k) ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) k) 1) = ∅ :=
      Finset.filter_false_of_mem (fun k _ => by
        have hle' : ¬ (CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 0
            ≤ CombinedCycle.VC 0 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1) := by
          rw [hVC, hVC]
          simp only [show (2 : ℝ) - 0 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
            Real.log_one]
          exact not_le.2 hlog
        exact hle')
    rw [hempty] at hle
    norm_num [Fin.sum_univ_one] at hle


end ForeseenUndefeated

end

#print axioms ForeseenUndefeated.concave_between
#print axioms ForeseenUndefeated.median_undefeated
#print axioms ForeseenUndefeated.foreseen_cundef
#print axioms ForeseenUndefeated.foreseen_cundef_witness
#print axioms ForeseenUndefeated.foreseen_cundef_hpk_drop_NEGATIVE
