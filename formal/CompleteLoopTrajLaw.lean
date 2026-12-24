/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.InfiniteSurvival
import ShareLawConvergence

/-!
# B4: ESC's i.i.d. shock law and OWRV's trajectory measure

**Status: PROVED.**

ESC's long-run share laws (Stages 613-615: `StationaryLaw`,
`StationaryUnique`, `ShareLawConvergence`) are statements about the
product law `Measure.infinitePi (fun _ => ν)` of i.i.d. shocks. OWRV's
infinite-survival results are statements about `trajLaw P`, the
Ionescu-Tulcea measure of a history-dependent transition law `P`
(`OWRV.InfiniteSurvival.trajLaw`).

- `evalHist_const_prod` (**PROVED**): with a constant law, OWRV's
  backward recursion on a product of date-wise functions is the
  product of their expectations.
- `trajLaw_const_eq_infinitePi` (**PROVED**): on a finite shock alphabet,
  OWRV's trajectory measure with a constant law `p` is ESC's product law
  of the one-step law. So for finite i.i.d. shocks the two are the same
  measure, and ESC's share laws and OWRV's survival probabilities are
  about one measure.
- `infinitePi_eq_trajLaw` (**PROVED**): every i.i.d. law on a finite
  alphabet, the form ESC's share laws use, is OWRV's trajectory measure
  of its point masses.
- `b4_witness`: two equally likely shocks.
- `persistent_shocks_NEGATIVE`: where they differ. A history-dependent law
  (the first shock is uniform, every later shock repeats it), allowed by
  OWRV and outside ESC's i.i.d. setting, gives the cylinder
  `{ω 0 = 0, ω 1 = 1}` probability `0` under `trajLaw`, against `1/4` under
  the product of its first-step law. ESC's 613-615 laws do not apply to
  OWRV's reactive environments.
-/

namespace CompleteLoopTrajLaw

open MeasureTheory ProbabilityTheory Finset OWRV.InfiniteSurvival

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- The `i`-th entry from the start of a reverse-ordered history. -/
noncomputable def idx (h : List Ω) (i : ℕ) : Ω := h.reverse.getD i (Classical.arbitrary Ω)

/-- A product of date-wise functions of a history. -/
noncomputable def cylF (g : ℕ → Ω → ℝ) (n : ℕ) (h : List Ω) : ℝ :=
  ∏ i ∈ range n, g i (idx h i)

omit [Fintype Ω] [DecidableEq Ω] in
theorem idx_cons_lt {h : List Ω} (ω : Ω) {i : ℕ} (hi : i < h.length) :
    idx (ω :: h) i = idx h i := by
  unfold idx
  rw [List.reverse_cons, List.getD_append _ _ _ _ (by simpa using hi)]

omit [Fintype Ω] [DecidableEq Ω] in
theorem idx_cons_len (h : List Ω) (ω : Ω) : idx (ω :: h) h.length = ω := by
  unfold idx
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by simp)]
  simp

omit [DecidableEq Ω] in
/-- **The backward recursion with a constant law factors (PROVED).** -/
theorem evalHist_const_prod (p : Ω → ℝ) (g : ℕ → Ω → ℝ) :
    ∀ n (h0 : List Ω), evalHist (fun _ => p) (cylF g (h0.length + n)) n h0
      = (∏ i ∈ range h0.length, g i (idx h0 i))
        * ∏ i ∈ Ico h0.length (h0.length + n), ∑ ω, p ω * g i ω
  | 0, h0 => by simp [evalHist, cylF]
  | n + 1, h0 => by
      have hstep : ∀ ω, evalHist (fun _ => p) (cylF g (h0.length + (n + 1))) n (ω :: h0)
          = ((∏ i ∈ range h0.length, g i (idx h0 i)) * g h0.length ω)
            * ∏ i ∈ Ico (h0.length + 1) (h0.length + 1 + n), ∑ ω, p ω * g i ω := by
        intro ω
        have := evalHist_const_prod p g n (ω :: h0)
        simp only [List.length_cons] at this
        rw [show h0.length + (n + 1) = h0.length + 1 + n by omega, this, prod_range_succ,
          idx_cons_len]
        congr 2
        exact prod_congr rfl fun i hi => by rw [idx_cons_lt ω (mem_range.mp hi)]
      simp only [evalHist, hstep]
      rw [prod_eq_prod_Ico_succ_bot (by omega : h0.length < h0.length + (n + 1)),
        show h0.length + (n + 1) = h0.length + 1 + n by omega]
      simp only [← mul_assoc, ← sum_mul]
      rw [mul_sum]
      congr 1
      refine sum_congr rfl fun ω _ => ?_
      ring

omit [DecidableEq Ω] in
theorem evalHist_const_prod_nil (p : Ω → ℝ) (g : ℕ → Ω → ℝ) (n : ℕ) :
    evalHist (fun _ => p) (cylF g n) n [] = ∏ i ∈ range n, ∑ ω, p ω * g i ω := by
  have := evalHist_const_prod p g n []
  simp only [List.length_nil, zero_add, range_zero, prod_empty, one_mul] at this
  rw [this, range_eq_Ico]

omit [Fintype Ω] [DecidableEq Ω] in
theorem idx_prefixList (ω : ℕ → Ω) : ∀ n i, i < n → idx (prefixList n ω) i = ω i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
      show idx (ω n :: prefixList n ω) i = ω i
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
      · rw [idx_cons_lt _ (by rw [prefixList_length]; exact h'), idx_prefixList ω n i h']
      · have := idx_cons_len (prefixList i ω) (ω i)
        rwa [prefixList_length] at this

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [DecidableEq Ω] [Nonempty Ω] in
theorem measurableSet_fin (s : Set Ω) : MeasurableSet s := (Set.toFinite s).measurableSet

omit [DecidableEq Ω] [Nonempty Ω] in
theorem stepMeas_apply_real {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    (stepMeas (fun _ => p) [] s).toReal = ∑ ω, p ω * (if ω ∈ s then 1 else 0) := by
  unfold stepMeas
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun ω _ => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 ω),
    Measure.dirac_apply' _ (measurableSet_fin s), Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- **B4 (PROVED).** OWRV's trajectory measure with a constant law is
ESC's product law of i.i.d. shocks. -/
theorem trajLaw_const_eq_infinitePi {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    trajLaw (fun _ => p) (fun _ ω => hp0 ω) (fun _ => hp1)
      = Measure.infinitePi (fun _ : ℕ => stepMeas (fun _ : List Ω => p) []) := by
  classical
  have := isProbabilityMeasure_trajLaw (P := fun _ : List Ω => p) (fun _ ω => hp0 ω) (fun _ => hp1)
  have := isProbabilityMeasure_stepMeas (P := fun _ : List Ω => p) (fun _ ω => hp0 ω)
    (fun _ => hp1) []
  refine Measure.eq_infinitePi _ fun s t _ => ?_
  set n := s.sup id + 1
  have hsub : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  let t' : ℕ → Set Ω := fun i => if i ∈ s then t i else Set.univ
  have hset : Set.pi (s : Set ℕ) t = Set.pi (range n : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_pi, mem_coe, mem_range, t']
    constructor
    · intro h i _; split_ifs with hi; exact h i hi; trivial
    · intro h i hi; have := h i (mem_range.mp (hsub hi)); simpa [hi] using this
  have hprod : ∏ i ∈ s, stepMeas (fun _ : List Ω => p) [] (t i)
      = ∏ i ∈ range n, stepMeas (fun _ : List Ω => p) [] (t' i) := by
    refine prod_subset_one_on_sdiff hsub (fun i hi => ?_) (fun i hi => ?_)
    · simp only [t', (mem_sdiff.mp hi).2, ↓reduceIte, measure_univ]
    · simp only [t', hi, ↓reduceIte]
  rw [hset, hprod]
  let g : ℕ → Ω → ℝ := fun i ω => if ω ∈ t' i then 1 else 0
  have hind : ∀ ω : ℕ → Ω, cylF g n (prefixList n ω)
      = (Set.pi (range n : Set ℕ) t').indicator 1 ω := by
    intro ω
    unfold cylF
    rw [prod_congr rfl fun i hi => by rw [idx_prefixList ω n i (mem_range.mp hi)]]
    by_cases h : ω ∈ Set.pi (range n : Set ℕ) t'
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      exact prod_eq_one fun i hi => by simp only [g, h i (mem_coe.mpr hi), ↓reduceIte]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, mem_coe, not_forall] at h
      obtain ⟨i, hi, hn⟩ := h
      exact prod_eq_zero hi (by simp only [g, hn, ↓reduceIte])
  have hmeas : MeasurableSet (Set.pi (range n : Set ℕ) t') :=
    MeasurableSet.pi (Set.toFinite _).countable fun i _ => measurableSet_fin _
  have hreal : (trajLaw (fun _ => p) (fun _ ω => hp0 ω) (fun _ => hp1)
      (Set.pi (range n : Set ℕ) t')).toReal = ∏ i ∈ range n, ∑ ω, p ω * g i ω := by
    rw [← evalHist_const_prod_nil, ← trajLaw_prefix_integral, ← measureReal_def,
      ← integral_indicator_one hmeas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hind ω).symm)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _), hreal, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => (stepMeas_apply_real hp0 (t' i)).symm

omit [DecidableEq Ω] [Nonempty Ω] in
theorem pm_sum (ν : Measure Ω) [IsProbabilityMeasure ν] : ∑ ω, (ν {ω}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun ω _ => measure_ne_top _ _), ← measure_biUnion_finset
    (fun a _ b _ hab => Set.disjoint_singleton.mpr hab) (fun ω _ => measurableSet_fin _)]
  simp [Set.iUnion_of_singleton]

/-- **Every i.i.d. law on a finite alphabet is OWRV's trajectory measure
(PROVED).** -/
theorem infinitePi_eq_trajLaw (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Measure.infinitePi (fun _ : ℕ => ν)
      = trajLaw (fun _ ω => (ν {ω}).toReal) (fun _ _ => ENNReal.toReal_nonneg)
          (fun _ => pm_sum ν) := by
  rw [trajLaw_const_eq_infinitePi]
  have := isProbabilityMeasure_stepMeas (P := fun _ : List Ω => fun ω => (ν {ω}).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ => pm_sum ν) []
  congr 1
  funext _
  ext s hs
  classical
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    stepMeas_apply_real (fun ω => ENNReal.toReal_nonneg) s]
  have : ν s = ∑ ω ∈ Finset.univ.filter (· ∈ s), ν {ω} := by
    rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun ω _ => measurableSet_fin _)]
    congr 1; ext ω; simp
  rw [this, ENNReal.toReal_sum (fun ω _ => measure_ne_top _ _), sum_filter]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- **Witness.** Two equally likely shocks: OWRV's trajectory measure is
ESC's product law. -/
theorem b4_witness :
    trajLaw (Ω := Fin 2) (fun _ _ => 1 / 2) (fun _ _ => by norm_num) (fun _ => by norm_num)
      = Measure.infinitePi (fun _ : ℕ => stepMeas (fun _ : List (Fin 2) => fun _ => (1 / 2 : ℝ)) []) :=
  trajLaw_const_eq_infinitePi (p := fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

/-- A persistent shock law: the first shock is uniform, every later shock
repeats the last one. -/
noncomputable def persist : List (Fin 2) → Fin 2 → ℝ
  | [], _ => 1 / 2
  | a :: _, ω => if ω = a then 1 else 0

theorem persist_nonneg : ∀ h ω, 0 ≤ persist h ω
  | [], _ => by norm_num [persist]
  | _ :: _, _ => by simp only [persist]; split_ifs <;> norm_num

theorem persist_sum : ∀ h, ∑ ω, persist h ω = 1
  | [] => by simp [persist]
  | a :: _ => by fin_cases a <;> simp [persist]

/-- **NEGATIVE: where the measures differ.** Under OWRV's trajectory
measure of the persistent law, a first shock `0` followed by a shock `1`
has probability `0`; under the product of its first-step law it has
probability `1/4`. -/
theorem persistent_shocks_NEGATIVE :
    (trajLaw persist persist_nonneg persist_sum
        {ω | prefixList 2 ω = [1, 0]}).toReal = 0 ∧
    ((Measure.infinitePi (fun _ : ℕ => stepMeas persist []))
        {ω | prefixList 2 ω = [1, 0]}).toReal = 1 / 4 := by
  constructor
  · refine (trajLaw_prefix_set persist_nonneg persist_sum 2
      (fun h : List (Fin 2) => h = [1, 0])).trans ?_
    simp [evalHist, persist, Fin.sum_univ_two]
  · have hc : (fun _ : List (Fin 2) => (1 / 2 : Fin 2 → ℝ) ) = fun _ => fun _ => 1 / 2 := rfl
    have hstep : stepMeas persist [] = stepMeas (fun _ : List (Fin 2) => fun _ => (1 / 2 : ℝ)) [] :=
      rfl
    rw [hstep, ← trajLaw_const_eq_infinitePi (p := fun _ => 1 / 2) (fun _ => by norm_num)
      (by norm_num)]
    refine (trajLaw_prefix_set _ _ 2 (fun h : List (Fin 2) => h = [1, 0])).trans ?_
    simp [evalHist, Fin.sum_univ_two]
    norm_num

end CompleteLoopTrajLaw

#print axioms CompleteLoopTrajLaw.idx_cons_lt
#print axioms CompleteLoopTrajLaw.idx_cons_len
#print axioms CompleteLoopTrajLaw.evalHist_const_prod
#print axioms CompleteLoopTrajLaw.evalHist_const_prod_nil
#print axioms CompleteLoopTrajLaw.idx_prefixList
#print axioms CompleteLoopTrajLaw.measurableSet_fin
#print axioms CompleteLoopTrajLaw.stepMeas_apply_real
#print axioms CompleteLoopTrajLaw.trajLaw_const_eq_infinitePi
#print axioms CompleteLoopTrajLaw.pm_sum
#print axioms CompleteLoopTrajLaw.infinitePi_eq_trajLaw
#print axioms CompleteLoopTrajLaw.b4_witness
#print axioms CompleteLoopTrajLaw.persist_nonneg
#print axioms CompleteLoopTrajLaw.persist_sum
#print axioms CompleteLoopTrajLaw.persistent_shocks_NEGATIVE
