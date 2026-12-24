/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopChain
import CompleteLoopTrajLaw

/-!
# B3: ESC's disturbances as OWRV observations

**Status: PROVED.**

Stage 1862's eight named disturbances form a finite alphabet. Any
history-dependent law `P` on it, including reactive ones, gives OWRV's
Ionescu-Tulcea trajectory measure `trajLaw P` on disturbance paths
(`OWRV.InfiniteSurvival`). The complete core's institution and its chain
can then be asked to survive forever with OWRV probability.

- `institution_survives_forever` (**PROVED**): for every law `P`, the
  institution stays in K_I and in the OWRV kernel at every date with
  `trajLaw P` probability one. The maintenance action is robust to every
  named disturbance (Stage 1862), so survival needs no detection.
- `chain_survives_forever` (**PROVED**): for every law `P` that never puts
  mass on a cost surge, the whole milestone chain
  (`CompleteLoopChain.chain_closes`, on the production witness) holds on
  the disturbance path with `trajLaw P` probability one.
- For i.i.d. laws, `trajLaw` is ESC's product law
  (`CompleteLoopTrajLaw.infinitePi_eq_trajLaw`), so these are also
  statements in ESC's own measure.
- `always_surge_NEGATIVE`: the law that always draws a cost surge gives
  the chain probability zero.

What OWRV's general survival theorem
(`exists_policy_forall_env_infinite_survival`) needs and ESC does not
supply: a hidden regime that changes, its candidate post-change laws, a
prior floor on them, and Chernoff separation `β < 1` between pre- and
post-change laws. ESC's disturbances carry no hidden regime, and the
maintenance action survives every disturbance without detecting one, so
those hypotheses have nothing to act on here; they are not used.
-/

namespace CompleteLoopDisturbanceLaw

open MeasureTheory ProbabilityTheory Finset OWRV.InfiniteSurvival
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopChain

instance : Fintype Disturbance where
  elems := {Disturbance.none, Disturbance.evidenceCompromised, Disturbance.budgetCut,
    Disturbance.costSurge, Disturbance.facilityWithdrawn, Disturbance.reviewerCaptured,
    Disturbance.archiveRewrite, Disturbance.standardDrift}
  complete := fun d => by cases d <;> simp

instance : Nonempty Disturbance := ⟨Disturbance.none⟩

instance : MeasurableSpace Disturbance := ⊤

instance : MeasurableSingletonClass Disturbance := ⟨fun _ => trivial⟩

/-- **The institution survives forever with OWRV probability one (PROVED).** -/
theorem institution_survives_forever (P : List Disturbance → Disturbance → ℝ)
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) {x0 : InstitutionalState}
    (hx0 : InstitutionalViability x0) :
    trajLaw P hP0 hP1 {ω | ∀ t, InstitutionalViability (instPath x0 ω t) ∧
      instPath x0 ω t ∈ OWRV.RecursiveViability.Kern institutionalSys} = 1 := by
  have : {ω : ℕ → Disturbance | ∀ t, InstitutionalViability (instPath x0 ω t) ∧
      instPath x0 ω t ∈ OWRV.RecursiveViability.Kern institutionalSys} = Set.univ :=
    Set.eq_univ_of_forall fun ω t =>
      ⟨instPath_viable x0 hx0 ω t, viable_subset_kernel (instPath_viable x0 hx0 ω t)⟩
  have := isProbabilityMeasure_trajLaw hP0 hP1
  rw [‹{ω : ℕ → Disturbance | _} = Set.univ›, measure_univ]

/-- With a law that never draws `c`, the last draw of a history is `c`
with recursion value zero. -/
theorem evalHist_head_zero (P : List Disturbance → Disturbance → ℝ) {c : Disturbance}
    (hc : ∀ h, P h c = 0) :
    ∀ n h, evalHist P (fun l => if l.head? = some c then 1 else 0) (n + 1) h = 0
  | 0, h => by
      simp only [evalHist, List.head?_cons, Option.some.injEq]
      exact sum_eq_zero fun ω _ => by split_ifs with hω <;> simp [hω, hc]
  | n + 1, h => by
      show ∑ ω, P h ω * evalHist P _ (n + 1) (ω :: h) = 0
      exact sum_eq_zero fun ω _ => by rw [evalHist_head_zero P hc n (ω :: h), mul_zero]

/-- With a law that never draws `c`, `c` occurs at no date with OWRV
probability one. -/
theorem never_drawn (P : List Disturbance → Disturbance → ℝ) (hP0 : ∀ h ω, 0 ≤ P h ω)
    (hP1 : ∀ h, ∑ ω, P h ω = 1) {c : Disturbance} (hc : ∀ h, P h c = 0) :
    trajLaw P hP0 hP1 {ω | ∀ t, ω t ≠ c} = 1 := by
  have := isProbabilityMeasure_trajLaw hP0 hP1
  have hnull : ∀ t, trajLaw P hP0 hP1 {ω | ω t = c} = 0 := by
    intro t
    have hset : {ω : ℕ → Disturbance | ω t = c}
        = {ω | (fun l : List Disturbance => l.head? = some c) (prefixList (t + 1) ω)} := by
      ext ω; simp [prefixList]
    have h := trajLaw_prefix_set hP0 hP1 (t + 1) (fun l : List Disturbance => l.head? = some c)
    rw [evalHist_head_zero P hc t [], ← hset] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
  have hU : trajLaw P hP0 hP1 (⋃ t, {ω : ℕ → Disturbance | ω t = c}) = 0 :=
    measure_iUnion_null hnull
  have hc' : {ω : ℕ → Disturbance | ∀ t, ω t ≠ c} = (⋃ t, {ω : ℕ → Disturbance | ω t = c})ᶜ := by
    ext ω; simp
  rw [hc', measure_compl (MeasurableSet.iUnion fun t =>
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const) (measure_ne_top _ _), hU,
    measure_univ, tsub_zero]

/-- **The chain survives forever with OWRV probability one (PROVED)** for
every disturbance law that never draws a cost surge. -/
theorem chain_survives_forever (P : List Disturbance → Disturbance → ℝ)
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1)
    (hc : ∀ h, P h Disturbance.costSurge = 0) :
    trajLaw P hP0 hP1 {ω | ProdProperties witY (1 / 2000) canonicalInstitutionalState ω 1 64
      (prodPathE witY (1 / 2000) canonicalInstitutionalState ω)} = 1 := by
  have := isProbabilityMeasure_trajLaw hP0 hP1
  refine le_antisymm prob_le_one ?_
  rw [← never_drawn P hP0 hP1 hc]
  exact measure_mono fun ω hω => chain_witness hω

/-- The law that always draws a cost surge. -/
noncomputable def alwaysSurge : List Disturbance → Disturbance → ℝ :=
  fun _ ω => if ω = Disturbance.costSurge then 1 else 0

theorem alwaysSurge_nonneg : ∀ h ω, 0 ≤ alwaysSurge h ω := fun _ ω => by
  unfold alwaysSurge; split_ifs <;> norm_num

theorem alwaysSurge_sum : ∀ h, ∑ ω, alwaysSurge h ω = 1 := fun _ => by
  unfold alwaysSurge
  rw [sum_ite_eq']
  simp

/-- **NEGATIVE (drops the no-surge condition).** Under the law that always
draws a cost surge, the chain holds with OWRV probability zero. -/
theorem always_surge_NEGATIVE :
    trajLaw alwaysSurge alwaysSurge_nonneg alwaysSurge_sum
      {ω | ProdProperties witY (1 / 2000) canonicalInstitutionalState ω 1 64
        (prodPathE witY (1 / 2000) canonicalInstitutionalState ω)} = 0 := by
  have hP := isProbabilityMeasure_trajLaw alwaysSurge_nonneg alwaysSurge_sum
  have hall : ∀ c, c ≠ Disturbance.costSurge →
      trajLaw alwaysSurge alwaysSurge_nonneg alwaysSurge_sum {ω | ∀ t, ω t ≠ c} = 1 :=
    fun c hc => never_drawn _ _ _ fun _ => by simp [alwaysSurge, hc]
  have hmc : ∀ c : Disturbance, MeasurableSet {ω : ℕ → Disturbance | ∀ t, ω t ≠ c} := by
    intro c
    have : {ω : ℕ → Disturbance | ∀ t, ω t ≠ c} = ⋂ t, {ω | ω t ≠ c} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun t =>
      (measurableSet_eq_fun (measurable_pi_apply t) measurable_const).compl
  have hm : MeasurableSet {ω : ℕ → Disturbance | ∀ t, ω t = Disturbance.costSurge} := by
    have : {ω : ℕ → Disturbance | ∀ t, ω t = Disturbance.costSurge}
        = ⋂ t, {ω | ω t = Disturbance.costSurge} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun t => measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  have hcompl : trajLaw alwaysSurge alwaysSurge_nonneg alwaysSurge_sum
      {ω | ∀ t, ω t = Disturbance.costSurge}ᶜ = 0 := by
    refine measure_mono_null (t := ⋃ c : Disturbance, ⋃ (_ : c ≠ Disturbance.costSurge),
      {ω : ℕ → Disturbance | ∀ t, ω t ≠ c}ᶜ) ?_ ?_
    · intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, ht⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not]
      exact ⟨ω t, ht, t, rfl⟩
    · exact measure_iUnion_null fun c => measure_iUnion_null fun hc => by
        rw [measure_compl (hmc c) (measure_ne_top _ _), hall c hc, measure_univ, tsub_self]
  have hsurge : trajLaw alwaysSurge alwaysSurge_nonneg alwaysSurge_sum
      {ω | ∀ t, ω t = Disturbance.costSurge} = 1 := (prob_compl_eq_zero_iff hm).mp hcompl
  have hdisj : {ω : ℕ → Disturbance | ProdProperties witY (1 / 2000) canonicalInstitutionalState ω
      1 64 (prodPathE witY (1 / 2000) canonicalInstitutionalState ω)}
      ⊆ {ω | ∀ t, ω t = Disturbance.costSurge}ᶜ := by
    intro ω hω hall'
    have hω' : ω = fun _ => Disturbance.costSurge := funext hall'
    subst hω'
    exact (cost_surge_NEGATIVE (by norm_num : (0 : ℝ) < 1 / 2000)).2 ⟨_, hω⟩
  have h1 := measure_mono (μ := trajLaw alwaysSurge alwaysSurge_nonneg alwaysSurge_sum) hdisj
  rw [measure_compl hm (measure_ne_top _ _), hsurge, measure_univ, tsub_self] at h1
  exact le_antisymm h1 (zero_le)

end CompleteLoopDisturbanceLaw

#print axioms CompleteLoopDisturbanceLaw.institution_survives_forever
#print axioms CompleteLoopDisturbanceLaw.evalHist_head_zero
#print axioms CompleteLoopDisturbanceLaw.never_drawn
#print axioms CompleteLoopDisturbanceLaw.chain_survives_forever
#print axioms CompleteLoopDisturbanceLaw.alwaysSurge_nonneg
#print axioms CompleteLoopDisturbanceLaw.alwaysSurge_sum
#print axioms CompleteLoopDisturbanceLaw.always_surge_NEGATIVE
