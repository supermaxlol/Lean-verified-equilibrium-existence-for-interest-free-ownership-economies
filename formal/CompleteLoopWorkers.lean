/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopProduction

/-!
# Workers may own claims (reversal 5)

Reversed choice: **workers hold no claims.** In the 1771 core and in the
complete cores so far, workers consume their wage net of the levy by
assumption. Here a worker may buy claims out of its wage at every date
and sell them later, with no borrowing (claims never negative, the
interest-free rule). Holding no claims becomes a choice to be proved
optimal, not an assumption.

**Why it blocked a complete core.** With the choice removed, worker
optimality was not a statement at all, and Stage 1131's NEGATIVE (zero-
capital workers stay at zero) was a modelling artifact rather than a
result.

## Results

- `hand_to_mouth_optimal` (**PROVED**, any wages and returns): a log
  worker with no claims, patience `β` and net income `y_t`, facing gross
  returns `R_t` on claims, does at least as well at every horizon by
  consuming its income as by any plan with nonnegative claims, provided
  `β R_{t+1} y_t ≤ y_{t+1}` at every date (income grows at least as fast
  as the worker's own Euler factor). No transversality condition is
  needed: the comparison holds at every finite horizon.
- `saving_strictly_better_NEGATIVE`: if instead `β R_1 y_0 > y_1`, buying
  claims at date 0 and selling at date 1 is strictly better at horizon
  two. So the condition is exactly what decides whether workers own.
- `workers_choose_no_claims` (**PROVED** on `CompleteLoopCore`, primitive
  conditions): with no disturbances and a strict levy bound, a worker
  whose patience is at most every owner's patience holds no claims by
  choice at every horizon. Stage 1131's NEGATIVE becomes a theorem about
  choice.
- `workers_choose_no_claims_production` (**PROVED** on
  `CompleteLoopProduction`, under the named income-growth condition).
- `patient_worker_saves_NEGATIVE` (witness): on the complete core's
  witness a worker with patience `9/10` strictly gains by saving at date
  0, so "workers hold no claims" is not an equilibrium for such workers.

**Not yet built.** The joint fixed point when patient workers save
(their human wealth depends on the capital path they help build).
-/

namespace CompleteLoopWorkers

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction

/-! ## A worker's problem with no borrowing -/

/-- A worker's feasible plan up to horizon `T`: consumption `c`, claims
`F` (claims held entering date `t`), no starting claims, claims never
negative, positive consumption, and the budget
`c_t + F_{t+1} = y_t + R_t F_t`. -/
structure Feasible (y R c F : ℕ → ℝ) (T : ℕ) : Prop where
  start : F 0 = 0
  nonneg : ∀ t, 0 ≤ F t
  cons_pos : ∀ t, t < T → 0 < c t
  budget : ∀ t, t < T → c t + F (t + 1) = y t + R t * F t

/-- Discounted log utility up to horizon `T`. -/
noncomputable def util (β : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * Real.log (c t)

/-- **Consuming income is optimal at every horizon (PROVED).** -/
theorem hand_to_mouth_optimal {β : ℝ} {y R c F : ℕ → ℝ} (hβ : 0 < β) (hy : ∀ t, 0 < y t)
    (hR : ∀ t, 0 < R t) (hgrow : ∀ t, β * R (t + 1) * y t ≤ y (t + 1)) (T : ℕ)
    (hF : Feasible y R c F T) : util β c T ≤ util β y T := by
  -- G_T = ∑_{t<T} β^t (c_t - y_t)/y_t + β^T R_T F_T / y_T ≤ 0
  have hG : ∀ n, n ≤ T → (∑ t ∈ Finset.range n, β ^ t * ((c t - y t) / y t))
      + β ^ n * R n * F n / y n ≤ 0 := by
    intro n
    induction n with
    | zero => intro _; simp [hF.start]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ]
      have hb := hF.budget n (by omega)
      have hyn := hy n
      have hyn1 := hy (n + 1)
      have hFn1 := hF.nonneg (n + 1)
      have hcy : (c n - y n) / y n = (R n * F n - F (n + 1)) / y n := by
        congr 1; linarith
      rw [hcy]
      have hstep : β ^ n * ((R n * F n - F (n + 1)) / y n) + β ^ (n + 1) * R (n + 1) * F (n + 1)
            / y (n + 1)
          ≤ β ^ n * R n * F n / y n := by
        have hk : β * R (n + 1) / y (n + 1) ≤ 1 / y n := by
          rw [div_le_div_iff₀ hyn1 hyn]
          linarith [hgrow n]
        have hβn := pow_pos hβ n
        have e : β ^ n * ((R n * F n - F (n + 1)) / y n) + β ^ (n + 1) * R (n + 1) * F (n + 1)
              / y (n + 1)
            = β ^ n * R n * F n / y n
              + β ^ n * F (n + 1) * (β * R (n + 1) / y (n + 1) - 1 / y n) := by
          field_simp
          ring
        rw [e]
        have : β ^ n * F (n + 1) * (β * R (n + 1) / y (n + 1) - 1 / y n) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβn.le hFn1) (by linarith)
        linarith
      linarith
  have hGT := hG T le_rfl
  have htail : 0 ≤ β ^ T * R T * F T / y T :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_pos hβ T).le (hR T).le) (hF.nonneg T)) (hy T).le
  have hlog : ∀ t ∈ Finset.range T, β ^ t * Real.log (c t)
      ≤ β ^ t * Real.log (y t) + β ^ t * ((c t - y t) / y t) := by
    intro t ht
    have hct := hF.cons_pos t (Finset.mem_range.mp ht)
    have h := Real.log_le_sub_one_of_pos (div_pos hct (hy t))
    rw [Real.log_div hct.ne' (hy t).ne'] at h
    have : (c t - y t) / y t = c t / y t - 1 := by field_simp [(hy t).ne']
    rw [this]
    nlinarith [pow_pos hβ t]
  unfold util
  have := Finset.sum_le_sum hlog
  rw [Finset.sum_add_distrib] at this
  linarith

/-- **NEGATIVE: an impatient-income worker strictly gains by saving.**
If `β R_1 y_0 > y_1`, buying claims at date 0 and selling them at date 1
is strictly better than consuming income at horizon two. -/
theorem saving_strictly_better_NEGATIVE {β : ℝ} {y R : ℕ → ℝ} (hβ : 0 < β) (hy : ∀ t, 0 < y t)
    (hR : ∀ t, 0 < R t) (hgap : y 1 < β * R 1 * y 0) :
    ∃ c F : ℕ → ℝ, Feasible y R c F 2 ∧ util β y 2 < util β c 2 := by
  set R1 := R 1
  have hR1 : 0 < R1 := hR 1
  have hR1' : R1 ≠ 0 := hR1.ne'
  have hy0 := hy 0
  have hy1 := hy 1
  -- the interior two-date optimum
  set c0 := (y 0 + y 1 / R1) / (1 + β) with hc0
  set e := y 0 - c0 with he
  have hc0pos : 0 < c0 := by positivity
  have hepos : 0 < e := by
    rw [he, hc0]
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    have : y 1 / R1 < β * y 0 := by rw [div_lt_iff₀ hR1]; linarith
    linarith
  set c1 := β * R1 * c0 with hc1
  have hc1pos : 0 < c1 := by positivity
  let c : ℕ → ℝ := fun t => if t = 0 then c0 else if t = 1 then c1 else y t
  let F : ℕ → ℝ := fun t => if t = 1 then e else 0
  have hbud1 : c1 = y 1 + R1 * e := by
    rw [hc1, he, hc0]; field_simp; ring
  refine ⟨c, F, ⟨rfl, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · simp only [F]; split_ifs <;> linarith
  · simp only [c]; split_ifs
    · exact hc0pos
    · exact hc1pos
    · exact hy t
  · interval_cases t
    · simp [c, F, he]
    · simp [c, F]; linarith [hbud1]
  · unfold util
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      pow_one, c, ↓reduceIte, show (1 : ℕ) ≠ 0 from one_ne_zero]
    -- concavity at (c0, c1)
    have h0 := Real.log_le_sub_one_of_pos (div_pos hy0 hc0pos)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy1 hc1pos)
    rw [Real.log_div hy0.ne' hc0pos.ne'] at h0
    rw [Real.log_div hy1.ne' hc1pos.ne'] at h1
    have hne : y 0 / c0 ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hc0pos.ne'] at h; linarith
    have h0s := Real.log_lt_sub_one_of_pos (div_pos hy0 hc0pos) hne
    rw [Real.log_div hy0.ne' hc0pos.ne'] at h0s
    have hsum : (y 0 / c0 - 1) + β * (y 1 / c1 - 1) = 0 := by
      rw [hc1, hc0]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]

/-! ## Workers on the complete core -/

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [Nonempty I]

/-- Net income of the economy's workers at each date (per unit of
labour supplied: the wage bill less the levy). -/
noncomputable def coreIncome (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : ℝ :=
  workerNet P (compPath P u x0 d t).econ

/-- **Workers choose no claims on the complete core (PROVED).** With no
disturbances and a strict levy bound, a worker whose patience is at
most every owner's patience does at least as well at every horizon by
consuming its net income as by any plan with nonnegative claims earning
the core's return `g`. -/
theorem workers_choose_no_claims (P : CanonicalPrimitives I κ J) (hP : Regular P) (u : ℝ)
    (x0 : InstitutionalState)
    (hLevy : u * (4 * (adminCost x0 : ℝ)) < 1 - P.α) {βw : ℝ} (hβw : 0 < βw)
    (hle : ∀ i, βw ≤ P.β i) (T : ℕ) {c F : ℕ → ℝ}
    (hF : Feasible (coreIncome P u x0 (fun _ => Disturbance.none)) (fun _ => growth P) c F T) :
    util βw c T ≤ util βw (coreIncome P u x0 (fun _ => Disturbance.none)) T := by
  have hf : ∀ t, ((maintenanceAction (instPath x0 (fun _ => Disturbance.none) t)).funding : ℝ)
      = 4 * (adminCost x0 : ℝ) := by
    intro t
    have := fundingPath_none x0 t
    unfold fundingPath at this
    exact this
  have hinc : ∀ t, coreIncome P u x0 (fun _ => Disturbance.none) t
      = P.A * compK P t * ((1 - P.α) - u * (4 * (adminCost x0 : ℝ))) := by
    intro t
    unfold coreIncome workerNet
    show (1 - P.α) * (P.A * compK P t) / P.Lbar * P.Lbar
      - u * (P.A * compK P t) * ((maintenanceAction (instPath x0 _ t)).funding : ℝ) = _
    rw [div_mul_cancel₀ _ hP.Lbar_pos.ne', hf t]
    ring
  have hpos : ∀ t, 0 < coreIncome P u x0 (fun _ => Disturbance.none) t := fun t => by
    rw [hinc]
    exact mul_pos (mul_pos hP.A_pos (compK_pos P hP t)) (by linarith)
  refine hand_to_mouth_optimal hβw hpos (fun _ => growth_pos hP) (fun t => ?_) T hF
  rw [hinc, hinc]
  show βw * growth P * (P.A * compK P t * _)
    ≤ P.A * (aggPatience P (compX P t) * growth P * compK P t) * _
  have hagg : βw ≤ aggPatience P (compX P t) := by
    obtain ⟨hxpos, hxsum, -⟩ := compX_spec P hP
    calc βw = ∑ i, compX P t i * βw := by rw [← Finset.sum_mul, hxsum t, one_mul]
      _ ≤ ∑ i, compX P t i * P.β i :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hxpos t i).le)
  have hk : 0 ≤ P.A * compK P t * ((1 - P.α) - u * (4 * (adminCost x0 : ℝ)))
      * growth P := by
    have := mul_pos (mul_pos hP.A_pos (compK_pos P hP t)) (by linarith :
      (0 : ℝ) < (1 - P.α) - u * (4 * (adminCost x0 : ℝ)))
    exact mul_nonneg this.le (growth_pos hP).le
  nlinarith [mul_le_mul_of_nonneg_left hagg hk]

/-- Net worker income on the production core. -/
noncomputable def prodIncome (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : ℝ :=
  workerNetY P (prodPath P u x0 d t).econ

omit [Nonempty I] in
/-- **Workers choose no claims on the production core (PROVED under the
named income-growth condition).** Claims bought at date `t` earn the
dated return `R_{t+1}`. -/
theorem workers_choose_no_claims_production (P : CanonicalPrimitives I κ J) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) {βw : ℝ} (hβw : 0 < βw)
    (hpos : ∀ t, 0 < prodIncome P u x0 d t) (hR : ∀ t, 0 < Rt P t)
    (hgrow : ∀ t, βw * Rt P (t + 1) * prodIncome P u x0 d t ≤ prodIncome P u x0 d (t + 1))
    (T : ℕ) {c F : ℕ → ℝ} (hF : Feasible (prodIncome P u x0 d) (Rt P) c F T) :
    util βw c T ≤ util βw (prodIncome P u x0 d) T :=
  hand_to_mouth_optimal hβw hpos hR hgrow T hF

/-! ## Witness and NEGATIVE on the complete core's witness -/

theorem shrink_income (t : ℕ) :
    coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState (fun _ => Disturbance.none) t
      = compK shrinkPar t * (1 / 5) := by
  have hf : ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) = 400 := by
    have := fundingPath_none canonicalInstitutionalState t
    unfold fundingPath at this
    rw [this]; norm_num [canonicalInstitutionalState, adminCost]
  unfold coreIncome workerNet
  show (1 - shrinkPar.α) * (shrinkPar.A * compK shrinkPar t) / shrinkPar.Lbar * shrinkPar.Lbar
    - 1 / 1000 * (shrinkPar.A * compK shrinkPar t) * _ = _
  rw [hf]
  norm_num [shrinkPar]
  ring

/-- **Witness.** On the complete core's witness a worker with patience
`1/8` (below both owners' `1/4, 1/2`) holds no claims by choice at
every horizon. -/
theorem worker_witness (T : ℕ) {c F : ℕ → ℝ}
    (hF : Feasible (coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none)) (fun _ => growth shrinkPar) c F T) :
    util (1 / 8) c T ≤ util (1 / 8)
      (coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState
        (fun _ => Disturbance.none)) T :=
  workers_choose_no_claims shrinkPar shrinkPar_regular (1 / 1000) canonicalInstitutionalState
    (by norm_num [canonicalInstitutionalState, adminCost, shrinkPar]) (by norm_num)
    (fun i => by fin_cases i <;> norm_num [shrinkPar]) T hF

/-- **NEGATIVE (the old choice).** On the same economy a worker with
patience `9/10` strictly gains by buying claims at date 0: income grows
from date 0 to date 1 by the aggregate patience `3/8` (with `g = 1`),
below the worker's Euler factor `9/10 g = 9/10`. So "workers hold no claims" is not that
worker's choice. -/
theorem patient_worker_saves_NEGATIVE :
    ∃ c F : ℕ → ℝ, Feasible (coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState
        (fun _ => Disturbance.none)) (fun _ => growth shrinkPar) c F 2 ∧
      util (9 / 10) (coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState
        (fun _ => Disturbance.none)) 2 < util (9 / 10) c 2 := by
  have hpos : ∀ t, 0 < coreIncome shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none) t := fun t => by
    rw [shrink_income]; exact mul_pos (compK_pos _ shrinkPar_regular t) (by norm_num)
  refine saving_strictly_better_NEGATIVE (by norm_num) hpos
    (fun _ => growth_pos shrinkPar_regular) ?_
  rw [shrink_income, shrink_income, shrinkPar_growth]
  have hK1 : compK shrinkPar 1 = aggPatience shrinkPar (compX shrinkPar 0) * growth shrinkPar
      * compK shrinkPar 0 := rfl
  have hagg : aggPatience shrinkPar (compX shrinkPar 0) = 3 / 8 := by
    show aggPatience shrinkPar shrinkPar.x0 = 3 / 8
    unfold aggPatience; simp [shrinkPar, Fin.sum_univ_two]; norm_num
  rw [hK1, hagg, shrinkPar_growth]
  have := compK_pos shrinkPar shrinkPar_regular 0
  nlinarith

end CompleteLoopWorkers

#print axioms CompleteLoopWorkers.hand_to_mouth_optimal
#print axioms CompleteLoopWorkers.saving_strictly_better_NEGATIVE
#print axioms CompleteLoopWorkers.workers_choose_no_claims
#print axioms CompleteLoopWorkers.workers_choose_no_claims_production
#print axioms CompleteLoopWorkers.shrink_income
#print axioms CompleteLoopWorkers.worker_witness
#print axioms CompleteLoopWorkers.patient_worker_saves_NEGATIVE
