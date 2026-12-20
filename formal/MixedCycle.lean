import MixedCrra
import CrraCycle

/-! Stage 517: the recurring cycle with any constant relative risk aversion.

The cycle of stage 508, with household risk aversions `1 + δ_h`, `δ_h > −1`, above, at and below one together.
Consumption now and wealth later are valued by `log c + γ Val`, where `Val` is the log certainty equivalent of stage 516.

(i) `joint_optimal`: consuming `y/(1+γ)` and holding the Kuhn–Tucker portfolio of size `γ y/(1+γ)` is the best
    affordable plan, also against plans worth nothing in some states when `δ < 0`.
(ii) `joint_unique`: an equally good plan with positive wealth in every state has the same consumption and state wealth.
(iii) `mstep_exists`, `mstep_unique`: exactly one next state. Positivity and the accounts are `CrraCycle.cstep_pos`,
      `caccounts` and `ctotal_step`, which hold for every `δ`.
(iv) `mpath_exists_unique`: exactly one path for each sequence of realised states.

Limits: the elasticity of substitution between consumption now and wealth later is one; later transfers are not
foreseen; risk neutrality and other utilities are not covered. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace MixedCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle CrraCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The gap to the candidate plan. -/
theorem key_real {γ y c A B X g : ℝ} (hγ : 0 < γ) (hy : 0 < y) (hc : 0 < c)
    (h1 : γ * y / (1 + γ) * (A + g - B) ≤ X - γ * y / (1 + γ)) (hb : c + X ≤ y) :
    (c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ)))) + γ * g
      ≤ (Real.log (y / (1 + γ)) + γ * B) - (Real.log c + γ * A) := by
  have hg : 0 < 1 + γ := by linarith
  have hS : 0 < γ * y / (1 + γ) := div_pos (mul_pos hγ hy) hg
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  have h2 : A + g - B ≤ X / (γ * y / (1 + γ)) - 1 := by
    rw [div_sub_one hS.ne', le_div_iff₀ hS]
    exact (mul_comm _ _).trans_le h1
  have hbud : c / (y / (1 + γ)) + γ * (X / (γ * y / (1 + γ))) ≤ 1 + γ := by
    have e : c / (y / (1 + γ)) + γ * (X / (γ * y / (1 + γ))) = (1 + γ) * ((c + X) / y) := by
      field_simp
    rw [e]
    have : (c + X) / y ≤ 1 := (div_le_one hy).2 hb
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
  rw [Real.log_div hc.ne' hcs.ne']
  nlinarith

section plan
variable {γ y c : ℝ} {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {q u v : J → ℝ}

/-- (i) The candidate plan is optimal. -/
theorem joint_optimal (hγ : 0 < γ) (hy : 0 < y) (hR : ∀ s j, 0 ≤ R s j) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ) (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u)
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hd : MixedCrra.Dom π δ R v)
    (hb : c + ∑ j, q j * v j ≤ y) :
    Real.log c + γ * MixedCrra.Val π δ R v
      ≤ Real.log (y / (1 + γ)) + γ * MixedCrra.Val π δ R u := by
  have hg : 0 < 1 + γ := by linarith
  have h0 := MixedCrra.bound_all hR hπ hπ1 hδ (div_pos (mul_pos hγ hy) hg) hk hv hd
  have h := key_real (g := 0) hγ hy hc (by rw [add_zero]; exact h0) hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) :=
    log_gap (div_pos hc (div_pos hy hg))
  rw [mul_zero, add_zero] at h
  linarith

/-- (ii) An equally good plan has the same consumption and state wealth. -/
theorem joint_unique (hγ : 0 < γ) (hy : 0 < y) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ) (hk : CrraOverlap.Kkt π δ R (γ * y / (1 + γ)) q u)
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : Real.log (y / (1 + γ)) + γ * MixedCrra.Val π δ R u
      ≤ Real.log c + γ * MixedCrra.Val π δ R v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s := by
  have hg : 0 < 1 + γ := by linarith
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  obtain ⟨g, g0, gz, hgb⟩ :=
    MixedCrra.bound_pos hπ hπ1 hδ (div_pos (mul_pos hγ hy) hg) hk hv hWv
  have h := key_real hγ hy hc hgb hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) := log_gap (div_pos hc hcs)
  have h3 := mul_nonneg hγ.le g0
  constructor
  · by_contra hne
    have hne' : c / (y / (1 + γ)) ≠ 1 := fun h0 => hne ((div_eq_one_iff_eq hcs.ne').1 h0)
    linarith [Real.log_lt_sub_one_of_pos (div_pos hc hcs) hne']
  · have hz : γ * g = 0 := by linarith
    exact gz ((mul_eq_zero.1 hz).resolve_left hγ.ne')

end plan

/-- (iii) A next state exists. -/
theorem mstep_exists [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) : ∃ S', CStep E δ S s S' := by
  obtain ⟨q, u, e⟩ :=
    MixedCrra.mixed_exists E.hθ E.hc E.hK hS E.hπ E.hπ1 hδ E.hR E.hcov E.hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

/-- (iii) The next state is unique. -/
theorem mstep_unique (E : Economy Sx J Hh) {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ} (h1 : CStep E δ S s S1)
    (h2 : CStep E δ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  funext h
  rw [hn h, hn' h]
  exact next_congr e (MixedCrra.mixed_unique E.hθ hS E.hπ E.hπ1 hδ e e') s h

/-- (iv) Exactly one path. -/
theorem mpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E δ (T t) (ω t) (T (t + 1))) → T = S :=
  path_of (Good := fun S : Hh → ℝ => ∀ h, 0 < S h) (fun _ hS s => mstep_exists E hδ hS s)
    (fun _ _ _ _ h => cstep_pos h) (fun _ _ _ _ hS h1 h2 => mstep_unique E hδ hS h1 h2) hS0 ω

/-- Witness for `joint_optimal`: one state and project, `γ = 1`, income
`y = 2` (candidate consumption `1`, saving `1`), `π = ![1]`, `R = ![![1]]`,
`δ = 0`, Kuhn--Tucker portfolio `q = u = ![1]`, alternative consumption
`1 / 2` and portfolio `v = ![1 / 2]`. Every hypothesis is checked and
`joint_optimal` is applied. -/
theorem joint_optimal_witness :
    0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧
      (∀ s j : Fin 1, 0 ≤ (![![1]] : Fin 1 → Fin 1 → ℝ) s j) ∧
      (∀ s : Fin 1, 0 < (![1] : Fin 1 → ℝ) s) ∧
      (∑ s : Fin 1, (![1] : Fin 1 → ℝ) s) = 1 ∧ -1 < (0 : ℝ) ∧
      CrraOverlap.Kkt (![1] : Fin 1 → ℝ) 0 (![![1]] : Fin 1 → Fin 1 → ℝ)
        (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ∧
      0 < (1 / 2 : ℝ) ∧ (∀ j : Fin 1, 0 ≤ (![1 / 2] : Fin 1 → ℝ) j) ∧
      MixedCrra.Dom (![1] : Fin 1 → ℝ) 0 (![![1]] : Fin 1 → Fin 1 → ℝ)
        (![1 / 2] : Fin 1 → ℝ) ∧
      (1 / 2 : ℝ) + ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j * (![1 / 2] : Fin 1 → ℝ) j ≤ 2 ∧
      Real.log (1 / 2) + 1 * MixedCrra.Val (![1] : Fin 1 → ℝ) 0
          (![![1]] : Fin 1 → Fin 1 → ℝ) (![1 / 2] : Fin 1 → ℝ)
        ≤ Real.log (2 / (1 + 1)) + 1 * MixedCrra.Val (![1] : Fin 1 → ℝ) 0
          (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ) := by
  have hR : ∀ s j : Fin 1, 0 ≤ (![![1]] : Fin 1 → Fin 1 → ℝ) s j :=
    fun s j => by fin_cases s <;> fin_cases j <;> norm_num
  have hπ : ∀ s : Fin 1, 0 < (![1] : Fin 1 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num
  have hπ1 : (∑ s : Fin 1, (![1] : Fin 1 → ℝ) s) = 1 := by
    norm_num [Fin.sum_univ_one]
  have hk : CrraOverlap.Kkt (![1] : Fin 1 → ℝ) 0
      (![![1]] : Fin 1 → Fin 1 → ℝ) (1 * 2 / (1 + 1))
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) := {
    nonneg := fun j => by fin_cases j <;> norm_num
    budget := by norm_num [Fin.sum_univ_one]
    wpos := fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one]
    foc_le := fun j => by
      fin_cases j <;> norm_num [CrraOverlap.mrs, CrraOverlap.G, CrraOverlap.kw,
        CrraOverlap.pw, W, Fin.sum_univ_one]
    foc_eq := fun j _ => by
      fin_cases j <;> norm_num [CrraOverlap.mrs, CrraOverlap.G, CrraOverlap.kw,
        CrraOverlap.pw, W, Fin.sum_univ_one] }
  have hv : ∀ j : Fin 1, 0 ≤ (![1 / 2] : Fin 1 → ℝ) j :=
    fun j => by fin_cases j <;> norm_num
  have hd : MixedCrra.Dom (![1] : Fin 1 → ℝ) 0
      (![![1]] : Fin 1 → Fin 1 → ℝ) (![1 / 2] : Fin 1 → ℝ) :=
    ⟨fun _ s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
      fun h => absurd h (lt_irrefl 0)⟩
  have hb : (1 / 2 : ℝ)
      + ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j * (![1 / 2] : Fin 1 → ℝ) j ≤ 2 := by
    norm_num [Fin.sum_univ_one]
  exact ⟨by norm_num, by norm_num, hR, hπ, hπ1, by norm_num, hk, by norm_num,
    hv, hd, hb,
    joint_optimal (Sx := Fin 1) (J := Fin 1) (γ := 1) (y := 2) (c := 1 / 2)
      (π := (![1] : Fin 1 → ℝ)) (δ := 0)
      (R := (![![1]] : Fin 1 → Fin 1 → ℝ)) (q := (![1] : Fin 1 → ℝ))
      (u := (![1] : Fin 1 → ℝ)) (v := (![1 / 2] : Fin 1 → ℝ))
      (by norm_num) (by norm_num) hR hπ hπ1 (by norm_num) hk
      (by norm_num) hv hd hb⟩

/-- NEGATIVE for `joint_optimal`: same data and Kuhn--Tucker portfolio,
with the named hypothesis `hb` (the alternative plan is affordable)
dropped at consumption `c = 2` and portfolio `v = ![1]`, costing
`2 + 1 = 3 > y = 2`. Every other hypothesis holds, and the optimality
conclusion fails: it would give `log 2 ≤ log 1 = 0`. -/
theorem joint_optimal_NEGATIVE :
    0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧
      (∀ s j : Fin 1, 0 ≤ (![![1]] : Fin 1 → Fin 1 → ℝ) s j) ∧
      (∀ s : Fin 1, 0 < (![1] : Fin 1 → ℝ) s) ∧
      (∑ s : Fin 1, (![1] : Fin 1 → ℝ) s) = 1 ∧ -1 < (0 : ℝ) ∧
      CrraOverlap.Kkt (![1] : Fin 1 → ℝ) 0 (![![1]] : Fin 1 → Fin 1 → ℝ)
        (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ∧
      0 < (2 : ℝ) ∧ (∀ j : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) j) ∧
      MixedCrra.Dom (![1] : Fin 1 → ℝ) 0 (![![1]] : Fin 1 → Fin 1 → ℝ)
        (![1] : Fin 1 → ℝ) ∧
      ¬ (2 : ℝ) + ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j * (![1] : Fin 1 → ℝ) j ≤ 2 ∧
      ¬ Real.log 2 + 1 * MixedCrra.Val (![1] : Fin 1 → ℝ) 0
          (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
        ≤ Real.log (2 / (1 + 1)) + 1 * MixedCrra.Val (![1] : Fin 1 → ℝ) 0
          (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ) := by
  have hR : ∀ s j : Fin 1, 0 ≤ (![![1]] : Fin 1 → Fin 1 → ℝ) s j :=
    fun s j => by fin_cases s <;> fin_cases j <;> norm_num
  have hπ : ∀ s : Fin 1, 0 < (![1] : Fin 1 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num
  have hπ1 : (∑ s : Fin 1, (![1] : Fin 1 → ℝ) s) = 1 := by
    norm_num [Fin.sum_univ_one]
  have hk : CrraOverlap.Kkt (![1] : Fin 1 → ℝ) 0
      (![![1]] : Fin 1 → Fin 1 → ℝ) (1 * 2 / (1 + 1))
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) := {
    nonneg := fun j => by fin_cases j <;> norm_num
    budget := by norm_num [Fin.sum_univ_one]
    wpos := fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one]
    foc_le := fun j => by
      fin_cases j <;> norm_num [CrraOverlap.mrs, CrraOverlap.G, CrraOverlap.kw,
        CrraOverlap.pw, W, Fin.sum_univ_one]
    foc_eq := fun j _ => by
      fin_cases j <;> norm_num [CrraOverlap.mrs, CrraOverlap.G, CrraOverlap.kw,
        CrraOverlap.pw, W, Fin.sum_univ_one] }
  have hv : ∀ j : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) j :=
    fun j => by fin_cases j <;> norm_num
  have hd : MixedCrra.Dom (![1] : Fin 1 → ℝ) 0
      (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ) :=
    ⟨fun _ s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
      fun h => absurd h (lt_irrefl 0)⟩
  refine ⟨by norm_num, by norm_num, hR, hπ, hπ1, by norm_num, hk, by norm_num,
    hv, hd, by norm_num [Fin.sum_univ_one], fun h => ?_⟩
  have h0 : Real.log (2 / (1 + 1) : ℝ) = 0 := by norm_num
  rw [h0] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end MixedCycle

end

#print axioms MixedCycle.joint_optimal
#print axioms MixedCycle.joint_unique
#print axioms MixedCycle.mstep_exists
#print axioms MixedCycle.mstep_unique
#print axioms MixedCycle.mpath_exists_unique
#print axioms MixedCycle.joint_optimal_witness
#print axioms MixedCycle.joint_optimal_NEGATIVE
