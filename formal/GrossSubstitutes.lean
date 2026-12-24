import Mathlib

/-! Stage 842: uniqueness and convergence of equilibrium prices.

**Status: PARTIAL.**

Stages 233 and 353 show that continuity, homogeneity and Walras' law restrict aggregate excess demand very little,
so equilibrium need be neither unique nor stable in general. This stage proves both under stated conditions on
excess demand `z`.

(i)   `unique_of_grossSub`: if `z` has strict gross substitutes (raising some prices while holding the price of `k`
      fixed strictly raises the excess demand for `k`) and is homogeneous of degree zero, then any two strictly
      positive equilibrium price vectors are proportional. The normalised equilibrium is unique.
(ii)  `dist_le`, `convergence`: discrete price adjustment `p (t+1) = p t + h z (p t)`. Under Walras' law along the
      path, and a quantitative revealed-preference condition `p*·z(p t) ≥ m Σ z(p t)²` with `m > 0` and
      `0 < h ≤ m`:
      * the squared distance to `p*` never rises (stability in the sense of Lyapunov);
      * the excess demand tends to zero, `Σ_s z(p t) s² → 0`;
      * the path is bounded, and every limit point of it is an equilibrium when `z` is continuous.

Supplied: the conditions on `z`. They are not derived from preferences here. Strict gross substitutes holds for
example for Cobb–Douglas exchange economies, but fails with complements (Scarf's example is not stable).
Not claimed: that the price path converges to a single point (only its limit points are equilibria).
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace GrossSubstitutes

variable {S : Type*} [Fintype S]

/-- Strict gross substitutes, in discrete form. -/
def GrossSub (z : (S → ℝ) → S → ℝ) : Prop :=
  ∀ p q : S → ℝ, (∀ s, 0 < p s) → (∀ s, p s ≤ q s) → p ≠ q → ∀ k, p k = q k → z p k < z q k

/-- Homogeneity of degree zero. -/
def Homog (z : (S → ℝ) → S → ℝ) : Prop :=
  ∀ p : S → ℝ, (∀ s, 0 < p s) → ∀ t : ℝ, 0 < t → z (t • p) = z p

/-- **Uniqueness.** Two strictly positive equilibria are proportional. -/
theorem unique_of_grossSub [Nonempty S] {z : (S → ℝ) → S → ℝ} (hgs : GrossSub z) (hh : Homog z)
    {p q : S → ℝ} (hp : ∀ s, 0 < p s) (hq : ∀ s, 0 < q s) (hzp : z p = 0) (hzq : z q = 0) :
    ∃ t : ℝ, 0 < t ∧ q = t • p := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun s => q s / p s) Finset.univ_nonempty
  set t := q k / p k with ht
  have ht0 : 0 < t := div_pos (hq k) (hp k)
  refine ⟨t, ht0, ?_⟩
  by_contra hne
  have hle : ∀ s, q s ≤ (t • p) s := by
    intro s
    have h1 := hk s (Finset.mem_univ s)
    simp only [Pi.smul_apply, smul_eq_mul]
    rwa [div_le_iff₀ (hp s)] at h1
  have hkk : q k = (t • p) k := by
    simp only [Pi.smul_apply, smul_eq_mul, ht]; field_simp [(hp k).ne']
  have := hgs q (t • p) hq hle hne k hkk
  rw [hh p hp t ht0, hzp, hzq] at this
  simp at this

/-- Squared distance. -/
def d2 (p r : S → ℝ) : ℝ := ∑ s, (p s - r s) ^ 2

/-- Size of excess demand. -/
def N (v : S → ℝ) : ℝ := ∑ s, v s ^ 2

theorem N_nonneg (v : S → ℝ) : 0 ≤ N v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem d2_nonneg (p r : S → ℝ) : 0 ≤ d2 p r := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- One adjustment step lowers the squared distance by at least `h m N`. -/
theorem step {z : (S → ℝ) → S → ℝ} {pstar p : S → ℝ} {h m : ℝ} (hh : 0 < h) (hhm : h ≤ m)
    (hw : ∑ s, p s * z p s = 0) (hr : m * N (z p) ≤ ∑ s, pstar s * z p s) :
    d2 (p + h • z p) pstar ≤ d2 p pstar - h * m * N (z p) := by
  have e : d2 (p + h • z p) pstar =
      d2 p pstar + 2 * h * (∑ s, p s * z p s) - 2 * h * (∑ s, pstar s * z p s) + h ^ 2 * N (z p) := by
    simp only [d2, N, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => by ring)
  rw [e, hw]
  have hN := N_nonneg (z p)
  have : h ^ 2 * N (z p) ≤ h * m * N (z p) := by
    have : h ^ 2 ≤ h * m := by nlinarith
    exact mul_le_mul_of_nonneg_right this hN
  nlinarith

variable {z : (S → ℝ) → S → ℝ} {pstar : S → ℝ} {h m : ℝ} {p : ℕ → S → ℝ}

/-- The adjustment path. -/
def IsPath (z : (S → ℝ) → S → ℝ) (h : ℝ) (p : ℕ → S → ℝ) : Prop := ∀ t, p (t + 1) = p t + h • z (p t)

/-- **Stability (Lyapunov).** The squared distance to `p*` never rises. -/
theorem dist_le (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (t : ℕ) :
    d2 (p (t + 1)) pstar ≤ d2 (p t) pstar := by
  rw [hp t]
  have := step hh hhm (hw t) (hr t)
  have : 0 ≤ h * m * N (z (p t)) := mul_nonneg (mul_pos hh hm).le (N_nonneg _)
  linarith

theorem partial_sum (hh : 0 < h) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (n : ℕ) :
    h * m * ∑ t ∈ Finset.range n, N (z (p t)) ≤ d2 (p 0) pstar - d2 (p n) pstar := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have := step hh hhm (hw n) (hr n)
    rw [← hp n] at this
    linarith

/-- **Convergence.** Excess demand tends to zero along the adjustment path. -/
theorem convergence (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) :
    Tendsto (fun t => N (z (p t))) atTop (𝓝 0) := by
  have hc : 0 < h * m := mul_pos hh hm
  have hs : Summable (fun t => N (z (p t))) := by
    refine summable_of_sum_range_le (c := d2 (p 0) pstar / (h * m)) (fun t => N_nonneg _) (fun n => ?_)
    rw [le_div_iff₀ hc, mul_comm]
    have := partial_sum hh hhm hp hw hr n
    have := d2_nonneg (p n) pstar
    linarith
  exact hs.tendsto_atTop_zero

theorem coord_le (p r : S → ℝ) (s : S) : (p s - r s) ^ 2 ≤ d2 p r :=
  Finset.single_le_sum (f := fun s => (p s - r s) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

/-- The path stays in a ball around `p*`. -/
theorem bounded (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (t : ℕ) :
    p t ∈ Metric.closedBall pstar (Real.sqrt (d2 (p 0) pstar)) := by
  have hd : d2 (p t) pstar ≤ d2 (p 0) pstar := by
    induction t with
    | zero => exact le_rfl
    | succ n ih => exact (dist_le hh hm hhm hp hw hr n).trans ih
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun s => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Real.abs_le_sqrt ((coord_le _ _ s).trans hd)

/-- **Limit points are equilibria.** With `z` continuous, the bounded path has a convergent subsequence, and its
limit `p̄` satisfies `z p̄ = 0`. -/
theorem limit_equilibrium (hz : Continuous z) (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) :
    ∃ pbar : S → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 pbar) ∧ z pbar = 0 := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall
    (bounded hh hm hhm hp hw hr)
  refine ⟨a, φ, hφ, hlim, ?_⟩
  have hNc : Continuous (fun v : S → ℝ => N v) :=
    continuous_finsetSum _ (fun s _ => (continuous_apply s).pow 2)
  have h1 : Tendsto (fun n => N (z (p (φ n)))) atTop (𝓝 (N (z a))) :=
    ((hNc.comp hz).tendsto a).comp hlim
  have h2 : Tendsto (fun n => N (z (p (φ n)))) atTop (𝓝 0) :=
    (convergence hh hm hhm hp hw hr).comp hφ.tendsto_atTop
  have h0 : N (z a) = 0 := tendsto_nhds_unique h1 h2
  funext s
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (z a s))).1 h0 s (Finset.mem_univ s)
  simpa using this

/-- Witness (Stage 842): `unique_of_grossSub` applied by name on two goods
with excess demand `z p k = (p false + p true) / (2 * p k) - 1`, which has
strict gross substitutes (`hgs`: raising some prices while holding `p k`
fixed raises the numerator) and is homogeneous of degree zero (`hh`). The
constant price vectors `1` and `2` are both equilibria, and the headline
concludes they are proportional. -/
theorem unique_of_grossSub_witness :
    ∃ t : ℝ, 0 < t ∧ (fun _ : Bool => (2 : ℝ)) = t • (fun _ : Bool => (1 : ℝ)) := by
  have hgs : GrossSub (fun p : Bool → ℝ => fun k : Bool => (∑ s, p s) / (2 * p k) - 1) := by
    intro p q hp hle hne k hk
    have hex : ∃ s, p s < q s := by
      by_contra h
      push Not at h
      exact hne (funext (fun s => le_antisymm (hle s) (h s)))
    obtain ⟨s0, hs0⟩ := hex
    have hsum : (∑ s, p s) < ∑ s, q s :=
      Finset.sum_lt_sum (fun s _ => hle s) ⟨s0, Finset.mem_univ s0, hs0⟩
    show (∑ s, p s) / (2 * p k) - 1 < (∑ s, q s) / (2 * q k) - 1
    rw [← hk]
    have hdiv : (∑ s, p s) / (2 * p k) < (∑ s, q s) / (2 * p k) :=
      div_lt_div_of_pos_right hsum (mul_pos (by norm_num) (hp k))
    linarith
  have hh : Homog (fun p : Bool → ℝ => fun k : Bool => (∑ s, p s) / (2 * p k) - 1) := by
    intro p _hp t ht
    funext k
    show (∑ s, (t • p) s) / (2 * (t • p) k) - 1 = (∑ s, p s) / (2 * p k) - 1
    have hsum : (∑ s, (t • p) s) = t * ∑ s, p s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by simp [Pi.smul_apply, smul_eq_mul])
    rw [hsum]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show 2 * (t * p k) = t * (2 * p k) by ring, mul_div_mul_left _ _ ht.ne']
  have hzp : (fun p : Bool → ℝ => fun k : Bool => (∑ s, p s) / (2 * p k) - 1)
      (fun _ : Bool => (1 : ℝ)) = 0 := by
    funext k
    show (∑ _s : Bool, (1 : ℝ)) / (2 * (1 : ℝ)) - 1 = 0
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  have hzq : (fun p : Bool → ℝ => fun k : Bool => (∑ s, p s) / (2 * p k) - 1)
      (fun _ : Bool => (2 : ℝ)) = 0 := by
    funext k
    show (∑ _s : Bool, (2 : ℝ)) / (2 * (2 : ℝ)) - 1 = 0
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  exact unique_of_grossSub hgs hh (fun _ => one_pos) (fun _ => by norm_num) hzp hzq

/-- NEGATIVE (Stage 842): the same two goods with identically zero excess
demand, dropping the single named hypothesis `hgs` (strict gross
substitutes), while `hh` (homogeneity), positivity of both price vectors
and both equilibrium equations still hold. The headline conclusion is then
false: `p = (1, 1)` and `q = (1, 2)` are both equilibria but are not
proportional. -/
theorem unique_of_grossSub_NEGATIVE :
    Homog (fun _p : Bool → ℝ => fun _k : Bool => (0 : ℝ)) ∧
    (∀ s : Bool, 0 < (fun _ : Bool => (1 : ℝ)) s) ∧
    (∀ s : Bool, 0 < (fun b : Bool => if b then (2 : ℝ) else 1) s) ∧
    (fun _p : Bool → ℝ => fun _k : Bool => (0 : ℝ)) (fun _ : Bool => (1 : ℝ)) = 0 ∧
    (fun _p : Bool → ℝ => fun _k : Bool => (0 : ℝ))
      (fun b : Bool => if b then (2 : ℝ) else 1) = 0 ∧
    ¬ ∃ t : ℝ, 0 < t ∧ (fun b : Bool => if b then (2 : ℝ) else 1)
        = t • (fun _ : Bool => (1 : ℝ)) := by
  refine ⟨fun p _hp t _ht => rfl, fun _ => one_pos, fun s => ?_, rfl, rfl, ?_⟩
  · cases s
    · norm_num
    · norm_num
  · rintro ⟨t, _ht, heq⟩
    have h1 := congrFun heq false
    have h2 := congrFun heq true
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h1 h2
    norm_num at h1 h2
    linarith

#print axioms GrossSubstitutes.unique_of_grossSub_witness
#print axioms GrossSubstitutes.unique_of_grossSub_NEGATIVE

end GrossSubstitutes

#print axioms GrossSubstitutes.unique_of_grossSub
#print axioms GrossSubstitutes.step
#print axioms GrossSubstitutes.dist_le
#print axioms GrossSubstitutes.convergence
#print axioms GrossSubstitutes.bounded
#print axioms GrossSubstitutes.limit_equilibrium
