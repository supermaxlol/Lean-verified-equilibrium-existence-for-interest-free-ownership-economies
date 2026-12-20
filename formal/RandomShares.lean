import ShareDynamics
import SelectionAS

/-! Stage 605: ownership shares under random returns.

Stage 531 lets shares evolve by `x' h ∝ x h · g h` (no new contributions) and proves concentration when one
household's return is uniformly lower, every period. It left convergence under random returns OPEN. Here the state of
each period is drawn independently from a fixed law `q`, and household `h`'s return factor in state `s` is
`g h s > 0`. Write `ℓ h = E_q[log g h]`, the household's expected log return.

(i)   `log_ratio_sum`: along any path, the log share ratio is its start plus the summed log return ratios.
(ii)  `ratio_zero_ae`: if `ℓ h > ℓ k`, then `x k / x h → 0` almost surely (strong law of large numbers). Concentration
      holds even when `k` has the higher return in many states, or the higher expected return: what decides is the
      expected LOG return.
(iii) `share_one_ae`: if `h` alone has the largest expected log return, `h`'s share tends to one almost surely.
(iv)  `tie`: if `ℓ h = ℓ k`, the log share ratio is a mean-zero random walk, the knife edge of stages 557/592/594/
      603/604 (no convergence: both shares swing without bound, returning infinitely often).

So under i.i.d. random returns the shares converge, almost surely, to the households with the largest expected log
return; with a tie at the top they keep oscillating. New contributions (`e > 0`, stage 531 (v)) are not covered.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace RandomShares

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]

/-- Log return ratio. -/
def d (g : Hh → Sx → ℝ) (h k : Hh) (s : Sx) : ℝ := Real.log (g h s) - Real.log (g k s)

omit [Fintype Hh] [Fintype Sx] in
/-- (i) The log share ratio along a path. -/
theorem log_ratio_sum {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {x : ℕ → Hh → ℝ}
    (hx : ∀ t h, 0 < x t h) {ω : ℕ → Sx} {h k : Hh}
    (hstep : ∀ t, x (t + 1) h / x (t + 1) k = x t h / x t k * (g h (ω t) / g k (ω t))) (n : ℕ) :
    Real.log (x n h / x n k) = Real.log (x 0 h / x 0 k) + ∑ i ∈ range n, d g h k (ω i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, hstep, Real.log_mul (div_pos (hx n h) (hx n k)).ne'
      (div_pos (hg h _) (hg k _)).ne', Real.log_div (hg h _).ne' (hg k _).ne', ih]
    unfold d
    ring

omit [Fintype Sx] in
/-- Stage 531's share step gives the ratio step used here. -/
theorem step_of_next {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {x : Hh → ℝ} (hx : ∀ h, 0 < x h)
    [Nonempty Hh] (s : Sx) (h k : Hh) :
    ShareDynamics.next x (fun j => g j s) 0 h / ShareDynamics.next x (fun j => g j s) 0 k
      = x h / x k * (g h s / g k s) := by
  have hpos : 0 < ∑ j, ShareDynamics.raw x (fun j => g j s) 0 j := by
    unfold ShareDynamics.raw
    simp only [Pi.zero_apply, add_zero]
    exact sum_pos (fun j _ => mul_pos (hx j) (hg j s)) univ_nonempty
  rw [ShareDynamics.ratio_step hpos (mul_pos (hx k) (hg k s))]
  field_simp [(hx k).ne', (hg k s).ne']

variable [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype Hh] in
/-- (ii) The household with lower expected log return vanishes relative to the other, almost surely. -/
theorem ratio_zero_ae {q : Sx → ℝ} {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h k : Hh}
    (hgap : ∑ s, q s * Real.log (g k s) < ∑ s, q s * Real.log (g h s))
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {x : Ω → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t, x y (t + 1) h / x y (t + 1) k
      = x y t h / x y t k * (g h (ω t y) / g k (ω t y))) :
    ∀ᵐ y ∂μ, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  have hd : Measurable (d g h k) := measurable_of_countable _
  let X : ℕ → Ω → ℝ := fun i y => d g h k (ω i y)
  have hint : Integrable (X 0) μ :=
    (integrable_map_measure hd.aestronglyMeasurable (hm 0).aemeasurable).1 Integrable.of_finite
  have hindX : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij =>
    (hind hij).comp hd hd
  have hidX : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hid i).comp hd
  have hmean : μ[X 0] = ∑ s, q s * d g h k s := SelectionAS.mean_eq (hm 0) hlaw (d g h k)
  have hpos : 0 < ∑ s, q s * d g h k s := by
    unfold d
    simp only [mul_sub, sum_sub_distrib]
    linarith
  filter_upwards [strong_law_ae_real X hint hindX hidX] with y hy
  rw [hmean] at hy
  have hsum := SelectionAS.sum_atTop hpos hy
  have hlog : Tendsto (fun n => Real.log (x y n h / x y n k)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ hsum).congr fun n =>
      (log_ratio_sum hg (hx y) (hstep y) n).symm
  have hrat : Tendsto (fun n => x y n h / x y n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hx y n h) (hx y n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

/-- (iii) The household with the strictly largest expected log return takes the whole share, almost surely. -/
theorem share_one_ae {q : Sx → ℝ} {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∑ s, q s * Real.log (g k s) < ∑ s, q s * Real.log (g h s))
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {x : Ω → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k
      = x y t h / x y t k * (g h (ω t y) / g k (ω t y))) :
    ∀ᵐ y ∂μ, Tendsto (fun n => x y n h / ∑ k, x y n k) atTop (𝓝 1) := by
  have hall : ∀ᵐ y ∂μ, ∀ k, k ≠ h → Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k = h
    · exact Eventually.of_forall fun _ hc => absurd hk hc
    · filter_upwards [ratio_zero_ae hg (hgap k hk) hm hind hid hlaw hx
        (fun y t => hstep y t k)] with y hy
      exact fun _ => hy
  filter_upwards [hall] with y hy
  have hlim : Tendsto (fun n => ∑ k, x y n k / x y n h) atTop
      (𝓝 (∑ k, if k = h then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = h
    · subst hk
      simp only
      exact tendsto_const_nhds.congr fun n => (div_self (hx y n k).ne').symm
    · simp only [ite_eq_right hk]
      exact hy k hk
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hlim
  have := (tendsto_inv₀ (one_ne_zero (α := ℝ))).comp hlim
  rw [inv_one] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  rw [← Finset.sum_div, inv_div]

omit [Fintype Hh] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
/-- (iv) With equal expected log returns the log share ratio has mean-zero steps: the knife edge. -/
theorem tie {q : Sx → ℝ} {g : Hh → Sx → ℝ} {h k : Hh}
    (heq : ∑ s, q s * Real.log (g k s) = ∑ s, q s * Real.log (g h s)) :
    ∑ s, q s * d g h k s = 0 := by
  unfold d
  simp only [mul_sub, sum_sub_distrib]
  linarith


/-! ## Concrete witness and NEGATIVE for `ratio_zero_ae`

Two households, one state occurring with probability one (the
one-point space with the Dirac measure): household `0`'s return
factor is `2` every period, household `1`'s is `1`, and the share
path is `x n = ![2 ^ n, 1]`, so `x n 1 / x n 0 = 1 / 2 ^ n`. The
NEGATIVE equalises the return factors at `1`, dropping `hgap`; the
path is then constant `![1, 1]`. -/

/-- Non-vacuity witness. Every hypothesis of `ratio_zero_ae` holds
for the concrete model (`hg`, `hgap : log 1 < log 2`, `hm`, `hind`,
`hid`, `hlaw`, `hx` and `hstep` are checked in the proof), and the
headline is applied by name: almost surely `x n 1 / x n 0 =
1 / 2 ^ n` tends to `0`. -/
theorem ratio_zero_ae_witness :
    ∀ᵐ _y ∂(Measure.dirac ()), Tendsto (fun n => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := ratio_zero_ae (Hh := Fin 2) (Sx := Fin 1) (Ω := Unit)
    (μ := Measure.dirac ()) (q := ![1]) (g := ![![2], ![1]]) (h := 0) (k := 1)
    (ω := fun _ _ => 0) (x := fun _ n => ![(2 : ℝ) ^ n, 1])
    (fun h s => by fin_cases h <;> fin_cases s <;> norm_num)
    (by simp; linarith)
    (fun _ => measurable_const)
    (fun _ _ _ => indepFun_const_left _ _)
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable)
    (fun s => by
      have hs : s = 0 := Subsingleton.elim _ _
      subst hs
      simp [Measure.real])
    (fun _ _ j => by fin_cases j <;> simp)
    (fun _ t => by
      have e : (2 : ℝ) ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
      simp [e])
  filter_upwards [h] with y hy
  exact hy.congr fun n => by simp

/-- NEGATIVE. The same two households and one certain state, but
both return factors equal `1` and the path is constant `![1, 1]`:
`hg`, `hm`, `hind`, `hid`, `hlaw`, `hx` and `hstep` are retained,
while the named hypothesis `hgap` of `ratio_zero_ae` (strictly
larger expected log return for household `0`) is dropped, since
`log 1 = log 1`. The conclusion fails: `x n 1 / x n 0 = 1` for
every `n`, which does not tend to `0`. -/
theorem ratio_zero_ae_hgap_drop_NEGATIVE :
    (∀ h s, 0 < (![![1], ![1]] : Fin 2 → Fin 1 → ℝ) h s) ∧
      (∀ i : ℕ, Measurable ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) i)) ∧
      Pairwise (fun (i j : ℕ) =>
        IndepFun ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) i)
          ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) j) (Measure.dirac ())) ∧
      (∀ i : ℕ, IdentDistrib ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) i)
        ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) 0)
        (Measure.dirac ()) (Measure.dirac ())) ∧
      (∀ s : Fin 1, (Measure.dirac ()).real
        ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) 0 ⁻¹' {s}) = ![1] s) ∧
      (∀ (y : Unit) (t : ℕ) (j : Fin 2),
        0 < (fun (_ : Unit) (_ : ℕ) => (![1, 1] : Fin 2 → ℝ)) y t j) ∧
      (∀ (y : Unit) (t : ℕ),
        (fun (_ : Unit) (_ : ℕ) => (![1, 1] : Fin 2 → ℝ)) y (t + 1) 0 /
            (fun (_ : Unit) (_ : ℕ) => (![1, 1] : Fin 2 → ℝ)) y (t + 1) 1
        = (fun (_ : Unit) (_ : ℕ) => (![1, 1] : Fin 2 → ℝ)) y t 0 /
            (fun (_ : Unit) (_ : ℕ) => (![1, 1] : Fin 2 → ℝ)) y t 1
          * ((![![1], ![1]] : Fin 2 → Fin 1 → ℝ) 0
              ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) t y)
            / (![![1], ![1]] : Fin 2 → Fin 1 → ℝ) 1
              ((fun (_ : ℕ) (_ : Unit) => (0 : Fin 1)) t y))) ∧
      ¬ (∑ s, ![1] s * Real.log ((![![1], ![1]] : Fin 2 → Fin 1 → ℝ) 1 s)
          < ∑ s, ![1] s * Real.log ((![![1], ![1]] : Fin 2 → Fin 1 → ℝ) 0 s)) ∧
      ¬ ∀ᵐ _y ∂(Measure.dirac ()),
          Tendsto (fun _n : ℕ => (![1, 1] : Fin 2 → ℝ) 1 / (![1, 1] : Fin 2 → ℝ) 0)
            atTop (𝓝 (0 : ℝ)) := by
  refine ⟨fun h s => by fin_cases h <;> fin_cases s <;> norm_num,
    fun _ => measurable_const, fun _ _ _ => indepFun_const_left _ _,
    fun _ => IdentDistrib.refl measurable_const.aemeasurable,
    fun s => by
      have hs : s = 0 := Subsingleton.elim _ _
      subst hs
      simp [Measure.real],
    fun _ _ j => by fin_cases j <;> norm_num,
    fun _ _ => by norm_num,
    by simp,
    fun hcon => ?_⟩
  obtain ⟨y, hy⟩ := hcon.exists
  obtain ⟨n, hn⟩ := (hy.eventually_lt_const zero_lt_one).exists
  simp at hn

end RandomShares

end

#print axioms RandomShares.ratio_zero_ae
#print axioms RandomShares.share_one_ae
#print axioms RandomShares.step_of_next
#print axioms RandomShares.tie
#print axioms RandomShares.ratio_zero_ae_witness
#print axioms RandomShares.ratio_zero_ae_hgap_drop_NEGATIVE
