import KnifeErgodic
import RandomContrib

/-! Stage 638: ownership shares under DEPENDENT (stationary ergodic) random returns.

Stages 605 and 607 drew the state of each period independently from a fixed law. Here the state sequence
`y : ℕ → Sx` has ANY shift-ergodic law `ν`: Markov regimes, persistent booms and busts, long memory, all allowed.
Household `h`'s return factor in state `s` is `g h s > 0`; its long-run log return is `ℓ h = ∫ log g h (y 0) dν`
(the stationary mean).

(i)   `log_sum_atTop`: if `ℓ h > ℓ k`, the summed log return ratio `∑_{i<n} [log g h (y i) − log g k (y i)] → ∞`
      for `ν`-a.e. path (635's ergodic average replaces the strong law).
(ii)  `ratio_zero_ae`: no contributions; then `x k / x h → 0` a.s.
(iii) `share_one_ae`: a unique largest `ℓ` takes the whole share a.s.
(iv)  `contrib_ratio_zero_ae`: new contributions by anyone except `k` (607's model, stage 531 `next`): a
      non-contributor with lower `ℓ` still vanishes against `h`, a.s. (607's squeeze with the ergodic comparison path).
607's `floor` (contributors are never squeezed out) holds on every path and needs no probability at all.

So 605/607's convergence results hold verbatim for dependent returns; the criterion remains the long-run
expected LOG return. Closes "Convergence of 605/607 under non-i.i.d. returns needs an ergodic theorem".
Not claimed: the stationary law of shares among contributors under dependent returns (619 covers i.i.d. windows).
Status: PROVED ON PAPER (given 634/635), Lean draft compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open MeasureTheory Filter Topology Finset

namespace ErgodicShares

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {ν : Measure (ℕ → Sx)} [IsProbabilityMeasure ν]

/-- The left shift on state paths. -/
def shift (y : ℕ → Sx) : ℕ → Sx := fun i => y (i + 1)

omit [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
lemma shift_iter (i : ℕ) (y : ℕ → Sx) : shift^[i] y 0 = y i := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift]

/-- Any function of the current state is integrable (finitely many states). -/
lemma integrable_state (φ : Sx → ℝ) : Integrable (fun y : ℕ → Sx => φ (y 0)) ν := by
  have hφ : Measurable φ := measurable_of_countable _
  have h0 : Measurable (fun y : ℕ → Sx => y 0) := measurable_pi_apply 0
  exact (integrable_map_measure hφ.aestronglyMeasurable h0.aemeasurable).1 Integrable.of_finite

omit [Fintype Hh] in
/-- The mean log return ratio is the difference of long-run log returns. -/
lemma mean_d (g : Hh → Sx → ℝ) (h k : Hh) :
    ∫ y, RandomShares.d g h k (y 0) ∂ν =
      ∫ y, Real.log (g h (y 0)) ∂ν - ∫ y, Real.log (g k (y 0)) ∂ν := by
  unfold RandomShares.d
  exact integral_sub (integrable_state (fun s => Real.log (g h s)))
    (integrable_state (fun s => Real.log (g k s)))

omit [Fintype Hh] in
/-- (i) The summed log return ratio diverges along a.e. path. -/
theorem log_sum_atTop (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} {h k : Hh}
    (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν) :
    ∀ᵐ y ∂ν, Tendsto (fun n => ∑ i ∈ range n, RandomShares.d g h k (y i)) atTop atTop := by
  have hpos : 0 < ∫ y, RandomShares.d g h k (y 0) ∂ν := by rw [mean_d]; linarith
  filter_upwards [KnifeErgodic.ergodic_average hν (integrable_state (RandomShares.d g h k))] with y hy
  refine SelectionAS.sum_atTop hpos (hy.congr fun n => ?_)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [shift_iter]

omit [Fintype Hh] in
/-- (ii) No contributions: the lower long-run log return vanishes relative to the higher, a.s. -/
theorem ratio_zero_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h k : Hh}
    (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t, x y (t + 1) h / x y (t + 1) k = x y t h / x y t k * (g h (y t) / g k (y t))) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  filter_upwards [log_sum_atTop hν hgap] with y hsum
  have hlog : Tendsto (fun n => Real.log (x y n h / x y n k)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ hsum).congr fun n =>
      (RandomShares.log_ratio_sum hg (hx y) (ω := y) (hstep y) n).symm
  have hrat : Tendsto (fun n => x y n h / x y n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hx y n h) (hx y n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

/-- (iii) A unique largest long-run log return takes the whole share, a.s. -/
theorem share_one_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k = x y t h / x y t k * (g h (y t) / g k (y t))) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n h / ∑ k, x y n k) atTop (𝓝 1) := by
  have hall : ∀ᵐ y ∂ν, ∀ k, k ≠ h → Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k = h
    · exact Eventually.of_forall fun _ hc => absurd hk hc
    · filter_upwards [ratio_zero_ae hν hg (hgap k hk) hx (fun y t => hstep y t k)] with y hy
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

/-- (iv) With contributions by others: a non-contributor with lower long-run log return vanishes, a.s. -/
theorem contrib_ratio_zero_ae (hν : Ergodic shift ν) {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s)
    {h k : Hh} (hgap : ∫ y, Real.log (g k (y 0)) ∂ν < ∫ y, Real.log (g h (y 0)) ∂ν)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 ≤ x y t j) (hxh : ∀ y t, 0 < x y t h)
    (hnext : ∀ y t, x y (t + 1) = ShareDynamics.next (x y t) (fun j => g j (y t)) (e t))
    (hx0 : ∀ y, 0 < x y 0 k) :
    ∀ᵐ y ∂ν, Tendsto (fun n => x y n k / x y n h) atTop (𝓝 0) := by
  let c : (ℕ → Sx) → ℕ → Hh → ℝ := fun y n j =>
    RandomContrib.cmp (fun j => if j = h ∨ j = k then x y 0 j else 1) g y n j
  have hc : ∀ y t j, 0 < c y t j := fun y t j => by
    refine mul_pos ?_ (prod_pos fun i _ => hg j _)
    dsimp only
    split_ifs with hj
    · rcases hj with rfl | rfl
      · exact hxh y 0
      · exact hx0 y
    · exact one_pos
  have hcstep : ∀ y t, c y (t + 1) h / c y (t + 1) k = c y t h / c y t k * (g h (y t) / g k (y t)) :=
    fun y t => by
      simp only [c, RandomContrib.cmp, prod_range_succ]
      have h1 := hc y t h
      have h2 := hc y t k
      simp only [c, RandomContrib.cmp] at h1 h2
      field_simp [(hg k (y t)).ne']
  have hlim := ratio_zero_ae hν hg hgap hc hcstep
  filter_upwards [hlim] with y hy
  have hle : ∀ n, x y n k / x y n h ≤ c y n k / c y n h := by
    intro n
    induction n with
    | zero =>
      simp only [c, RandomContrib.cmp, range_zero, prod_empty, mul_one, true_or, or_true, ite_true]
      exact le_refl _
    | succ n ih =>
      rw [hnext y n]
      refine (RandomContrib.ratio_le (hx y n) (fun j => (hg j _).le) (he n) (hxh y n) (hg h _)
        (hek n)).trans ?_
      have hstep' : c y (n + 1) k / c y (n + 1) h = c y n k / c y n h * (g k (y n) / g h (y n)) := by
        simp only [c, RandomContrib.cmp, prod_range_succ]
        have h1 := hc y n h
        have h2 := hc y n k
        simp only [c, RandomContrib.cmp] at h1 h2
        field_simp [(hg h (y n)).ne']
      rw [hstep']
      exact mul_le_mul_of_nonneg_right ih (div_nonneg (hg k _).le (hg h _).le)
  have hnn : ∀ n, 0 ≤ x y n k / x y n h := fun n => div_nonneg (hx y n k) (hxh y n).le
  exact squeeze_zero hnn hle hy

/-! ## Concrete witness and NEGATIVE for `share_one_ae`

One state (`Sx = Fin 1`) with `ν = dirac (fun _ => 0)`, so the shift is
ergodic (checked in the proof), two households with return factors
`g h s = ![2, 1] h` and holdings `x y t = ![2 ^ t, 1]`. The NEGATIVE
keeps the same state law but equalises the returns at `g = fun _ _ => 1`
with constant holdings `![1, 1]`, dropping the named hypothesis
`hgap`; `hν`, `hg`, `hx` and `hstep` are retained and the share of
household `0` is constantly `1 / 2`. -/

/-- Non-vacuity witness. Every hypothesis of `share_one_ae` holds for
the concrete model (`hν` checked in the proof, `hg`, `hx` and `hstep`
directly, `hgap : log 1 < log 2`), and the headline is applied by
name: almost surely household `0`'s share tends to `1`. -/
theorem share_one_ae_witness :
    ∀ᵐ _y ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))),
      Tendsto (fun n => ![(2 : ℝ) ^ n, 1] 0 / ∑ k, ![(2 : ℝ) ^ n, 1] k)
        atTop (𝓝 1) := by
  have hmeas : Measurable (shift (Sx := Fin 1)) := by
    unfold shift
    exact Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  have hν : Ergodic shift (Measure.dirac (fun _ : ℕ => (0 : Fin 1))) := by
    refine ⟨⟨hmeas, ?_⟩, ⟨fun {s} _ _ => ?_⟩⟩
    · exact Measure.map_dirac' hmeas (fun _ : ℕ => (0 : Fin 1))
    · rw [Filter.eventuallyEmptyOrUniv_iff]
      by_cases ha : (fun _ : ℕ => (0 : Fin 1)) ∈ s
      · exact Or.inl (by rwa [MeasureTheory.ae_dirac_eq])
      · exact Or.inr (by rwa [MeasureTheory.ae_dirac_eq])
  refine share_one_ae (ν := Measure.dirac (fun _ : ℕ => (0 : Fin 1)))
    (g := fun h _ => ![2, 1] h) (h := 0)
    (x := fun _ t => ![(2 : ℝ) ^ t, 1]) hν ?_ ?_ ?_ ?_
  · intro h s
    fin_cases h <;> norm_num
  · intro k hk
    fin_cases k
    · exact absurd rfl hk
    · have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      simp [hlog]
  · intro y t h
    fin_cases h
    · exact pow_pos (by norm_num) t
    · norm_num
  · intro y t k
    fin_cases k
    · have h2 : (2 : ℝ) ^ (t + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2' : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
      simp [h2, h2']
    · norm_num [pow_succ]

/-- NEGATIVE. The same one-state law `ν = dirac (fun _ => 0)` as the
witness, but both return factors equal `1` and holdings are constantly
`![1, 1]`: `hν`, `hg`, `hx` and `hstep` are retained, while the named
hypothesis `hgap` of `share_one_ae` is dropped, since `log 1 = log 1`.
The conclusion fails: household `0`'s share is constantly `1 / 2`,
which does not tend to `1`. -/
theorem share_one_ae_hgap_drop_NEGATIVE :
    Ergodic shift (Measure.dirac (fun _ : ℕ => (0 : Fin 1))) ∧
      (∀ (h : Fin 2) (s : Fin 1), 0 < (fun _ _ => (1 : ℝ)) h s) ∧
      (∀ (_y : ℕ → Fin 1) (_t : ℕ) (h : Fin 2), 0 < (![1, 1] : Fin 2 → ℝ) h) ∧
      (∀ (_y : ℕ → Fin 1) (_t : ℕ) (k : Fin 2),
        (![1, 1] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) k =
          (![1, 1] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) k * ((1 : ℝ) / 1)) ∧
      ¬ (∀ k : Fin 2, k ≠ 0 →
          ∫ y, Real.log ((fun _ _ => (1 : ℝ)) k (y 0))
              ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))) <
            ∫ y, Real.log ((fun _ _ => (1 : ℝ)) 0 (y 0))
              ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1)))) ∧
      ¬ ∀ᵐ _y ∂(Measure.dirac (fun _ : ℕ => (0 : Fin 1))),
          Tendsto (fun _n : ℕ => (![1, 1] : Fin 2 → ℝ) 0 /
            ∑ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k) atTop (𝓝 1) := by
  have hmeas : Measurable (shift (Sx := Fin 1)) := by
    unfold shift
    exact Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  have hν : Ergodic shift (Measure.dirac (fun _ : ℕ => (0 : Fin 1))) := by
    refine ⟨⟨hmeas, ?_⟩, ⟨fun {s} _ _ => ?_⟩⟩
    · exact Measure.map_dirac' hmeas (fun _ : ℕ => (0 : Fin 1))
    · rw [Filter.eventuallyEmptyOrUniv_iff]
      by_cases ha : (fun _ : ℕ => (0 : Fin 1)) ∈ s
      · exact Or.inl (by rwa [MeasureTheory.ae_dirac_eq])
      · exact Or.inr (by rwa [MeasureTheory.ae_dirac_eq])
  refine ⟨hν, fun _ _ => one_pos,
    fun _ _ h => by fin_cases h <;> norm_num,
    fun _ _ k => by fin_cases k <;> norm_num, ?_, ?_⟩
  · intro hgap
    have h := hgap 1 (by norm_num)
    simp at h
  · intro hlim
    obtain ⟨y, hy⟩ := hlim.exists
    obtain ⟨n, hn⟩ :=
      (hy.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)).exists
    norm_num [Fin.sum_univ_two] at hn

end ErgodicShares

end

#print axioms ErgodicShares.log_sum_atTop
#print axioms ErgodicShares.share_one_ae
#print axioms ErgodicShares.contrib_ratio_zero_ae
#print axioms ErgodicShares.share_one_ae_witness
#print axioms ErgodicShares.share_one_ae_hgap_drop_NEGATIVE
