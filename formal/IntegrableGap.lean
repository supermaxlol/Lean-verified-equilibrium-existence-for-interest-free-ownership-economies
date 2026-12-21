import BirkhoffBounded

/-! Stage 626: unbounded log returns.

Stages 624–625 assume log returns bounded (returns in `[gmin, Gmax]`). Driving a non-contributor out needs only that
its cumulative log-return gap drifts to `−∞`, a one-sided statement. That follows from Garsia's maximal lemma for
integrable functions, with no limit theory.

(i)   `maximal'`: Garsia's lemma for integrable `φ` on a finite invariant measure.
(ii)  `Unb_invariant'`: the set where sums are unbounded above is invariant (no bound on `φ`).
(iii) `drift`: if `∫_A φ < 0` for every invariant event `A` of positive measure, then almost surely the sums of
      `φ + 1/(m+1)` are bounded above for some `m`, so `S n φ → −∞`. No ergodicity.
(iv)  `shares_drift`: returns `g t = G (T^t ω) > 0` with integrable log-return gap `log G k − log G h`; if the gap
      has negative mean on every invariant event, a non-contributor `k` is driven out against `h` almost surely.
(v)   `shares_ergodic_int`: the ergodic case, assuming only `E[log G k − log G h] < 0` (integrable, unbounded).

Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter Finset

namespace IntegrableGap
open BirkhoffBounded

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {φ : Ω → ℝ}

/-- Sum of absolute values along the orbit. -/
def A (T : Ω → Ω) (φ : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := ∑ j ∈ range n, |φ (T^[j] x)|

omit [MeasurableSpace Ω] in
theorem abs_S_le' {k n : ℕ} (hk : k ≤ n) (x : Ω) : |S T φ k x| ≤ A T φ n x := by
  show |∑ j ∈ range k, φ (T^[j] x)| ≤ _
  calc |∑ j ∈ range k, φ (T^[j] x)| ≤ ∑ j ∈ range k, |φ (T^[j] x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, |φ (T^[j] x)| :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => abs_nonneg _

omit [MeasurableSpace Ω] in
theorem abs_M_le' (n : ℕ) (x : Ω) : |M T φ n x| ≤ A T φ n x := by
  obtain ⟨k, hk, e⟩ := M_eq_S (T := T) (φ := φ) n x
  rw [e]; exact abs_S_le' hk x

theorem A_integrable {ν : Measure Ω} (hT : MeasurePreserving T ν ν) (hφ : Integrable φ ν) (n : ℕ) :
    Integrable (A T φ n) ν := by
  unfold A
  exact integrable_finsetSum _ fun j _ => ((hT.iterate j).integrable_comp_of_integrable hφ).abs

theorem M_integrable {ν : Measure Ω} (hT : MeasurePreserving T ν ν) (hφm : Measurable φ) (hφ : Integrable φ ν)
    (n : ℕ) : Integrable (M T φ n) ν :=
  (A_integrable hT hφ n).mono' (M_measurable hT.measurable hφm n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_M_le' n x)

/-- (i) Garsia's maximal lemma, integrable version. -/
theorem maximal' {ν : Measure Ω} (hT : MeasurePreserving T ν ν) (hφm : Measurable φ) (hφ : Integrable φ ν)
    (n : ℕ) : 0 ≤ ∫ x in {x | 0 < M T φ n x}, φ x ∂ν := by
  set E := {x | 0 < M T φ n x}
  have hMm := M_measurable hT.measurable hφm n
  have hE : MeasurableSet E := measurableSet_lt measurable_const hMm
  have hMi := M_integrable hT hφm hφ n
  have hMTi : Integrable (fun x => M T φ n (T x)) ν := hT.integrable_comp_of_integrable hMi
  have h1 : ∫ x in E, (M T φ n x - M T φ n (T x)) ∂ν ≤ ∫ x in E, φ x ∂ν :=
    setIntegral_mono_on (hMi.sub hMTi).integrableOn hφ.integrableOn hE fun x hx => by
      have := M_step (T := T) (φ := φ) n x hx
      linarith
  have h2 : ∫ x in E, (M T φ n x - M T φ n (T x)) ∂ν
      = ∫ x in E, M T φ n x ∂ν - ∫ x in E, M T φ n (T x) ∂ν :=
    integral_sub hMi.integrableOn hMTi.integrableOn
  have h3 : ∫ x in E, M T φ n x ∂ν = ∫ x, M T φ n x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 := M_nonneg (T := T) (φ := φ) n x
      simp only [E, Set.mem_ofPred_eq, not_lt] at hx
      linarith
  have h4 : ∫ x in E, M T φ n (T x) ∂ν ≤ ∫ x, M T φ n (T x) ∂ν :=
    setIntegral_le_integral hMTi (Eventually.of_forall fun x => M_nonneg n (T x))
  have h5 : ∫ x, M T φ n (T x) ∂ν = ∫ x, M T φ n x ∂ν := by
    rw [← integral_map hT.measurable.aemeasurable hMm.aestronglyMeasurable, hT.map_eq]
  linarith

omit [MeasurableSpace Ω] in
/-- (ii) Invariance of the unbounded set, no bound on `φ`. -/
theorem Unb_invariant' : T ⁻¹' Unb T φ = Unb T φ := by
  ext x
  simp only [Set.mem_preimage, Unb, Set.mem_ofPred_eq]
  constructor
  · intro h R
    obtain ⟨n, hn⟩ := h ⌈(R : ℝ) + |φ x|⌉₊
    refine ⟨n + 1, ?_⟩
    show (R : ℝ) < birkhoffSum T φ (n + 1) x
    rw [birkhoffSum_succ_apply']
    have := Nat.le_ceil ((R : ℝ) + |φ x|)
    linarith [neg_abs_le (φ x)]
  · intro h R
    obtain ⟨n, hn⟩ := h ⌈(R : ℝ) + |φ x| + 1⌉₊
    have hc := Nat.le_ceil ((R : ℝ) + |φ x| + 1)
    rcases n with _ | m
    · simp [S, birkhoffSum_zero_apply] at hn
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith [abs_nonneg (φ x)]
    · refine ⟨m, ?_⟩
      have e : S T φ (m + 1) x = φ x + S T φ m (T x) := birkhoffSum_succ_apply' T φ m x
      rw [e] at hn
      linarith [le_abs_self (φ x)]

/-- Garsia on a finite invariant measure carried by the unbounded set gives `∫ ψ ≥ 0`. -/
theorem int_nonneg_of_unb' {ν : Measure Ω} [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {ψ : Ω → ℝ}
    (hψm : Measurable ψ) (hψ : Integrable ψ ν) (hU : ∀ᵐ x ∂ν, x ∈ Unb T ψ) : 0 ≤ ∫ x, ψ x ∂ν := by
  set E : ℕ → Set Ω := fun n => {x | 0 < M T ψ n x}
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    measurableSet_lt measurable_const (M_measurable hT.measurable hψm n)
  have hmono : Monotone E := monotone_nat_of_le_succ fun n x hx => by
    show 0 < max (M T ψ n x) (S T ψ (n + 1) x)
    exact hx.trans_le (le_max_left _ _)
  have hlim := tendsto_setIntegral_of_monotone hEm hmono hψ.integrableOn
  have hge : 0 ≤ ∫ x in ⋃ n, E n, ψ x ∂ν :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => maximal' hT hψm hψ n)
  have hcov : ∀ᵐ x ∂ν, x ∈ ⋃ n, E n := hU.mono fun x hx => by
    obtain ⟨n, hn⟩ := hx 0
    exact Set.mem_iUnion.2 ⟨n, (by simpa using hn : (0 : ℝ) < S T ψ n x).trans_le (S_le_M n n le_rfl x)⟩
  have hae : (⋃ n, E n) =ᵐ[ν] (Set.univ : Set Ω) := ae_eq_univ.2 (ae_iff.1 hcov)
  rw [setIntegral_congr_set hae, Measure.restrict_univ] at hge
  exact hge

omit [MeasurableSpace Ω] in
theorem S_add_const (ψ : Ω → ℝ) (c : ℝ) (n : ℕ) (x : Ω) :
    S T (fun y => ψ y + c) n x = S T ψ n x + n * c := by
  show ∑ k ∈ range n, (ψ (T^[k] x) + c) = ∑ k ∈ range n, ψ (T^[k] x) + n * c
  rw [sum_add_distrib]; simp

/-- The set where no positive drift correction keeps the sums bounded. -/
def B (T : Ω → Ω) (φ : Ω → ℝ) : Set Ω := ⋂ m : ℕ, Unb T (fun y => φ y + 1 / ((m : ℝ) + 1))

/-- (iii) Negative mean on every invariant event of positive measure: sums drift to `−∞` almost surely. -/
theorem drift {μ : Measure Ω} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hφm : Measurable φ)
    (hφ : Integrable φ μ)
    (hneg : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A = A → 0 < μ A → ∫ x in A, φ x ∂μ < 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n => S T φ n x) atTop atBot := by
  have hcm : ∀ m : ℕ, Measurable fun y => φ y + 1 / ((m : ℝ) + 1) := fun m => hφm.add measurable_const
  have hBm : MeasurableSet (B T φ) := MeasurableSet.iInter fun m => Unb_measurable hT.measurable (hcm m)
  have hBinv : T ⁻¹' B T φ = B T φ := by
    unfold B; rw [Set.preimage_iInter]
    exact congrArg Set.iInter (funext fun m => Unb_invariant')
  have hB0 : μ (B T φ) = 0 := by
    by_contra hne
    have hlt := hneg _ hBm hBinv (pos_iff_ne_zero.2 hne)
    set ν := μ.restrict (B T φ)
    have hν : MeasurePreserving T ν ν := by
      have := hT.restrict_preimage hBm
      rwa [hBinv] at this
    have hmem : ∀ᵐ x ∂ν, x ∈ B T φ := ae_restrict_mem hBm
    set I := ∫ x in B T φ, φ x ∂μ
    set r := μ.real (B T φ)
    obtain ⟨m, hm⟩ := exists_nat_gt (r / (-I))
    have hI : 0 < -I := by linarith
    have hmI : r / ((m : ℝ) + 1) < -I := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hI] at hm
      nlinarith [measureReal_nonneg (μ := μ) (s := B T φ)]
    have hge := int_nonneg_of_unb' hν (hcm m) ((hφ.restrict).add (integrable_const _))
      (hmem.mono fun x hx => Set.mem_iInter.1 hx m)
    rw [integral_add hφ.restrict (integrable_const _), integral_const, smul_eq_mul] at hge
    have hr : ν.real Set.univ = r := by
      simp [ν, r, Measure.real, Measure.restrict_apply MeasurableSet.univ]
    rw [hr] at hge
    have : r * (1 / ((m : ℝ) + 1)) = r / ((m : ℝ) + 1) := by ring
    linarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with x hx
  simp only [B, Set.mem_iInter, not_forall] at hx
  obtain ⟨m, hm⟩ := hx
  simp only [Unb, Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hm
  obtain ⟨R, hR⟩ := hm
  have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hlin : Tendsto (fun n : ℕ => (R : ℝ) + (-(1 / ((m : ℝ) + 1))) * n) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  refine tendsto_atBot_mono (fun n => ?_) hlin
  have := hR n
  rw [S_add_const] at this
  linarith

/-- In the ergodic case, a negative overall mean suffices. -/
theorem drift_ergodic {μ : Measure Ω} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hφm : Measurable φ) (hφ : Integrable φ μ) (hneg : ∫ x, φ x ∂μ < 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n => S T φ n x) atTop atBot := by
  refine drift hT hφm hφ fun A hA hinv hpos => ?_
  rcases herg.toPreErgodic.measure_self_or_compl_eq_zero hA.nullMeasurableSet
      (Filter.EventuallyEq.of_eq hinv) with h0 | h1
  · exact absurd h0 hpos.ne'
  · have hall : ∀ᵐ x ∂μ, x ∈ A := ae_iff.2 h1
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hall.mono fun x hx hn => absurd hx hn)]
    exact hneg

/-! (iv)–(v) Shares with unbounded log returns. -/

section Shares
open PathwiseShares

variable {H : Type*} [Fintype H] [Nonempty H] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- (iv) No ergodicity, no bound on log returns. -/
theorem shares_drift (hT : MeasurePreserving T μ μ) {G : Ω → H → ℝ} (hGpos : ∀ ω j, 0 < G ω j)
    {h k : H} (hFm : Measurable fun ω => Real.log (G ω k) - Real.log (G ω h))
    (hFi : Integrable (fun ω => Real.log (G ω k) - Real.log (G ω h)) μ)
    {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t j, 0 ≤ E ω t j) {x0 : H → ℝ} (hx0 : ∀ j, 0 < x0 j)
    (hek : ∀ ω t, E ω t k = 0)
    (hneg : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
      ∫ ω in A, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0) := by
  filter_upwards [drift hT hFm hFi hneg] with ω hω
  exact ratio_zero hx0 (fun t j => hGpos _ j) (hE ω) (hek ω) (hω.congr fun n => rfl)

/-- (v) Ergodic, unbounded: a negative expected log-return gap drives the non-contributor out a.s. -/
theorem shares_ergodic_int (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) {G : Ω → H → ℝ}
    (hGpos : ∀ ω j, 0 < G ω j) {h k : H} (hFm : Measurable fun ω => Real.log (G ω k) - Real.log (G ω h))
    (hFi : Integrable (fun ω => Real.log (G ω k) - Real.log (G ω h)) μ)
    {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t j, 0 ≤ E ω t j) {x0 : H → ℝ} (hx0 : ∀ j, 0 < x0 j)
    (hek : ∀ ω t, E ω t k = 0) (hneg : ∫ ω, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0) := by
  filter_upwards [drift_ergodic hT herg hFm hFi hneg] with ω hω
  exact ratio_zero hx0 (fun t j => hGpos _ j) (hE ω) (hek ω) (hω.congr fun n => rfl)


/-! ## Concrete witness and NEGATIVE for `shares_ergodic_int`

Two households starting at `![1 / 2, 1 / 2]`, no contributions, and the
one-point probability space with `T = id` (measure-preserving and ergodic,
checked in the proof) and returns `G = ![2, 1]`, so the log-return gap
`log 1 - log 2` is integrable (constant) and negative. The NEGATIVE
equalises the returns at `![1, 1]`, dropping the named hypothesis `hneg`;
every other hypothesis is retained and the share ratio is constantly `1`. -/

/-- Non-vacuity witness. Every hypothesis of `shares_ergodic_int` holds for
the concrete model (`hT`, `herg`, `hGpos`, `hFm`, `hFi`, `hE`, `hx0`,
`hek` and `hneg : log 1 - log 2 < 0` are checked in the proof), and the
headline is applied by name: almost surely `x n 1 / x n 0` tends to `0`. -/
theorem shares_ergodic_int_witness :
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
          ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
          / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0) := by
  have herg : Ergodic id (Measure.dirac ()) := by
    refine ⟨MeasurePreserving.id _, ?_⟩
    constructor
    intro s _ _
    rw [eventuallyEmptyOrUniv_iff]
    by_cases hs : () ∈ s
    · exact Or.inl (Eventually.of_forall fun x => by
        have hx : x = () := Subsingleton.elim _ _
        subst hx
        exact hs)
    · exact Or.inr (Eventually.of_forall fun x => by
        have hx : x = () := Subsingleton.elim _ _
        subst hx
        exact hs)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact shares_ergodic_int (Ω := Unit) (μ := Measure.dirac ()) (T := id)
    (H := Fin 2) (G := (fun _ : Unit => (![2, 1] : Fin 2 → ℝ))) (E := (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ))) (x0 := (![1 / 2, 1 / 2] : Fin 2 → ℝ))
    (h := (0 : Fin 2)) (k := (1 : Fin 2))
    (MeasurePreserving.id _) herg
    (fun _ j => by fin_cases j <;> norm_num)
    (by simpa using (measurable_const (c := -Real.log 2)))
    (by simpa using (integrable_const (-Real.log 2) :
      Integrable (fun _ : Unit => -Real.log 2) (Measure.dirac ())))
    (fun _ _ j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num)
    (fun _ _ => by simp)
    (by
      have hint : (∫ ω, (Real.log ((fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) ω 1)
          - Real.log ((fun _ : Unit => (![2, 1] : Fin 2 → ℝ)) ω 0)) ∂(Measure.dirac ()))
          = -Real.log 2 := by simp [integral_dirac]
      rw [hint]; linarith)

/-- NEGATIVE. The same two households, start, zero contributions and
one-point ergodic environment, but both return factors equal `1`: `hT`,
`herg`, `hGpos`, `hFm`, `hFi`, `hE`, `hx0` and `hek` are retained, while
the named hypothesis `hneg` of `shares_ergodic_int` is dropped, since the
log-return gap is `log 1 - log 1 = 0`. The conclusion fails: the shares
never move, so `x n 1 / x n 0 = 1` for every `n`, which does not tend
to `0`. -/
theorem shares_ergodic_int_hneg_drop_NEGATIVE :
    MeasurePreserving id (Measure.dirac ()) (Measure.dirac ()) ∧
      Ergodic id (Measure.dirac ()) ∧
      (∀ (ω : Unit) (j : Fin 2), 0 < (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω j) ∧
      Measurable (fun ω : Unit => Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
        - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) ∧
      Integrable (fun ω : Unit => Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
        - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) (Measure.dirac ()) ∧
      (∀ (ω : Unit) (t : ℕ) (j : Fin 2), 0 ≤ (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t j) ∧
      (∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j) ∧
      (∀ (ω : Unit) (t : ℕ), (fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω t 1 = (0 : ℝ)) ∧
      ¬ (∫ ω, (Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 1)
          - Real.log ((fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) ω 0)) ∂(Measure.dirac ()) < 0) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()),
          Tendsto (fun n => xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
              (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
              / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
                  ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0) atTop (𝓝 0) := by
  have herg : Ergodic id (Measure.dirac ()) := by
    refine ⟨MeasurePreserving.id _, ?_⟩
    constructor
    intro s _ _
    rw [eventuallyEmptyOrUniv_iff]
    by_cases hs : () ∈ s
    · exact Or.inl (Eventually.of_forall fun x => by
        have hx : x = () := Subsingleton.elim _ _
        subst hx
        exact hs)
    · exact Or.inr (Eventually.of_forall fun x => by
        have hx : x = () := Subsingleton.elim _ _
        subst hx
        exact hs)
  have hxs : ∀ (n : ℕ) (ω : Unit), xs (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
        ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n
      = ![1 / 2, 1 / 2] := by
    intro n ω
    induction n with
    | zero => rfl
    | succ n ih =>
        show ShareDynamics.next
            (xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
              ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n)
            ![1, 1] (fun _ : Fin 2 => (0 : ℝ)) = ![1 / 2, 1 / 2]
        rw [ih]
        funext h
        fin_cases h <;>
          norm_num [ShareDynamics.next, ShareDynamics.raw, Fin.sum_univ_two]
  refine ⟨MeasurePreserving.id _, herg,
    fun _ j => by fin_cases j <;> norm_num,
    by simpa using (measurable_const (c := (0 : ℝ))),
    by simpa using (integrable_const (0 : ℝ) :
      Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ())),
    fun _ _ j => by fin_cases j <;> norm_num,
    fun j => by fin_cases j <;> norm_num,
    fun _ _ => by simp,
    by simp [integral_dirac], ?_⟩
  intro hlim
  obtain ⟨ω, hω⟩ := hlim.exists
  obtain ⟨n, hn⟩ :=
    (hω.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  have hn' : xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
      ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 1
      / xs (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun t => (fun _ : Unit => (![1, 1] : Fin 2 → ℝ)) (id^[t] ω))
          ((fun (_ : Unit) (_ : ℕ) (_ : Fin 2) => (0 : ℝ)) ω) n 0 < 1 / 2 := hn
  rw [hxs n ω] at hn'
  norm_num at hn'

end Shares

end IntegrableGap

end

#print axioms IntegrableGap.maximal'
#print axioms IntegrableGap.drift
#print axioms IntegrableGap.shares_drift
#print axioms IntegrableGap.shares_ergodic_int
#print axioms IntegrableGap.shares_ergodic_int_witness
#print axioms IntegrableGap.shares_ergodic_int_hneg_drop_NEGATIVE
