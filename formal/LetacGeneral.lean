import StationaryUnique

/-! Stage 618: stationary law, uniqueness and convergence in law for any i.i.d. random map whose backward
compositions contract (Letac's principle, general form).

Stages 612–615 did this for the one-period share map when every household contributes. The argument uses only
four facts about the map, so here it is stated once for a general map `T : A → Y → Y` on a complete metric space `Y`
(`Contracting T K C κ`):
  * a closed set `K` with `T a K ⊆ K` for every state `a`;
  * each `T a` is continuous on `K`;
  * backward compositions `Zb n ω = T (ω 0) ∘ … ∘ T (ω (n−1))` bring any two starts in `K` within `C κⁿ`, `κ < 1`.

(i)   `Zb_tendsto`, `Zlim_indep`, `Zlim_mem`, `Zlim_fixed`: the backward iterates converge on every path, to a limit
      in `K` that does not depend on the start and satisfies `Zlim ω = T (ω 0) (Zlim (shift ω))`.
(ii)  `stationary`: with i.i.d. states of law `ν`, `π = law (Zlim)` satisfies `π = (ν ⊗ π).map T`.
(iii) `unique`: any stationary law carried by `K` equals `π`.
(iv)  `converge`: the forward chain `X (n+1) ω x = T (ω n) (X n ω x)` from any start in `K` converges in law to `π`.

Stage 619 applies this to the D-period window map of the intermittent-contribution share chain (stage 616).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace LetacGeneral
open StationaryShares (shift)
open StationaryLaw (measurable_shift shift_preserves head_indep_shift)
open StationaryUnique (head_shift_law)

variable {A : Type*} {Y : Type*} [MetricSpace Y]

/-- Backward composition. -/
def Zb (T : A → Y → Y) : ℕ → (ℕ → A) → Y → Y
  | 0, _, x => x
  | n + 1, ω, x => T (ω 0) (Zb T n (shift ω) x)

/-- The map as a function of (state, point). -/
def Ψ (T : A → Y → Y) (p : A × Y) : Y := T p.1 p.2

/-- The contraction hypotheses. -/
structure Contracting (T : A → Y → Y) (K : Set Y) (C κ : ℝ) : Prop where
  closed : IsClosed K
  maps : ∀ a, ∀ y ∈ K, T a y ∈ K
  cont : ∀ a, ContinuousOn (T a) K
  κ0 : 0 ≤ κ
  κ1 : κ < 1
  close : ∀ n ω, ∀ x ∈ K, ∀ y ∈ K, dist (Zb T n ω x) (Zb T n ω y) ≤ C * κ ^ n

variable {T : A → Y → Y} {K : Set Y} {C κ : ℝ}

theorem Zb_mem (hc : Contracting T K C κ) {x : Y} (hx : x ∈ K) : ∀ n ω, Zb T n ω x ∈ K := by
  intro n
  induction n with
  | zero => intro ω; exact hx
  | succ n ih => intro ω; exact hc.maps _ _ (ih (shift ω))

omit [MetricSpace Y] in
/-- Backward composition, peeling off the last map. -/
theorem Zb_succ' (T : A → Y → Y) (n : ℕ) (ω : ℕ → A) (x : Y) :
    Zb T (n + 1) ω x = Zb T n ω (T (ω n) x) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => exact congrArg (T (ω 0)) (ih (shift ω))

theorem Zb_cauchy (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    CauchySeq fun n => Zb T n ω x₀ := by
  refine cauchySeq_of_le_geometric κ C hc.κ1 fun n => ?_
  rw [Zb_succ']
  exact hc.close n ω x₀ hx _ (hc.maps _ _ hx)

variable [CompleteSpace Y] [Nonempty Y]

/-- The backward limit. -/
def Zlim (T : A → Y → Y) (x₀ : Y) (ω : ℕ → A) : Y := limUnder atTop fun n => Zb T n ω x₀

/-- (i) Convergence on every path. -/
theorem Zb_tendsto (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    Tendsto (fun n => Zb T n ω x₀) atTop (𝓝 (Zlim T x₀ ω)) :=
  (Zb_cauchy hc hx ω).tendsto_limUnder

theorem Zlim_mem (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) : Zlim T x₀ ω ∈ K :=
  hc.closed.mem_of_tendsto (Zb_tendsto hc hx ω) (Eventually.of_forall fun n => Zb_mem hc hx n ω)

/-- (i) The limit does not depend on the start. -/
theorem Zlim_indep (hc : Contracting T K C κ) {x y : Y} (hx : x ∈ K) (hy : y ∈ K) (ω : ℕ → A) :
    Zlim T x ω = Zlim T y ω := by
  have hgeo : Tendsto (fun n : ℕ => C * κ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.κ0 hc.κ1).const_mul C
  have hd := (Zb_tendsto hc hx ω).dist (Zb_tendsto hc hy ω)
  have hle : dist (Zlim T x ω) (Zlim T y ω) ≤ 0 :=
    le_of_tendsto_of_tendsto' hd hgeo fun n => hc.close n ω x hx y hy
  exact dist_le_zero.1 hle

/-- (i) The limit is a fixed point of the backward step. -/
theorem Zlim_fixed (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    Zlim T x₀ ω = T (ω 0) (Zlim T x₀ (shift ω)) := by
  have h1 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (Zlim T x₀ ω)) :=
    (Zb_tendsto hc hx ω).comp (tendsto_add_atTop_nat 1)
  have hin : Tendsto (fun n => Zb T n (shift ω) x₀) atTop (𝓝[K] (Zlim T x₀ (shift ω))) :=
    tendsto_nhdsWithin_iff.2
      ⟨Zb_tendsto hc hx (shift ω), Eventually.of_forall fun n => Zb_mem hc hx n (shift ω)⟩
  have h2 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (T (ω 0) (Zlim T x₀ (shift ω)))) :=
    ((hc.cont (ω 0)) _ (Zlim_mem hc hx (shift ω))).tendsto.comp hin
  exact tendsto_nhds_unique h1 h2

variable [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem Zb_measurable₂ (hT : Measurable (Ψ T)) :
    ∀ n, Measurable fun p : (ℕ → A) × Y => Zb T n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × Y => Zb T (n + 1) p.1 p.2)
        = Ψ T ∘ fun p => (p.1 0, Zb T n (shift p.1) p.2) := rfl
    rw [this]
    exact hT.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp ((measurable_shift.comp measurable_fst).prodMk measurable_snd)))

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem Zb_measurable (hT : Measurable (Ψ T)) (x : Y) (n : ℕ) :
    Measurable fun ω : ℕ → A => Zb T n ω x :=
  (Zb_measurable₂ hT n).comp (measurable_id.prodMk measurable_const)

theorem Zlim_measurable (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K) :
    Measurable (Zlim T x₀) :=
  measurable_of_tendsto_metrizable (fun n => Zb_measurable hT x₀ n)
    (tendsto_pi_nhds.2 fun ω => Zb_tendsto hc hx ω)

variable (ν : Measure A) [IsProbabilityMeasure ν]

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

/-- (ii) The law of the backward limit is stationary. -/
theorem stationary (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K) :
    (μ∞).map (Zlim T x₀) = (ν.prod ((μ∞).map (Zlim T x₀))).map (Ψ T) := by
  have hZ := Zlim_measurable hc hT hx
  have hZs : Measurable (Zlim T x₀ ∘ shift) := hZ.comp measurable_shift
  have hm0 : Measurable fun ω : ℕ → A => ω 0 := measurable_pi_apply 0
  have hpair : Measurable fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω) := hm0.prodMk hZs
  have hfix : Zlim T x₀ = Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω) :=
    funext fun ω => Zlim_fixed hc hx ω
  have hind : IndepFun (fun ω : ℕ → A => ω 0) (Zlim T x₀ ∘ shift) (μ∞) :=
    (head_indep_shift ν).comp measurable_id hZ
  have hlaw : (μ∞).map (Zlim T x₀ ∘ shift) = (μ∞).map (Zlim T x₀) := by
    rw [← Measure.map_map hZ measurable_shift, shift_preserves ν]
  calc (μ∞).map (Zlim T x₀)
      = (μ∞).map (Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω)) := by
        conv_lhs => rw [hfix]
    _ = ((μ∞).map fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω)).map (Ψ T) :=
        (Measure.map_map hT hpair).symm
    _ = (((μ∞).map fun ω : ℕ → A => ω 0).prod ((μ∞).map (Zlim T x₀ ∘ shift))).map (Ψ T) := by
        rw [hind.map_prod_eq_prod_map_map hm0.aemeasurable hZs.aemeasurable]
    _ = (ν.prod ((μ∞).map (Zlim T x₀))).map (Ψ T) := by
        rw [Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0, hlaw]

/-- One-step averaging operator. -/
def P (T : A → Y → Y) (F : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ∫⁻ a, F (T a y) ∂ν

/-- `n`-step backward average. -/
def gn (T : A → Y → Y) (n : ℕ) (F : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ∫⁻ ω, F (Zb T n ω y) ∂(μ∞)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem P_measurable (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (P ν T F) := by
  have : Measurable fun p : Y × A => F (Ψ T (p.2, p.1)) :=
    hF.comp (hT.comp (measurable_snd.prodMk measurable_fst))
  exact this.lintegral_prod_right'

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem g_succ (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (y : Y) :
    gn ν T (n + 1) F y = gn ν T n (P ν T F) y := by
  have hZ : Measurable fun ω : ℕ → A => Zb T n ω y := Zb_measurable hT y n
  have hG : Measurable fun q : A × (ℕ → A) => F (Ψ T (q.1, Zb T n q.2 y)) :=
    hF.comp (hT.comp (measurable_fst.prodMk (hZ.comp measurable_snd)))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold gn P
  calc ∫⁻ ω, F (Zb T (n + 1) ω y) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (Ψ T (q.1, Zb T n q.2 y))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (Ψ T (q.1, Zb T n q.2 y)) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (Ψ T (q.1, Zb T n q.2 y)) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ ω', ∫⁻ a, F (Ψ T (a, Zb T n ω' y)) ∂ν ∂(μ∞) :=
        lintegral_prod_symm _ hG.aemeasurable

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem stat_iter (hT : Measurable (Ψ T)) {π' : Measure Y} [IsProbabilityMeasure π']
    (hst : π' = (ν.prod π').map (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → ∫⁻ y, gn ν T n F y ∂π' = ∫⁻ y, F y ∂π' := by
  intro n
  induction n with
  | zero =>
    intro F hF
    unfold gn
    simp [Zb, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    have hPF := P_measurable ν hT hF
    have h1 : ∫⁻ y, P ν T F y ∂π' = ∫⁻ y, F y ∂π' := by
      have hFΨ : Measurable fun q : A × Y => F (Ψ T q) := hF.comp hT
      calc ∫⁻ y, P ν T F y ∂π' = ∫⁻ q, F (Ψ T q) ∂(ν.prod π') := by
            unfold P
            exact (lintegral_prod_symm _ hFΨ.aemeasurable).symm
        _ = ∫⁻ z, F z ∂((ν.prod π').map (Ψ T)) := (lintegral_map hF hT).symm
        _ = ∫⁻ y, F y ∂π' := by rw [← hst]
    simp_rw [g_succ ν hT hF n]
    rw [ih _ hPF, h1]

/-- (iii) Uniqueness of the stationary law among laws carried by `K`. -/
theorem unique (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K)
    {π' : Measure Y} [IsProbabilityMeasure π'] (hst : π' = (ν.prod π').map (Ψ T))
    (hsupp : ∀ᵐ y ∂π', y ∈ K) : π' = (μ∞).map (Zlim T x₀) := by
  have hZ : Measurable (Zlim T x₀) := Zlim_measurable hc hT hx
  have : IsProbabilityMeasure ((μ∞).map (Zlim T x₀)) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  set c : ℝ≥0∞ := ∫⁻ z, F z ∂((μ∞).map (Zlim T x₀)) with hc'
  have hcω : c = ∫⁻ ω, F (Zlim T x₀ ω) ∂(μ∞) := lintegral_map hF hZ
  have hbound : ∀ z, F z ≤ (nndist f 0 : ℝ≥0∞) := fun z =>
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  have hinner : ∀ y, y ∈ K → Tendsto (fun n => gn ν T n F y) atTop (𝓝 c) := by
    intro y hy
    rw [hcω]
    unfold gn
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => hF.comp (Zb_measurable hT y n)) (fun n => Eventually.of_forall fun ω => hbound _)
      (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
    have ht := Zb_tendsto hc hy ω
    rw [Zlim_indep hc hy hx ω] at ht
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht
  have houter : Tendsto (fun n => ∫⁻ y, gn ν T n F y ∂π') atTop (𝓝 (∫⁻ _y, c ∂π')) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => ?_) (fun n => Eventually.of_forall fun y => ?_)
      (by simp [lintegral_const, measure_univ]) (hsupp.mono fun y hy => hinner y hy)
    · exact (hF.comp (Zb_measurable₂ hT n)).lintegral_prod_left' (μ := μ∞)
    · unfold gn
      calc ∫⁻ ω, F (Zb T n ω y) ∂(μ∞) ≤ ∫⁻ _ω, (nndist f 0 : ℝ≥0∞) ∂(μ∞) :=
            lintegral_mono fun ω => hbound _
        _ = (nndist f 0 : ℝ≥0∞) := by simp [lintegral_const, measure_univ]
  have hconst : (fun n => ∫⁻ y, gn ν T n F y ∂π') = fun _ => ∫⁻ y, F y ∂π' :=
    funext fun n => stat_iter ν hT hst n F hF
  rw [hconst] at houter
  have := tendsto_nhds_unique tendsto_const_nhds houter
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this.trans hc'

/-! (iv) The forward chain. -/

/-- Forward chain: `X 0 ω x = x`, `X (n+1) ω x = X n (shift ω) (T (ω 0) x)`. -/
def X (T : A → Y → Y) : ℕ → (ℕ → A) → Y → Y
  | 0, _, x => x
  | n + 1, ω, x => X T n (shift ω) (T (ω 0) x)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace Y] in
/-- The forward chain applies the states in time order. -/
theorem X_succ' (n : ℕ) (ω : ℕ → A) (x : Y) : X T (n + 1) ω x = T (ω n) (X T n ω x) := by
  induction n generalizing ω x with
  | zero => rfl
  | succ n ih => exact ih (shift ω) (T (ω 0) x)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem X_measurable₂ (hT : Measurable (Ψ T)) :
    ∀ n, Measurable fun p : (ℕ → A) × Y => X T n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × Y => X T (n + 1) p.1 p.2)
        = (fun p : (ℕ → A) × Y => X T n p.1 p.2) ∘ fun p => (shift p.1, Ψ T (p.1 0, p.2)) := rfl
    rw [this]
    exact ih.comp ((measurable_shift.comp measurable_fst).prodMk
      (hT.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))

/-- Forward average. -/
def hn (T : A → Y → Y) (n : ℕ) (F : Y → ℝ≥0∞) (x : Y) : ℝ≥0∞ := ∫⁻ ω, F (X T n ω x) ∂(μ∞)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem h_succ (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (x : Y) :
    hn ν T (n + 1) F x = P ν T (hn ν T n F) x := by
  have hG : Measurable fun q : A × (ℕ → A) => F (X T n q.2 (Ψ T (q.1, x))) :=
    hF.comp ((X_measurable₂ hT n).comp (measurable_snd.prodMk
      (hT.comp (measurable_fst.prodMk measurable_const))))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold hn P
  calc ∫⁻ ω, F (X T (n + 1) ω x) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (X T n q.2 (Ψ T (q.1, x)))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (X T n q.2 (Ψ T (q.1, x))) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (X T n q.2 (Ψ T (q.1, x))) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ a, ∫⁻ ω', F (X T n ω' (Ψ T (a, x))) ∂(μ∞) ∂ν := lintegral_prod _ hG.aemeasurable

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem g_iter (hT : Measurable (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → gn ν T n F = (P ν T)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [gn, Zb, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [g_succ ν hT hF n y, ih _ (P_measurable ν hT hF), Function.iterate_succ_apply]

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem h_iter (hT : Measurable (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → hn ν T n F = (P ν T)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [hn, X, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [h_succ ν hT hF n y, ih F hF, Function.iterate_succ_apply']

/-- (iv) Convergence in law from every start in `K`. -/
theorem converge (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx₀ : x₀ ∈ K)
    {x : Y} (hx : x ∈ K) (f : Y →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X T n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (Zlim T x₀)))) := by
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hZ : Measurable (Zlim T x₀) := Zlim_measurable hc hT hx₀
  have hseq : (fun n => ∫⁻ ω, F (X T n ω x) ∂(μ∞)) = fun n => gn ν T n F x :=
    funext fun n => by
      show hn ν T n F x = gn ν T n F x
      rw [h_iter ν hT n F hF, g_iter ν hT n F hF]
  rw [hseq, lintegral_map hF hZ]
  unfold gn
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
    (fun n => hF.comp (Zb_measurable hT x n))
    (fun n => Eventually.of_forall fun ω =>
      ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
    (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
  have ht := Zb_tendsto hc hx ω
  rw [Zlim_indep hc hx hx₀ ω] at ht
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht

/-! ## Concrete witness and NEGATIVE for `converge`

One state (`A = Fin 1`, law `Measure.dirac 0`), `Y = ℝ`,
`K = Set.Icc 0 1`, `C = 1`, `κ = 1/2`. The witness map is
`witnessMap a y = y / 2`, so `Zb witnessMap n ω x = x / 2 ^ n`.
The NEGATIVE keeps the same `K`, `C`, `κ` and measurability, but
takes `negativeMap a y = y`, dropping the `close` field of
`Contracting`: backward compositions never merge. -/

/-- The halving map for the concrete witness. -/
def witnessMap : Fin 1 → ℝ → ℝ := fun _ y => y / 2

/-- The identity map for the NEGATIVE. -/
def negativeMap : Fin 1 → ℝ → ℝ := fun _ y => y

/-- A bounded continuous test function: `min |y| 1`. -/
def witnessF : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ => (⟨min |y| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0),
      by fun_prop⟩ 1 (fun y z => by
      show dist (⟨min |y| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0)
          (⟨min |z| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0) ≤ 1
      simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      have hy : (0 : ℝ) ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
      have hz : (0 : ℝ) ≤ min |z| 1 := le_min (abs_nonneg _) zero_le_one
      constructor <;> linarith [min_le_right |y| (1 : ℝ), min_le_right |z| (1 : ℝ)])

theorem witnessF_one : (witnessF 1 : ℝ≥0∞) = 1 := by
  show ENNReal.ofNNReal ⟨min |(1 : ℝ)| 1,
    le_min (abs_nonneg _) zero_le_one⟩ = 1
  congr 1
  apply Subtype.ext
  norm_num

theorem witnessF_zero : (witnessF 0 : ℝ≥0∞) = 0 := by
  show ENNReal.ofNNReal ⟨min |(0 : ℝ)| 1,
    le_min (abs_nonneg _) zero_le_one⟩ = 0
  congr 1
  apply Subtype.ext
  norm_num

theorem Zb_witnessMap (n : ℕ) (ω : ℕ → Fin 1) (x : ℝ) :
    Zb witnessMap n ω x = x / 2 ^ n := by
  induction n generalizing ω with
  | zero => simp [Zb]
  | succ n ih =>
    show witnessMap (ω 0) (Zb witnessMap n (shift ω) x) = x / 2 ^ (n + 1)
    rw [ih, pow_succ]
    unfold witnessMap
    rw [div_div]

theorem Zb_negativeMap (n : ℕ) (ω : ℕ → Fin 1) (x : ℝ) :
    Zb negativeMap n ω x = x := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => exact ih (shift ω)

theorem X_negativeMap (n : ℕ) (ω : ℕ → Fin 1) (x : ℝ) :
    X negativeMap n ω x = x := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => exact ih (shift ω)

theorem Zlim_negativeMap (x : ℝ) (ω : ℕ → Fin 1) :
    Zlim negativeMap x ω = x := by
  have hfun : (fun n => Zb negativeMap n ω x) = fun _ => x :=
    funext fun n => Zb_negativeMap n ω x
  unfold Zlim
  rw [hfun]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

/-- The halving map satisfies the contraction hypotheses on `[0, 1]`. -/
theorem witnessMap_contracting :
    Contracting witnessMap (Set.Icc 0 1) 1 (1 / 2) where
  closed := isClosed_Icc
  maps := fun a y hy => ⟨by unfold witnessMap; linarith [hy.1],
    by unfold witnessMap; linarith [hy.1, hy.2]⟩
  cont := fun a => (continuous_id.div_const (2 : ℝ)).continuousOn
  κ0 := by norm_num
  κ1 := by norm_num
  close := fun n ω x hx y hy => by
    rw [Zb_witnessMap, Zb_witnessMap, Real.dist_eq,
      show x / 2 ^ n - y / 2 ^ n = (x - y) / 2 ^ n by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), one_mul, div_pow, one_pow]
    exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ n)).2
      (abs_le.2 ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
        by linarith [hx.1, hx.2, hy.1, hy.2]⟩)

theorem measurable_witnessMap : Measurable (Ψ witnessMap) :=
  measurable_snd.div_const 2

theorem measurable_negativeMap : Measurable (Ψ negativeMap) :=
  measurable_snd

/-- Non-vacuity witness. Every hypothesis of `converge` holds for
the halving map (`witnessMap_contracting`, `measurable_witnessMap`,
reference start `0 ∈ Set.Icc 0 1`, start `1 ∈ Set.Icc 0 1`), and
the headline is applied by name: from `1` the forward chain
converges in law to the law of `Zlim witnessMap 0`. -/
theorem converge_witness (f : ℝ →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X witnessMap n ω 1) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1))) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
          (Zlim witnessMap 0)))) :=
  converge (Measure.dirac 0) witnessMap_contracting measurable_witnessMap
    ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ f

/-- NEGATIVE. The same `K = Set.Icc 0 1`, `C = 1`, `κ = 1/2`,
one-state law and starts, but the map is the identity
`negativeMap a y = y`: the `closed`, `maps`, `cont`, `κ0` and `κ1`
fields of `Contracting`, joint measurability and both start
memberships are retained, while the named hypothesis
`close : ∀ n ω, ∀ x ∈ K, ∀ y ∈ K, dist (Zb T n ω x) (Zb T n ω y) ≤ C * κ ^ n`
is dropped, since at `n = 1` the starts `0` and `1` are still at
distance `1 > 1/2`. The conclusion fails for `witnessF`: the
forward chain stays at `1`, so its test integral stays at `1`,
while `Zlim negativeMap 0 = 0` gives `0`. -/
theorem converge_close_drop_NEGATIVE :
    IsClosed (Set.Icc (0 : ℝ) 1) ∧
      (∀ a, ∀ y ∈ Set.Icc (0 : ℝ) 1, negativeMap a y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, ContinuousOn (negativeMap a) (Set.Icc (0 : ℝ) 1)) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
      ¬ (∀ n ω, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          dist (Zb negativeMap n ω x) (Zb negativeMap n ω y) ≤ 1 * (1 / 2) ^ n) ∧
      Measurable (Ψ negativeMap) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ Tendsto (fun n => ∫⁻ ω, (witnessF (X negativeMap n ω 1) : ℝ≥0∞)
            ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1))) atTop
          (𝓝 (∫⁻ z, (witnessF z : ℝ≥0∞)
            ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
              (Zlim negativeMap 0)))) := by
  refine ⟨isClosed_Icc, fun a y hy => hy,
    fun a => continuousOn_id, by norm_num, by norm_num, fun hclose => ?_,
    measurable_negativeMap, ⟨le_refl 0, zero_le_one⟩,
    ⟨zero_le_one, le_refl 1⟩, fun hlim => ?_⟩
  · have h1 := hclose 1 (fun _ => 0) 0 ⟨le_refl 0, zero_le_one⟩ 1
      ⟨zero_le_one, le_refl 1⟩
    rw [Zb_negativeMap, Zb_negativeMap] at h1
    norm_num [Real.dist_eq] at h1
  · have hconst : (fun n => ∫⁻ ω, (witnessF (X negativeMap n ω 1) : ℝ≥0∞)
          ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)))
        = fun _ => (1 : ℝ≥0∞) := by
      funext n
      rw [show (fun ω => (witnessF (X negativeMap n ω 1) : ℝ≥0∞)) = fun _ => 1 from
        funext fun ω => by rw [X_negativeMap]; exact witnessF_one]
      simp
    have hRHS : (∫⁻ z, (witnessF z : ℝ≥0∞)
          ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
            (Zlim negativeMap 0))) = 0 := by
      rw [show Zlim negativeMap 0 = fun _ => (0 : ℝ) from
        funext fun ω => Zlim_negativeMap 0 ω, Measure.map_const]
      simp only [measure_univ, one_smul]
      simp [witnessF_zero]
    rw [hconst, hRHS] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)


end LetacGeneral

end

#print axioms LetacGeneral.Zlim_fixed
#print axioms LetacGeneral.stationary
#print axioms LetacGeneral.unique
#print axioms LetacGeneral.converge
#print axioms LetacGeneral.converge_witness
#print axioms LetacGeneral.converge_close_drop_NEGATIVE
