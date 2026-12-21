import LetacGeneral

/-! Stage 620: Letac's principle when backward compositions merge only almost surely, at no fixed rate.

Stage 618 asked that backward compositions bring any two starts within `C κⁿ` on every path. Here that is weakened
to: there is a measurable set of paths `Ω₀`, closed under the shift, of full measure, on which
  * backward compositions from any start in `K` form a Cauchy sequence, and
  * backward compositions from any two starts in `K` merge (their distance tends to `0`).
No rate is needed. The closed set `K`, invariance and continuity on `K` are as in 618 (`AeContracting`).

(i)   `Zl_tendsto`, `Zl_indep`, `Zl_fixed`: on `Ω₀` the backward iterates converge, the limit does not depend on the
      start in `K`, and `Zl ω = T (ω 0) (Zl (shift ω))`. Off `Ω₀` the limit is set to the start; `Zl` is measurable.
(ii)  `stationary`: with i.i.d. states, `π = law (Zl)` satisfies `π = (ν ⊗ π).map T`.
(iii) `unique`: any stationary law carried by `K` equals `π`.
(iv)  `converge`: the forward chain from any start in `K` converges in law to `π`.

The averaging operators `P`, `gn`, `hn` and the identities `gₙ = hₙ = Pⁿ` are reused from 618; they need no
contraction. Stage 621 applies this to share chains whose contribution gaps are unbounded.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace LetacAe
open StationaryShares (shift)
open StationaryLaw (measurable_shift shift_preserves head_indep_shift)
open LetacGeneral (Zb Ψ Zb_measurable Zb_measurable₂ P gn g_iter h_iter hn stat_iter X)

variable {A : Type*} {Y : Type*} [MetricSpace Y]

/-- The almost-sure merging hypotheses. -/
structure AeContracting (T : A → Y → Y) (K : Set Y) (Ω₀ : Set (ℕ → A)) : Prop where
  closed : IsClosed K
  maps : ∀ a, ∀ y ∈ K, T a y ∈ K
  cont : ∀ a, ContinuousOn (T a) K
  shiftΩ : ∀ ω ∈ Ω₀, shift ω ∈ Ω₀
  cauchy : ∀ ω ∈ Ω₀, ∀ x ∈ K, CauchySeq fun n => Zb T n ω x
  merge : ∀ ω ∈ Ω₀, ∀ x ∈ K, ∀ y ∈ K, Tendsto (fun n => dist (Zb T n ω x) (Zb T n ω y)) atTop (𝓝 0)

variable {T : A → Y → Y} {K : Set Y} {Ω₀ : Set (ℕ → A)}

theorem Zb_mem (hc : AeContracting T K Ω₀) {x : Y} (hx : x ∈ K) : ∀ n ω, Zb T n ω x ∈ K := by
  intro n
  induction n with
  | zero => intro ω; exact hx
  | succ n ih => intro ω; exact hc.maps _ _ (ih (shift ω))

variable [Nonempty Y]

open Classical in
/-- The backward limit on `Ω₀`, the start elsewhere. -/
def Zl (T : A → Y → Y) (Ω₀ : Set (ℕ → A)) (x₀ : Y) (ω : ℕ → A) : Y :=
  if ω ∈ Ω₀ then limUnder atTop (fun n => Zb T n ω x₀) else x₀

variable [CompleteSpace Y]

theorem Zl_tendsto (hc : AeContracting T K Ω₀) {x₀ : Y} (hx : x₀ ∈ K) {ω : ℕ → A} (hω : ω ∈ Ω₀) :
    Tendsto (fun n => Zb T n ω x₀) atTop (𝓝 (Zl T Ω₀ x₀ ω)) := by
  have hZ : Zl T Ω₀ x₀ ω = limUnder atTop (fun n => Zb T n ω x₀) := by
    unfold Zl; rw [ite_eq_left hω]
  rw [hZ]
  exact (hc.cauchy ω hω x₀ hx).tendsto_limUnder

theorem Zl_mem (hc : AeContracting T K Ω₀) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) : Zl T Ω₀ x₀ ω ∈ K := by
  by_cases hω : ω ∈ Ω₀
  · exact hc.closed.mem_of_tendsto (Zl_tendsto hc hx hω) (Eventually.of_forall fun n => Zb_mem hc hx n ω)
  · unfold Zl; rw [ite_eq_right hω]; exact hx

/-- (i) On `Ω₀` the limit does not depend on the start. -/
theorem Zl_indep (hc : AeContracting T K Ω₀) {x y : Y} (hx : x ∈ K) (hy : y ∈ K) {ω : ℕ → A} (hω : ω ∈ Ω₀) :
    Zl T Ω₀ x ω = Zl T Ω₀ y ω := by
  have hd := (Zl_tendsto hc hx hω).dist (Zl_tendsto hc hy hω)
  have h0 := tendsto_nhds_unique hd (hc.merge ω hω x hx y hy)
  exact dist_eq_zero.1 h0

/-- From any start in `K`, on `Ω₀`, the backward iterates converge to the common limit. -/
theorem Zb_tendsto (hc : AeContracting T K Ω₀) {x₀ y : Y} (hx : x₀ ∈ K) (hy : y ∈ K) {ω : ℕ → A}
    (hω : ω ∈ Ω₀) : Tendsto (fun n => Zb T n ω y) atTop (𝓝 (Zl T Ω₀ x₀ ω)) := by
  rw [← Zl_indep hc hy hx hω]
  exact Zl_tendsto hc hy hω

/-- (i) The limit is a fixed point of the backward step on `Ω₀`. -/
theorem Zl_fixed (hc : AeContracting T K Ω₀) {x₀ : Y} (hx : x₀ ∈ K) {ω : ℕ → A} (hω : ω ∈ Ω₀) :
    Zl T Ω₀ x₀ ω = T (ω 0) (Zl T Ω₀ x₀ (shift ω)) := by
  have hs := hc.shiftΩ ω hω
  have h1 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (Zl T Ω₀ x₀ ω)) :=
    (Zl_tendsto hc hx hω).comp (tendsto_add_atTop_nat 1)
  have hin : Tendsto (fun n => Zb T n (shift ω) x₀) atTop (𝓝[K] (Zl T Ω₀ x₀ (shift ω))) :=
    tendsto_nhdsWithin_iff.2
      ⟨Zl_tendsto hc hx hs, Eventually.of_forall fun n => Zb_mem hc hx n (shift ω)⟩
  have h2 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (T (ω 0) (Zl T Ω₀ x₀ (shift ω)))) :=
    ((hc.cont (ω 0)) _ (Zl_mem hc hx (shift ω))).tendsto.comp hin
  exact tendsto_nhds_unique h1 h2

variable [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace Y]

theorem Zl_measurable (hc : AeContracting T K Ω₀) (hΩ : MeasurableSet Ω₀) (hT : Measurable (Ψ T))
    {x₀ : Y} (hx : x₀ ∈ K) : Measurable (Zl T Ω₀ x₀) := by
  classical
  refine measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ Ω₀ then Zb T n ω x₀ else x₀)
    (fun n => Measurable.ite hΩ (Zb_measurable hT x₀ n) measurable_const) (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ Ω₀
  · simp only [ite_eq_left hω]
    exact Zl_tendsto hc hx hω
  · simp only [ite_eq_right hω]
    unfold Zl; rw [ite_eq_right hω]
    exact tendsto_const_nhds

variable (ν : Measure A) [IsProbabilityMeasure ν]

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

/-- (ii) The law of the backward limit is stationary. -/
theorem stationary (hc : AeContracting T K Ω₀) (hΩ : MeasurableSet Ω₀) (hfull : ∀ᵐ ω ∂(μ∞), ω ∈ Ω₀)
    (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K) :
    (μ∞).map (Zl T Ω₀ x₀) = (ν.prod ((μ∞).map (Zl T Ω₀ x₀))).map (Ψ T) := by
  have hZ := Zl_measurable hc hΩ hT hx
  have hZs : Measurable (Zl T Ω₀ x₀ ∘ shift) := hZ.comp measurable_shift
  have hm0 : Measurable fun ω : ℕ → A => ω 0 := measurable_pi_apply 0
  have hpair : Measurable fun ω : ℕ → A => (ω 0, (Zl T Ω₀ x₀ ∘ shift) ω) := hm0.prodMk hZs
  have hfix : Zl T Ω₀ x₀ =ᵐ[μ∞] Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zl T Ω₀ x₀ ∘ shift) ω) :=
    hfull.mono fun ω hω => Zl_fixed hc hx hω
  have hind : IndepFun (fun ω : ℕ → A => ω 0) (Zl T Ω₀ x₀ ∘ shift) (μ∞) :=
    (head_indep_shift ν).comp measurable_id hZ
  have hlaw : (μ∞).map (Zl T Ω₀ x₀ ∘ shift) = (μ∞).map (Zl T Ω₀ x₀) := by
    rw [← Measure.map_map hZ measurable_shift, shift_preserves ν]
  calc (μ∞).map (Zl T Ω₀ x₀)
      = (μ∞).map (Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zl T Ω₀ x₀ ∘ shift) ω)) := Measure.map_congr hfix
    _ = ((μ∞).map fun ω : ℕ → A => (ω 0, (Zl T Ω₀ x₀ ∘ shift) ω)).map (Ψ T) :=
        (Measure.map_map hT hpair).symm
    _ = (((μ∞).map fun ω : ℕ → A => ω 0).prod ((μ∞).map (Zl T Ω₀ x₀ ∘ shift))).map (Ψ T) := by
        rw [hind.map_prod_eq_prod_map_map hm0.aemeasurable hZs.aemeasurable]
    _ = (ν.prod ((μ∞).map (Zl T Ω₀ x₀))).map (Ψ T) := by
        rw [Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0, hlaw]

/-- (iii) Uniqueness of the stationary law among laws carried by `K`. -/
theorem unique (hc : AeContracting T K Ω₀) (hΩ : MeasurableSet Ω₀) (hfull : ∀ᵐ ω ∂(μ∞), ω ∈ Ω₀)
    (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K)
    {π' : Measure Y} [IsProbabilityMeasure π'] (hst : π' = (ν.prod π').map (Ψ T))
    (hsupp : ∀ᵐ y ∂π', y ∈ K) : π' = (μ∞).map (Zl T Ω₀ x₀) := by
  have hZ : Measurable (Zl T Ω₀ x₀) := Zl_measurable hc hΩ hT hx
  have : IsProbabilityMeasure ((μ∞).map (Zl T Ω₀ x₀)) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  set c : ℝ≥0∞ := ∫⁻ z, F z ∂((μ∞).map (Zl T Ω₀ x₀)) with hc'
  have hcω : c = ∫⁻ ω, F (Zl T Ω₀ x₀ ω) ∂(μ∞) := lintegral_map hF hZ
  have hbound : ∀ z, F z ≤ (nndist f 0 : ℝ≥0∞) := fun z =>
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  have hinner : ∀ y, y ∈ K → Tendsto (fun n => gn ν T n F y) atTop (𝓝 c) := by
    intro y hy
    rw [hcω]
    unfold gn
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => hF.comp (Zb_measurable hT y n)) (fun n => Eventually.of_forall fun ω => hbound _)
      (by simp [lintegral_const, measure_univ]) (hfull.mono fun ω hω => ?_)
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp (Zb_tendsto hc hx hy hω)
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

/-- (iv) Convergence in law from every start in `K`. -/
theorem converge (hc : AeContracting T K Ω₀) (hΩ : MeasurableSet Ω₀) (hfull : ∀ᵐ ω ∂(μ∞), ω ∈ Ω₀)
    (hT : Measurable (Ψ T)) {x₀ : Y} (hx₀ : x₀ ∈ K) {x : Y} (hx : x ∈ K) (f : Y →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X T n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (Zl T Ω₀ x₀)))) := by
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hZ : Measurable (Zl T Ω₀ x₀) := Zl_measurable hc hΩ hT hx₀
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
    (by simp [lintegral_const, measure_univ]) (hfull.mono fun ω hω => ?_)
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp (Zb_tendsto hc hx₀ hx hω)

/-! ## Concrete witness and NEGATIVE for `converge`

The stage 618 concrete model, with `Ω₀ = Set.univ`: one state
(`A = Fin 1`, law `Measure.dirac 0`), `Y = ℝ`, `K = Set.Icc 0 1`.
The witness map is `LetacGeneral.witnessMap a y = y / 2`, whose
backward compositions are Cauchy and merge on every path. The
NEGATIVE keeps the same `K` and `Ω₀`, but takes
`LetacGeneral.negativeMap a y = y`, dropping the `merge` field of
`AeContracting` (the `cauchy` field still holds, since backward
compositions are constant). -/

/-- The halving map satisfies the a.e. merging hypotheses on `[0, 1]`
with `Ω₀ = Set.univ`. -/
theorem witnessMap_aeContracting :
    AeContracting LetacGeneral.witnessMap (Set.Icc 0 1) Set.univ where
  closed := LetacGeneral.witnessMap_contracting.closed
  maps := LetacGeneral.witnessMap_contracting.maps
  cont := LetacGeneral.witnessMap_contracting.cont
  shiftΩ := fun ω _ => Set.mem_univ _
  cauchy := fun ω _ x _ => by
    have hfun : (fun n => Zb LetacGeneral.witnessMap n ω x)
        = fun n => x / 2 ^ n :=
      funext fun n => LetacGeneral.Zb_witnessMap n ω x
    rw [hfun]
    have hlim : Tendsto (fun n : ℕ => x / 2 ^ n) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul x
      simpa [div_pow, div_eq_mul_inv] using h
    exact hlim.cauchySeq
  merge := fun ω _ x _ y _ => by
    have hfun : (fun n => dist (Zb LetacGeneral.witnessMap n ω x)
          (Zb LetacGeneral.witnessMap n ω y))
        = fun n => |x - y| * (1 / 2) ^ n :=
      funext fun n => by
        rw [LetacGeneral.Zb_witnessMap, LetacGeneral.Zb_witnessMap, Real.dist_eq,
          show x / 2 ^ n - y / 2 ^ n = (x - y) / 2 ^ n by ring, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_pow, one_pow,
          div_eq_mul_inv, one_div]
    rw [hfun]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul
        |x - y|

theorem Zl_negativeMap (x : ℝ) (ω : ℕ → Fin 1) :
    Zl LetacGeneral.negativeMap Set.univ x ω = x := by
  have hfun : (fun n => Zb LetacGeneral.negativeMap n ω x) = fun _ => x :=
    funext fun n => LetacGeneral.Zb_negativeMap n ω x
  unfold Zl
  rw [ite_eq_left (Set.mem_univ ω), hfun]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

/-- Non-vacuity witness. Every hypothesis of `converge` holds for
the halving map (`witnessMap_aeContracting`, `MeasurableSet.univ`,
full measure of `Set.univ`, `LetacGeneral.measurable_witnessMap`,
reference start `0 ∈ Set.Icc 0 1`, start `1 ∈ Set.Icc 0 1`), and
the headline is applied by name: from `1` the forward chain
converges in law to the law of `Zl LetacGeneral.witnessMap Set.univ 0`. -/
theorem converge_witness (f : ℝ →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X LetacGeneral.witnessMap n ω 1) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1))) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
          (Zl LetacGeneral.witnessMap Set.univ 0)))) :=
  converge (Measure.dirac 0) witnessMap_aeContracting MeasurableSet.univ
    (Eventually.of_forall fun ω => Set.mem_univ ω)
    LetacGeneral.measurable_witnessMap ⟨le_refl 0, zero_le_one⟩
    ⟨zero_le_one, le_refl 1⟩ f

/-- NEGATIVE. The same `K = Set.Icc 0 1`, `Ω₀ = Set.univ`,
one-state law and starts, but the map is the identity
`LetacGeneral.negativeMap a y = y`: the `closed`, `maps`, `cont`,
`shiftΩ` and `cauchy` fields of `AeContracting`, measurability and
full measure of `Ω₀`, joint measurability and both start
memberships are retained, while the named hypothesis
`merge : ∀ ω ∈ Ω₀, ∀ x ∈ K, ∀ y ∈ K, Tendsto (fun n => dist (Zb T n ω x) (Zb T n ω y)) atTop (𝓝 0)`
is dropped, since the starts `0` and `1` stay at distance `1`. The
conclusion fails for `LetacGeneral.witnessF`: the forward chain
stays at `1`, so its test integral stays at `1`, while
`Zl LetacGeneral.negativeMap Set.univ 0 = 0` gives `0`. -/
theorem converge_merge_drop_NEGATIVE :
    IsClosed (Set.Icc (0 : ℝ) 1) ∧
      (∀ a, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        LetacGeneral.negativeMap a y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, ContinuousOn (LetacGeneral.negativeMap a) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ ω ∈ (Set.univ : Set (ℕ → Fin 1)), shift ω ∈ (Set.univ : Set (ℕ → Fin 1))) ∧
      (∀ ω ∈ (Set.univ : Set (ℕ → Fin 1)), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        CauchySeq fun n => Zb LetacGeneral.negativeMap n ω x) ∧
      ¬ (∀ ω ∈ (Set.univ : Set (ℕ → Fin 1)), ∀ x ∈ Set.Icc (0 : ℝ) 1,
          ∀ y ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun n => dist (Zb LetacGeneral.negativeMap n ω x)
            (Zb LetacGeneral.negativeMap n ω y)) atTop (𝓝 0)) ∧
      MeasurableSet (Set.univ : Set (ℕ → Fin 1)) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)),
        ω ∈ (Set.univ : Set (ℕ → Fin 1))) ∧
      Measurable (Ψ LetacGeneral.negativeMap) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ Tendsto (fun n => ∫⁻ ω,
            (LetacGeneral.witnessF (X LetacGeneral.negativeMap n ω 1) : ℝ≥0∞)
            ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1))) atTop
          (𝓝 (∫⁻ z, (LetacGeneral.witnessF z : ℝ≥0∞)
            ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
              (Zl LetacGeneral.negativeMap Set.univ 0)))) := by
  refine ⟨isClosed_Icc, fun a y hy => hy, fun a => continuousOn_id,
    fun ω _ => Set.mem_univ _, fun ω _ x _ => ?_, fun hmerge => ?_,
    MeasurableSet.univ, Eventually.of_forall fun ω => Set.mem_univ ω,
    LetacGeneral.measurable_negativeMap, ⟨le_refl 0, zero_le_one⟩,
    ⟨zero_le_one, le_refl 1⟩, fun hlim => ?_⟩
  · have hfun : (fun n => Zb LetacGeneral.negativeMap n ω x) = fun _ => x :=
      funext fun n => LetacGeneral.Zb_negativeMap n ω x
    rw [hfun]
    exact cauchySeq_const x
  · have h1 := hmerge (fun _ => 0) (Set.mem_univ _) 0 ⟨le_refl 0, zero_le_one⟩ 1
      ⟨zero_le_one, le_refl 1⟩
    have hfun : (fun n => dist (Zb LetacGeneral.negativeMap n (fun _ => 0) 0)
          (Zb LetacGeneral.negativeMap n (fun _ => 0) 1)) = fun _ => (1 : ℝ) :=
      funext fun n => by
        rw [LetacGeneral.Zb_negativeMap, LetacGeneral.Zb_negativeMap]
        norm_num [Real.dist_eq]
    rw [hfun] at h1
    have heq := tendsto_nhds_unique tendsto_const_nhds h1
    norm_num at heq
  · have hconst : (fun n => ∫⁻ ω,
          (LetacGeneral.witnessF (X LetacGeneral.negativeMap n ω 1) : ℝ≥0∞)
          ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)))
        = fun _ => (1 : ℝ≥0∞) := by
      funext n
      rw [show (fun ω => (LetacGeneral.witnessF
            (X LetacGeneral.negativeMap n ω 1) : ℝ≥0∞)) = fun _ => 1 from
        funext fun ω => by
          rw [LetacGeneral.X_negativeMap]
          exact LetacGeneral.witnessF_one]
      simp
    have hRHS : (∫⁻ z, (LetacGeneral.witnessF z : ℝ≥0∞)
          ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 1)).map
            (Zl LetacGeneral.negativeMap Set.univ 0))) = 0 := by
      rw [show Zl LetacGeneral.negativeMap Set.univ 0 = fun _ => (0 : ℝ) from
        funext fun ω => Zl_negativeMap 0 ω, Measure.map_const]
      simp only [measure_univ, one_smul]
      simp [LetacGeneral.witnessF_zero]
    rw [hconst, hRHS] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)


end LetacAe

end

#print axioms LetacAe.Zl_fixed
#print axioms LetacAe.stationary
#print axioms LetacAe.unique
#print axioms LetacAe.converge
#print axioms LetacAe.converge_witness
#print axioms LetacAe.converge_merge_drop_NEGATIVE
