/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FixedPointTheorems.brouwer
import FixedPointTheorems.kakutani
import SetValuedGND
import MaximumTheorem
import GEOverlap

/-!
# Fixed-point toolkit interface (Stage 1277)

**Status: PARTIAL.**

Milestone 6 (general CRRA under shocks) needs a finite-dimensional fixed
point. The toolkit audit settled the roadmap's question: no prerequisite
fixed-point stage is needed. Brouwer and Kakutani already exist, pinned and
axiom-audited, via the external dependency declared in `lakefile.toml` and
attributed in `NOTICE.md` — not via Mathlib, which has no Brouwer, Kakutani
or Schauder fixed-point theorem. Both are already in routine use in this
repository, with wrappers proved: `GEOverlap.priceSimplex` and
`GEOverlap.simplex_kakutani`, `SetValuedGND.setValued_gnd`, and
`MaximumTheorem.argmax_closedGraph / argmax_nonempty / argmax_convex`.

This stage is therefore a thin interface, kept separate to preserve the
roadmap's "check the toolkit first" intent at low cost. It gives Stages
1278 and 1285 a single citation point, so dependency names appear in
exactly one new file, and it proves the only new content the milestone
needs from the toolkit itself: closed-graph assembly for finite products
and for sums of correspondences with compactly contained values.

**Lineage record.** Exactly one lineage is to be imported by later
Milestone 6 files: `SetValuedGND` plus `MaximumTheorem`, through this
interface. Near-identical copies of the Gale–Nikaido–Debreu and
maximum-theorem developments exist in `ArrowDebreuGeneral`,
`ArrowDebreuCapstone`, `ConvexValuedProduction` and `ExactClearing`;
those files are not to be imported for this purpose, and no third copy
of the argument is to be proved. One route per file: continuous function
with Brouwer, or correspondence with Kakutani. Stage 1278 takes the
correspondence route, because CRRA best responses are genuinely
set-valued at corners (binding no-borrowing, Stage 1183; portfolio split
unpinned at equal returns, Stage 1240), so a Brouwer selection would need
exactly the continuity that fails at the boundary.

**Results.**

* `brouwer_interface`, `kakutani_interface`: the two consumed theorems
  restated in repository conventions, explicit domain hypotheses named
  `hcvx hcmpct hne`. Each is a one-line citation.
* `gnd_interface`: `SetValuedGND.setValued_gnd` restated, so the Walras
  form available to Stage 1278 is visible beside the raw theorems. The
  Wave 10 lesson is recorded here: Stage 1243's Walras weights
  `(1, p, p, -1)` at one scalar price did not match this simplex shape,
  so the sign and shape check belongs at design time, not after drafting.
* `closedGraph_prod`: the product of two closed-graph correspondences
  has closed graph.
* `closedGraph_sum`: the sum of two closed-graph correspondences has
  closed graph when one of them has values contained in a fixed compact
  set. The compact containment is a real hypothesis, not decoration:
  without it the two summands can escape to infinity in opposite
  directions along a convergent sequence of sums, and the conclusion is
  false in general. Stage 1278's truncated domain supplies it.
* `argmax_package`: the maximum-theorem bundle — continuous objective,
  closed-graph budget, sequential lower hemicontinuity, quasiconcavity —
  implying closed graph, nonempty values and convex values, citing
  `MaximumTheorem` with named arguments. One hypothesis bundle Stage
  1278 can discharge field by field.
* NEGATIVE `closedGraph_not_hemicontinuity`: closed graph does not imply
  upper hemicontinuity. The correspondence `x ↦ {x⁻¹}` for `x ≠ 0`,
  `0 ↦ {0}`, has closed graph and is not upper hemicontinuous at `0`:
  values escape every bounded neighbourhood of `{0}` arbitrarily close
  to `0`. Restating Stage 1278 in Mathlib's hemicontinuity language
  would therefore strand it: the consumed Kakutani hypothesis is
  `closedGraph`, and no bridge from `UpperHemicontinuous` is needed or
  claimed. Approximate fixed points are likewise not clearing: the
  dependency's approximate statement gives, for each `ε > 0`, points
  within `ε` whose values contain a convex combination near the point,
  which is strictly weaker than a fixed point and is not used here.
* `toolkit_witness`: non-vacuity with selecting legs. The swap map on
  `GEOverlap.priceSimplex (Fin 2)` for Brouwer. It is not the identity.
  Its fixed point is `![1 / 2, 1 / 2]`. The singleton swap correspondence
  for Kakutani. Its fixed point is the same point. A bounded excess
  correspondence for GND. Clearing selects `![1 / 2, 1 / 2]`. Product and
  sum assembly on constant correspondences. The argmax package for
  `-(x - 1 / 2) ^ 2` on `Set.Icc 0 1`. Its only maximiser is `1 / 2`.

**Built on.** The pinned fixed-point dependency (`brouwer_fixed_point`,
`kakutani_fixed_point`, `closedGraph`); `GEOverlap.priceSimplex` with
its convexity, compactness and nonemptiness facts and
`GEOverlap.simplex_kakutani`; `SetValuedGND.setValued_gnd`;
`MaximumTheorem.argmax` and its three lemmas.

**Status: PARTIAL.** Interface, not new mathematics. Everything
substantive is supplied by the dependency and the landed wrappers;
derived here are only the assembly lemmas, the NEGATIVE exhibit and the
witness.

**Not claimed.** No Schauder or infinite-dimensional fixed point (none
is available, and Stage 1278 does not need one); no bridge between
`closedGraph` and Mathlib hemicontinuity in either direction beyond the
NEGATIVE above; no uniqueness; no statement that approximate fixed
points clear any market; nothing about the stochastic CRRA economy
itself, whose domain packaging, zero-price boundary behaviour and
closed-graph assembly for the aggregate are Stage 1278's work.
-/

noncomputable section

open Filter Topology

namespace FixedPointToolkit

/-- **Brouwer, interface form.** A continuous self-map of a nonempty
compact convex set in a finite-dimensional normed space has a fixed
point. One-line citation of the pinned dependency; the caller wraps the
map as `C(s, s)` and proves it lands in `s`. -/
theorem brouwer_interface {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Set V) (hcvx : Convex ℝ s)
    (hcmpct : IsCompact s) (hne : s.Nonempty) (f : C(s, s)) :
    ∃ x, f x = x :=
  brouwer_fixed_point s hcvx hcmpct hne f

/-- **Kakutani, interface form.** A correspondence on a nonempty compact
convex set in a finite-dimensional normed space, with closed graph and
nonempty convex values contained in the set, has a fixed point. Values
need no separate compactness: closed graph plus containment gives it.
One-line citation of the pinned dependency. -/
theorem kakutani_interface {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Set V) (hcvx : Convex ℝ s)
    (hcmpct : IsCompact s) (hne : s.Nonempty) (f : s → Set V)
    (hcg : closedGraph f)
    (hval : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty) :
    ∃ x : s, x.1 ∈ f x :=
  kakutani_fixed_point s hcvx hcmpct hne f hcg hval

/-- **Set-valued Gale–Nikaido–Debreu, interface form.** Restatement of
`SetValuedGND.setValued_gnd`: a convex-valued, closed-graph excess-demand
correspondence with values in a compact convex set and obeying Walras'
law at simplex prices has a clearing price. The Walras hypothesis shape
is the point of the restatement: Stage 1278 must check its aggregate
against this form at design time (the Wave 10 lesson). -/
theorem gnd_interface {S : Type*} [Fintype S] [Nonempty S]
    (K : Set (S → ℝ)) (hKcvx : Convex ℝ K) (hKcmp : IsCompact K)
    (hKne : K.Nonempty) (Z : (S → ℝ) → Set (S → ℝ))
    (hZsub : ∀ p, Z p ⊆ K) (hZcvx : ∀ p, Convex ℝ (Z p))
    (hZne : ∀ p, (Z p).Nonempty)
    (hZcg : IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ Z pr.1})
    (hwal : ∀ p ∈ GEOverlap.priceSimplex S, ∀ x ∈ Z p,
      (∑ s, p s * x s) ≤ 0) :
    ∃ p ∈ GEOverlap.priceSimplex S, ∃ x ∈ Z p, ∀ s, x s ≤ 0 :=
  SetValuedGND.setValued_gnd K hKcvx hKcmp hKne Z hZsub hZcvx hZne hZcg hwal

/-- **Closed-graph assembly: products.** The product correspondence
`x ↦ Φ x ×ˢ Ψ x` of two closed-graph correspondences has closed graph.
This is the finite-product step Stage 1278 needs across dates and
states. -/
theorem closedGraph_prod {X V W : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [TopologicalSpace W]
    (Φ : X → Set V) (Ψ : X → Set W)
    (hΦ : closedGraph Φ) (hΨ : closedGraph Ψ) :
    closedGraph (fun x => Φ x ×ˢ Ψ x) := by
  have h1 : IsClosed {z : X × (V × W) | z.2.1 ∈ Φ z.1} :=
    IsClosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) hΦ
  have h2 : IsClosed {z : X × (V × W) | z.2.2 ∈ Ψ z.1} :=
    IsClosed.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) hΨ
  have heq : {z : X × (V × W) | z.2 ∈ Φ z.1 ×ˢ Ψ z.1}
      = {z : X × (V × W) | z.2.1 ∈ Φ z.1}
        ∩ {z : X × (V × W) | z.2.2 ∈ Ψ z.1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
  show IsClosed {z : X × (V × W) | z.2 ∈ Φ z.1 ×ˢ Ψ z.1}
  rw [heq]
  exact h1.inter h2

/-- **Closed-graph assembly: sums.** The sum correspondence
`x ↦ {y + z | y ∈ Φ x, z ∈ Ψ x}` of two closed-graph correspondences
has closed graph when the values of `Φ` are contained in one fixed
compact set `K`. Compact containment is essential: without it the
summands can escape in opposite directions along a convergent sequence
of sums. Stage 1278's truncated domain is what supplies `K`. -/
theorem closedGraph_sum {X V : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace V]
    [FirstCountableTopology V] [T2Space V]
    [AddCommGroup V] [ContinuousAdd V] [ContinuousNeg V]
    (Φ Ψ : X → Set V) (hΦ : closedGraph Φ) (hΨ : closedGraph Ψ)
    (K : Set V) (hK : IsCompact K) (hΦK : ∀ x, Φ x ⊆ K) :
    closedGraph (fun x => {w | ∃ y ∈ Φ x, ∃ z ∈ Ψ x, y + z = w}) := by
  apply IsSeqClosed.isClosed
  intro u l hu hl
  have hchoice : ∀ n, ∃ y ∈ Φ (u n).1, ∃ z ∈ Ψ (u n).1, y + z = (u n).2 :=
    fun n => hu n
  choose y hy z hz hsum using hchoice
  obtain ⟨y0, _hy0K, φ, hφmono, hφlim⟩ :=
    hK.tendsto_subseq (fun n => hΦK (u n).1 (hy n))
  have hxlim : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 l.1) :=
    (continuous_fst.tendsto l).comp (hl.comp hφmono.tendsto_atTop)
  have hwlim : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 l.2) :=
    (continuous_snd.tendsto l).comp (hl.comp hφmono.tendsto_atTop)
  have hy0 : y0 ∈ Φ l.1 := by
    have hmem : (l.1, y0) ∈ {pr : X × V | pr.2 ∈ Φ pr.1} :=
      hΦ.mem_of_tendsto (hxlim.prodMk_nhds hφlim)
        (Filter.Eventually.of_forall (fun n => hy (φ n)))
    exact hmem
  have hzlim : Tendsto (fun n => z (φ n)) atTop (𝓝 (l.2 - y0)) := by
    have heq : (fun n => z (φ n))
        = (fun n => (u (φ n)).2 - y (φ n)) := by
      funext n
      have h := hsum (φ n)
      rw [← h]
      abel
    rw [heq]
    simpa [sub_eq_add_neg] using hwlim.add hφlim.neg
  have hz0 : l.2 - y0 ∈ Ψ l.1 := by
    have hmem : (l.1, l.2 - y0) ∈ {pr : X × V | pr.2 ∈ Ψ pr.1} :=
      hΨ.mem_of_tendsto (hxlim.prodMk_nhds hzlim)
        (Filter.Eventually.of_forall (fun n => hz (φ n)))
    exact hmem
  exact ⟨y0, hy0, l.2 - y0, hz0, by abel⟩

/-- **Maximum-theorem package.** Continuous objective, closed-graph
budget correspondence, sequential lower hemicontinuity of the budget,
compact nonempty budget values and quasiconcavity in the choice imply
the argmax correspondence has closed graph, nonempty values and convex
values — exactly the three properties Kakutani consumes. Bundled
citation of `MaximumTheorem.argmax_closedGraph`, `argmax_nonempty` and
`argmax_convex`, for Stage 1278 to discharge field by field. -/
theorem argmax_package {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [FirstCountableTopology P]
    [FirstCountableTopology X] [AddCommMonoid X] [Module ℝ X]
    (f : P × X → ℝ) (hf : Continuous f) (B : P → Set X)
    (hBcl : IsClosed {pr : P × X | pr.2 ∈ B pr.1})
    (hlhc : ∀ (p : P) (y : X), y ∈ B p → ∀ q : ℕ → P,
      Tendsto q atTop (𝓝 p) →
      ∃ w : ℕ → X, (∀ n, w n ∈ B (q n)) ∧ Tendsto w atTop (𝓝 y))
    (hBcmp : ∀ p, IsCompact (B p)) (hBne : ∀ p, (B p).Nonempty)
    (hq : ∀ p, QuasiconcaveOn ℝ (B p) (fun x => f (p, x))) :
    IsClosed {pr : P × X | pr.2 ∈ MaximumTheorem.argmax f B pr.1}
      ∧ (∀ p, (MaximumTheorem.argmax f B p).Nonempty)
      ∧ (∀ p, Convex ℝ (MaximumTheorem.argmax f B p)) := by
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · exact MaximumTheorem.argmax_closedGraph f hf B hBcl hlhc
  · exact MaximumTheorem.argmax_nonempty f B p (hBcmp p) (hBne p)
      (hf.comp (continuous_const.prodMk continuous_id))
  · exact MaximumTheorem.argmax_convex f B p (hq p)

/-- The escaping correspondence of the NEGATIVE: inverse away from
zero, `{0}` at zero. -/
def escapeCorr (x : ℝ) : Set ℝ := if x = 0 then {0} else {x⁻¹}

/-- **NEGATIVE: closed graph is not upper hemicontinuity.**
`escapeCorr` has closed graph — along any convergent sequence of graph
points the second coordinate is forced — but it is not upper
hemicontinuous at `0`, since values `x⁻¹` escape the neighbourhood
`Set.Iio 1` of `{0}` arbitrarily close to `0`. The Kakutani hypothesis
consumed by this repository is `closedGraph`; restating in Mathlib's
hemicontinuity language would strand Stage 1278, and no bridge is
claimed. -/
theorem closedGraph_not_hemicontinuity :
    closedGraph escapeCorr
      ∧ ¬ UpperHemicontinuousAt escapeCorr 0 := by
  constructor
  · apply IsSeqClosed.isClosed
    intro u l hu hl
    have hxlim : Tendsto (fun n => (u n).1) atTop (𝓝 l.1) :=
      (continuous_fst.tendsto l).comp hl
    have hylim : Tendsto (fun n => (u n).2) atTop (𝓝 l.2) :=
      (continuous_snd.tendsto l).comp hl
    have hmem : ∀ n, (u n).2 = ((u n).1)⁻¹ ∨ ((u n).1 = 0 ∧ (u n).2 = 0) := by
      intro n
      have h : (u n).2 ∈ escapeCorr (u n).1 := hu n
      by_cases hx : (u n).1 = 0
      · right
        refine ⟨hx, ?_⟩
        simp only [escapeCorr, hx, ↓reduceIte, Set.mem_singleton_iff] at h
        exact h
      · left
        simp only [escapeCorr, hx, ↓reduceIte, Set.mem_singleton_iff] at h
        exact h
    by_cases ha : l.1 = 0
    · -- Then `l.2 = 0`: otherwise `(u n).1 = ((u n).2)⁻¹` eventually in
      -- the limit forces `l.1 = l.2⁻¹ ≠ 0`.
      have hb : l.2 = 0 := by
        by_contra hb
        have hinv : Tendsto (fun n => ((u n).2)⁻¹) atTop (𝓝 l.2⁻¹) :=
          hylim.inv₀ hb
        have heq : (fun n => (u n).1) = (fun n => ((u n).2)⁻¹) := by
          funext n
          rcases hmem n with h | ⟨h1, h2⟩
          · rw [h, inv_inv]
          · rw [h1, h2, inv_zero]
        rw [heq] at hxlim
        have huniq : l.1 = l.2⁻¹ := tendsto_nhds_unique hxlim hinv
        rw [ha] at huniq
        exact hb (inv_eq_zero.mp huniq.symm)
      show l.2 ∈ escapeCorr l.1
      simp only [escapeCorr, ha, ↓reduceIte, Set.mem_singleton_iff]
      exact hb
    · have hev : ∀ᶠ n in atTop, (u n).1 ≠ 0 :=
        hxlim.eventually_ne ha
      have hylim' : Tendsto (fun n => (u n).2) atTop (𝓝 l.1⁻¹) := by
        have hinv : Tendsto (fun n => ((u n).1)⁻¹) atTop (𝓝 l.1⁻¹) :=
          hxlim.inv₀ ha
        refine hinv.congr' ?_
        filter_upwards [hev] with n hn
        rcases hmem n with h | ⟨h1, -⟩
        · exact h.symm
        · exact absurd h1 hn
      have hb : l.2 = l.1⁻¹ := tendsto_nhds_unique hylim hylim'
      show l.2 ∈ escapeCorr l.1
      simp only [escapeCorr, ha, ↓reduceIte, Set.mem_singleton_iff]
      exact hb
  · intro hU
    have ht : Set.Iio (1 : ℝ) ∈ 𝓝ˢ (escapeCorr 0) := by
      rw [IsOpen.mem_nhdsSet isOpen_Iio]
      simp only [escapeCorr, ↓reduceIte]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact Set.mem_Iio.mpr zero_lt_one
    have hev := (upperHemicontinuousAt_iff.mp hU) (Set.Iio 1) ht
    have hsub : ∀ᶠ x' in 𝓝 (0 : ℝ), escapeCorr x' ⊆ Set.Iio 1 :=
      hev.mono (fun x' hx' => subset_of_mem_nhdsSet hx')
    rw [Metric.eventually_nhds_iff] at hsub
    obtain ⟨δ, hδ, hδsub⟩ := hsub
    set x' := min (δ / 2) (1 / 2) with hx'def
    have hx'pos : 0 < x' := lt_min (by linarith) (by norm_num)
    have hx'ne : x' ≠ 0 := ne_of_gt hx'pos
    have hdist : dist x' 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx'pos]
      have h1 : x' ≤ δ / 2 := min_le_left _ _
      linarith
    have hmem := hδsub hdist
    have hval : x'⁻¹ ∈ escapeCorr x' := by
      simp only [escapeCorr, hx'ne, ↓reduceIte, Set.mem_singleton_iff]
    have hlt : x'⁻¹ < 1 := hmem hval
    have hx'le : x' ≤ 1 / 2 := min_le_right _ _
    have hge : (2 : ℝ) ≤ x'⁻¹ := by
      have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hx'pos).mpr hx'le
      norm_num at h
      exact h
    linarith

/-- Swap the two coordinates. -/
def swapVec (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 1, x 0]

#print axioms FixedPointToolkit.swapVec

/-- The swap map is continuous. -/
theorem swapVec_continuous : Continuous swapVec := by
  unfold swapVec
  fun_prop

#print axioms FixedPointToolkit.swapVec_continuous

/-- The swap map preserves the two-state price simplex. -/
theorem swapVec_mem {x : Fin 2 → ℝ}
    (hx : x ∈ GEOverlap.priceSimplex (Fin 2)) :
    swapVec x ∈ GEOverlap.priceSimplex (Fin 2) := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> simp [swapVec] <;> exact hx.1 _
  · rw [Fin.sum_univ_two]
    simp only [swapVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hx.2
    rw [Fin.sum_univ_two] at h
    linarith

#print axioms FixedPointToolkit.swapVec_mem

/-- The swap map as a continuous self-map of the simplex. -/
def swapSimplex :
    C(GEOverlap.priceSimplex (Fin 2), GEOverlap.priceSimplex (Fin 2)) where
  toFun x := ⟨swapVec x.1, swapVec_mem x.2⟩
  continuous_toFun :=
    Continuous.subtype_mk (swapVec_continuous.comp continuous_subtype_val) _

#print axioms FixedPointToolkit.swapSimplex

/-- The singleton swap correspondence. -/
def swapCorr (x : GEOverlap.priceSimplex (Fin 2)) : Set (Fin 2 → ℝ) :=
  {swapVec x.1}

#print axioms FixedPointToolkit.swapCorr

/-- Bounded signed price gap for the GND witness leg. The sign is the
sign of `p 1 - p 0`. The value is bounded by one in absolute value. -/
def gndDiff (p : Fin 2 → ℝ) : ℝ :=
  (p 1 - p 0) / (1 + (p 1 - p 0) ^ 2)

#print axioms FixedPointToolkit.gndDiff

/-- The GND witness excess correspondence. It is a singleton. -/
def gndExcess (p : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {![gndDiff p, -gndDiff p]}

#print axioms FixedPointToolkit.gndExcess

/-- **Non-vacuity witness, selecting form.** Brouwer applied to the
swap map. The swap map is not the identity. Every fixed point it
returns is `![1 / 2, 1 / 2]`. Kakutani applied to the singleton swap
correspondence. Membership in the correspondence selects the same
point. GND applied to the bounded excess correspondence `gndExcess`.
Clearing selects `![1 / 2, 1 / 2]`. Product and sum assembly on
constant correspondences. The argmax package for `-(x - 1 / 2) ^ 2`
on `Set.Icc 0 1`. The package gives a maximiser. Every maximiser is
`1 / 2`. And `1 / 2` is a maximiser. -/
theorem toolkit_witness :
    (∃ x : GEOverlap.priceSimplex (Fin 2),
          swapSimplex x = x ∧ x.1 = ![1 / 2, 1 / 2]
            ∧ swapSimplex ≠ ContinuousMap.id _)
      ∧ (∃ x : GEOverlap.priceSimplex (Fin 2),
          x.1 ∈ swapCorr x ∧ x.1 = ![1 / 2, 1 / 2])
      ∧ (∃ p ∈ GEOverlap.priceSimplex (Fin 2),
          ∃ x ∈ gndExcess p, (∀ s, x s ≤ 0) ∧ p = ![1 / 2, 1 / 2])
      ∧ (closedGraph (fun _ : GEOverlap.priceSimplex (Fin 2) =>
            GEOverlap.priceSimplex (Fin 2)
              ×ˢ GEOverlap.priceSimplex (Fin 2))
          ∧ closedGraph (fun _ : GEOverlap.priceSimplex (Fin 2) =>
            {w : Fin 2 → ℝ | ∃ y ∈ GEOverlap.priceSimplex (Fin 2),
              ∃ z ∈ GEOverlap.priceSimplex (Fin 2), y + z = w}))
      ∧ (∀ p : ℝ, (MaximumTheorem.argmax
            (fun pr : ℝ × ℝ => -(pr.2 - 1 / 2) ^ 2)
            (fun _ => Set.Icc (0 : ℝ) 1) p).Nonempty
          ∧ (∀ y ∈ MaximumTheorem.argmax
              (fun pr : ℝ × ℝ => -(pr.2 - 1 / 2) ^ 2)
              (fun _ => Set.Icc (0 : ℝ) 1) p, y = 1 / 2)
          ∧ (1 / 2 : ℝ) ∈ MaximumTheorem.argmax
              (fun pr : ℝ × ℝ => -(pr.2 - 1 / 2) ^ 2)
              (fun _ => Set.Icc (0 : ℝ) 1) p) := by
  have hcg : closedGraph (fun _ : GEOverlap.priceSimplex (Fin 2) =>
      GEOverlap.priceSimplex (Fin 2)) :=
    IsClosed.preimage continuous_snd GEOverlap.priceSimplex_compact.isClosed
  have hhalf : ∀ x : GEOverlap.priceSimplex (Fin 2),
      x.1 = swapVec x.1 → x.1 = ![1 / 2, 1 / 2] := by
    intro x hx
    have h01 : x.1 0 = x.1 1 := by
      have h := congrFun hx 0
      simp only [swapVec, Matrix.cons_val_zero] at h
      exact h
    have hsum : x.1 0 + x.1 1 = 1 := by
      have h := x.2.2
      rw [Fin.sum_univ_two] at h
      exact h
    funext s
    fin_cases s <;> simp <;> linarith
  have hswap_ne : swapSimplex ≠ ContinuousMap.id _ := by
    intro h
    have happ := congrFun (congrArg DFunLike.coe h)
      (⟨![1, 0], ⟨fun s => by fin_cases s <;> norm_num,
        by rw [Fin.sum_univ_two]; norm_num⟩⟩ :
        GEOverlap.priceSimplex (Fin 2))
    have hcoord := congrFun (congrArg Subtype.val happ) 0
    simp [swapSimplex, swapVec] at hcoord
  refine ⟨?_, ?_, ?_, ⟨closedGraph_prod _ _ hcg hcg,
    closedGraph_sum _ _ hcg hcg (GEOverlap.priceSimplex (Fin 2))
      GEOverlap.priceSimplex_compact (fun _ => subset_rfl)⟩, ?_⟩
  · obtain ⟨x, hx⟩ := brouwer_interface (GEOverlap.priceSimplex (Fin 2))
      GEOverlap.priceSimplex_convex GEOverlap.priceSimplex_compact
      GEOverlap.priceSimplex_nonempty swapSimplex
    refine ⟨x, hx, hhalf x ?_, hswap_ne⟩
    have h := congrArg Subtype.val hx
    exact h.symm
  · have hcgswap : closedGraph swapCorr := by
      show IsClosed {pr : GEOverlap.priceSimplex (Fin 2) × (Fin 2 → ℝ) |
        pr.2 ∈ swapCorr pr.1}
      have heq : {pr : GEOverlap.priceSimplex (Fin 2) × (Fin 2 → ℝ) |
            pr.2 ∈ swapCorr pr.1}
          = {pr : GEOverlap.priceSimplex (Fin 2) × (Fin 2 → ℝ) |
            pr.2 = swapVec pr.1.1} := by
        ext pr
        simp [swapCorr]
      rw [heq]
      exact isClosed_eq continuous_snd
        (swapVec_continuous.comp
          (continuous_subtype_val.comp continuous_fst))
    obtain ⟨x, hx⟩ := kakutani_interface (GEOverlap.priceSimplex (Fin 2))
      GEOverlap.priceSimplex_convex GEOverlap.priceSimplex_compact
      GEOverlap.priceSimplex_nonempty swapCorr hcgswap
      (fun x => ⟨by
        intro y hy
        simp only [swapCorr, Set.mem_singleton_iff] at hy
        rw [hy]
        exact swapVec_mem x.2, convex_singleton _, ⟨swapVec x.1, rfl⟩⟩)
    refine ⟨x, hx, hhalf x ?_⟩
    simp only [swapCorr, Set.mem_singleton_iff] at hx
    exact hx
  · -- GND leg. The value box is the unit box. Walras holds by sign.
    have hdiff_cont : Continuous gndDiff := by
      unfold gndDiff
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro p
        have h : (0 : ℝ) < 1 + (p 1 - p 0) ^ 2 := by
          have := sq_nonneg (p 1 - p 0)
          linarith
        exact h.ne'
    have hdiff_abs : ∀ p : Fin 2 → ℝ, |gndDiff p| ≤ 1 := by
      intro p
      unfold gndDiff
      rw [abs_div, div_le_one (by
        have h : (0 : ℝ) < |1 + (p 1 - p 0) ^ 2| := by
          rw [abs_of_pos (by
            have := sq_nonneg (p 1 - p 0)
            linarith)]
          have := sq_nonneg (p 1 - p 0)
          linarith
        exact h)]
      rw [abs_of_pos (by
        have := sq_nonneg (p 1 - p 0)
        linarith : (0 : ℝ) < 1 + (p 1 - p 0) ^ 2)]
      have h1 : 2 * |p 1 - p 0| ≤ 1 + (p 1 - p 0) ^ 2 := by
        have h := sq_nonneg (|p 1 - p 0| - 1)
        nlinarith [h, sq_abs (p 1 - p 0), abs_nonneg (p 1 - p 0)]
      linarith [abs_nonneg (p 1 - p 0)]
    obtain ⟨p, hp, x, hx, hclear⟩ := gnd_interface
      (Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1)
      (convex_pi fun _ _ => convex_Icc (-1) 1)
      (isCompact_univ_pi fun _ => isCompact_Icc)
      ⟨0, by
        intro s _
        norm_num⟩
      gndExcess
      (fun p y hy => by
        simp only [gndExcess, Set.mem_singleton_iff] at hy
        rw [hy]
        intro s _
        fin_cases s <;> simp <;>
          constructor <;>
          linarith [neg_abs_le (gndDiff p), le_abs_self (gndDiff p),
            hdiff_abs p])
      (fun p => convex_singleton _)
      (fun p => ⟨![gndDiff p, -gndDiff p], rfl⟩)
      (by
        have heq : {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
              pr.2 ∈ gndExcess pr.1}
            = {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
              pr.2 = ![gndDiff pr.1, -gndDiff pr.1]} := by
          ext pr
          simp [gndExcess]
        rw [heq]
        apply isClosed_eq continuous_snd
        fun_prop (disch := assumption))
      (fun p hp x hx => by
        simp only [gndExcess, Set.mem_singleton_iff] at hx
        rw [hx, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : p 0 * gndDiff p + p 1 * -gndDiff p
            = -((p 1 - p 0) ^ 2 / (1 + (p 1 - p 0) ^ 2)) := by
          unfold gndDiff
          field_simp
          ring
        rw [heq]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _)
          (by have := sq_nonneg (p 1 - p 0); linarith)))
    refine ⟨p, hp, x, hx, hclear, ?_⟩
    simp only [gndExcess, Set.mem_singleton_iff] at hx
    have hd0 : gndDiff p = 0 := by
      have h0 := hclear 0
      have h1 := hclear 1
      rw [hx] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith
    have hp01 : p 0 = p 1 := by
      unfold gndDiff at hd0
      have hnum : p 1 - p 0 = 0 := by
        rcases div_eq_zero_iff.mp hd0 with h | h
        · exact h
        · exfalso
          have := sq_nonneg (p 1 - p 0)
          linarith
      linarith
    have hsum : p 0 + p 1 = 1 := by
      have h := hp.2
      rw [Fin.sum_univ_two] at h
      exact h
    funext s
    fin_cases s <;> simp <;> linarith
  · intro p
    have hpack := argmax_package
      (fun pr : ℝ × ℝ => -(pr.2 - 1 / 2) ^ 2)
      (by fun_prop)
      (fun _ => Set.Icc (0 : ℝ) 1)
      (IsClosed.preimage continuous_snd isClosed_Icc)
      (fun p y hy q _ => ⟨fun _ => y, fun _ => hy, tendsto_const_nhds⟩)
      (fun _ => isCompact_Icc)
      (fun _ => ⟨0, by norm_num⟩)
      (fun _ r x hx y hy a b ha hb hab =>
        ⟨(convex_Icc (0 : ℝ) 1) hx.1 hy.1 ha hb hab, by
          have hsq : (a * x + b * y - 1 / 2) ^ 2
              ≤ a * (x - 1 / 2) ^ 2 + b * (y - 1 / 2) ^ 2 := by
            have heq : a * (x - 1 / 2) ^ 2 + b * (y - 1 / 2) ^ 2
                - (a * x + b * y - 1 / 2) ^ 2
                = a * b * (x - y) ^ 2 := by
              have hb_eq : b = 1 - a := by linarith
              rw [hb_eq]
              ring
            have hnn : (0 : ℝ) ≤ a * b * (x - y) ^ 2 :=
              mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
            linarith
          simp only [smul_eq_mul]
          nlinarith [hx.2, hy.2, hsq, ha, hb, hab]⟩)
    refine ⟨hpack.2.1 p, fun y hy => ?_, ?_⟩
    · have hle := hy.2 (1 / 2) (by norm_num)
      simp only at hle
      have hsq : (y - 1 / 2) ^ 2 ≤ 0 := by nlinarith [hle]
      have : y - 1 / 2 = 0 := by
        have h := sq_nonneg (y - 1 / 2)
        have h2 : (y - 1 / 2) ^ 2 = 0 := le_antisymm hsq h
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
      linarith
    · refine ⟨by norm_num, fun z _ => ?_⟩
      simp only
      have := sq_nonneg (z - 1 / 2)
      nlinarith

#print axioms FixedPointToolkit.brouwer_interface
#print axioms FixedPointToolkit.kakutani_interface
#print axioms FixedPointToolkit.gnd_interface
#print axioms FixedPointToolkit.closedGraph_prod
#print axioms FixedPointToolkit.closedGraph_sum
#print axioms FixedPointToolkit.argmax_package
#print axioms FixedPointToolkit.escapeCorr
#print axioms FixedPointToolkit.closedGraph_not_hemicontinuity
#print axioms FixedPointToolkit.toolkit_witness

/-- **Backfill witness.** The headline interface
`brouwer_interface` applied by name to the swap map on the
two-state price simplex. The fixed point it returns is
`![1 / 2, 1 / 2]`, and the swap map is not the identity. -/
theorem brouwer_interface_witness :
    ∃ x : GEOverlap.priceSimplex (Fin 2),
      swapSimplex x = x ∧ x.1 = ![(1 / 2 : ℝ), 1 / 2] ∧
        swapSimplex ≠ ContinuousMap.id _ := by
  obtain ⟨x, hx⟩ := brouwer_interface
    (GEOverlap.priceSimplex (Fin 2)) GEOverlap.priceSimplex_convex
    GEOverlap.priceSimplex_compact GEOverlap.priceSimplex_nonempty
    swapSimplex
  refine ⟨x, hx, ?_, toolkit_witness.1.choose_spec.2.2⟩
  have hval : x.1 = swapVec x.1 := by
    have h := congrArg Subtype.val hx
    exact h.symm
  have h01 : x.1 0 = x.1 1 := by
    have h := congrFun hval 0
    simp only [swapVec, Matrix.cons_val_zero] at h
    exact h
  have hsum : x.1 0 + x.1 1 = 1 := by
    have h := x.2.2
    rw [Fin.sum_univ_two] at h
    exact h
  have hx0 : x.1 (0 : Fin 2) = 1 / 2 := by linarith
  have hx1 : x.1 (1 : Fin 2) = 1 / 2 := by linarith
  funext s
  fin_cases s
  · show x.1 (0 : Fin 2) = ![(1 / 2 : ℝ), 1 / 2] 0
    simp only [Matrix.cons_val_zero]
    exact hx0
  · show x.1 (1 : Fin 2) = ![(1 / 2 : ℝ), 1 / 2] 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hx1

#print axioms FixedPointToolkit.brouwer_interface_witness

/-- **Backfill NEGATIVE, dropping `hcvx`.** The same swap map,
restricted to the two-point set `{![1, 0], ![0, 1]}`. The set
is compact and nonempty, so `hcmpct` and `hne` of
`brouwer_interface` still hold, but the named hypothesis
`hcvx : Convex ℝ s` fails: the midpoint `![1 / 2, 1 / 2]` is
not in the set. The swap self-map of the two-point set has
no fixed point. Convexity is load-bearing. -/
theorem brouwer_NEGATIVE_dropping_hcvx :
    ∃ s : Set (Fin 2 → ℝ), ∃ f : C(s, s),
      IsCompact s ∧ s.Nonempty ∧ ¬ Convex ℝ s ∧
        ¬ ∃ x, f x = x := by
  refine ⟨{![(1 : ℝ), 0], ![0, 1]},
    ⟨fun x => ⟨swapVec x.1, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hx2 : x.1 = ![(1 : ℝ), 0] ∨ x.1 = ![(0 : ℝ), 1] := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff]
        using x.2
    show swapVec x.1 = ![(1 : ℝ), 0]
      ∨ swapVec x.1 = ![(0 : ℝ), 1]
    rcases hx2 with h | h
    · right
      rw [h]
      funext s
      fin_cases s
      · simp [swapVec]
      · simp [swapVec]
    · left
      rw [h]
      funext s
      fin_cases s
      · simp [swapVec]
      · simp [swapVec]
  · exact Continuous.subtype_mk
      (swapVec_continuous.comp continuous_subtype_val) _
  · exact Set.Finite.isCompact
      (Set.finite_insert.mpr (Set.finite_singleton _))
  · exact ⟨![(1 : ℝ), 0], by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl trivial⟩
  · intro hcvx
    have hmid := hcvx
      (show (![(1 : ℝ), 0] : Fin 2 → ℝ)
          ∈ {![(1 : ℝ), 0], ![0, 1]} from by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inl trivial)
      (show (![(0 : ℝ), 1] : Fin 2 → ℝ)
          ∈ {![(1 : ℝ), 0], ![0, 1]} from by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr trivial)
      (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid' : (1 / 2 : ℝ) • ![(1 : ℝ), 0]
          + (1 / 2 : ℝ) • ![(0 : ℝ), 1] = ![(1 : ℝ), 0]
        ∨ (1 / 2 : ℝ) • ![(1 : ℝ), 0]
          + (1 / 2 : ℝ) • ![(0 : ℝ), 1] = ![(0 : ℝ), 1] := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff]
        using hmid
    rcases hmid' with h | h
    · have hcoord := congrFun h 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero] at hcoord
      norm_num at hcoord
    · have hcoord := congrFun h 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero] at hcoord
      norm_num at hcoord
  · rintro ⟨x, hx⟩
    have hcoord : swapVec x.1 0 = x.1 0 :=
      congrFun (congrArg Subtype.val hx) 0
    have hx2 : x.1 = ![(1 : ℝ), 0] ∨ x.1 = ![(0 : ℝ), 1] := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff]
        using x.2
    rcases hx2 with h | h
    · rw [h] at hcoord
      simp [swapVec] at hcoord
    · rw [h] at hcoord
      simp [swapVec] at hcoord

#print axioms FixedPointToolkit.brouwer_NEGATIVE_dropping_hcvx

end FixedPointToolkit

end
