import GEOverlap
import SetValuedGND

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
open GEOverlap

/-!

**Status: PARTIAL.**
Stage 254: production equilibrium with convex-valued demand and supply.

Wires the set-valued Gale–Nikaido–Debreu engine (`SetValuedGND`) into a production economy whose
consumer excess demand `Z` and net supply `Y` are correspondences (convex-valued, closed
graph, values in compact convex sets) linked by the production Walras law.  No strict
concavity is needed on either side.
-/

open scoped Pointwise
open Filter Topology

/-- A production economy with set-valued consumer excess demand and net supply. -/
structure CorrProductionEconomy (S : Type*) [Fintype S] where
  Z : (S → ℝ) → Set (S → ℝ)
  Y : (S → ℝ) → Set (S → ℝ)
  KZ : Set (S → ℝ)
  KY : Set (S → ℝ)
  KZ_convex : Convex ℝ KZ
  KY_convex : Convex ℝ KY
  KZ_compact : IsCompact KZ
  KY_compact : IsCompact KY
  Z_sub : ∀ p, Z p ⊆ KZ
  Y_sub : ∀ p, Y p ⊆ KY
  Z_convex : ∀ p, Convex ℝ (Z p)
  Y_convex : ∀ p, Convex ℝ (Y p)
  Z_nonempty : ∀ p, (Z p).Nonempty
  Y_nonempty : ∀ p, (Y p).Nonempty
  Z_closed : IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ Z pr.1}
  Y_closed : IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ Y pr.1}
  walras : ∀ p ∈ priceSimplex S, ∀ x ∈ Z p, ∀ y ∈ Y p,
    (∑ s, p s * x s) ≤ (∑ s, p s * y s)

namespace CorrProductionEconomy

variable {S : Type*} [Fintype S]

/-- The net excess-demand correspondence `Z p - Y p` has closed graph. -/
theorem net_closed (E : CorrProductionEconomy S) :
    IsClosed {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.Z pr.1 - E.Y pr.1} := by
  apply IsSeqClosed.isClosed
  intro u l hu hl
  have hu' : ∀ n, ∃ x ∈ E.Z (u n).1, ∃ y ∈ E.Y (u n).1, x - y = (u n).2 :=
    fun n => Set.mem_sub.1 (hu n)
  choose x hx y hy hxy using hu'
  obtain ⟨a, _, φ, hφ, hxa⟩ := E.KZ_compact.tendsto_subseq (fun n => E.Z_sub _ (hx n))
  have hxa' : Tendsto (fun n => x (φ n)) atTop (𝓝 a) := hxa
  have hlφ : Tendsto (fun n => u (φ n)) atTop (𝓝 l) := hl.comp hφ.tendsto_atTop
  have h1 : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 l.1) :=
    (continuous_fst.tendsto l).comp hlφ
  have h2 : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 l.2) :=
    (continuous_snd.tendsto l).comp hlφ
  have hy' : Tendsto (fun n => y (φ n)) atTop (𝓝 (a - l.2)) := by
    have he : (fun n => y (φ n)) = fun n => x (φ n) - (u (φ n)).2 := by
      funext n
      rw [← hxy (φ n), sub_sub_cancel]
    rw [he]
    exact hxa'.sub h2
  have hZ : a ∈ E.Z l.1 := by
    have hmem : (l.1, a) ∈ {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.Z pr.1} :=
      E.Z_closed.mem_of_tendsto (h1.prodMk_nhds hxa')
        (Filter.Eventually.of_forall (fun n => hx (φ n)))
    exact hmem
  have hY : a - l.2 ∈ E.Y l.1 := by
    have hmem : (l.1, a - l.2) ∈ {pr : (S → ℝ) × (S → ℝ) | pr.2 ∈ E.Y pr.1} :=
      E.Y_closed.mem_of_tendsto (h1.prodMk_nhds hy')
        (Filter.Eventually.of_forall (fun n => hy (φ n)))
    exact hmem
  exact Set.mem_sub.2 ⟨a, hZ, a - l.2, hY, sub_sub_cancel a l.2⟩

/-- **Production equilibrium with convex-valued demand and supply.** Some simplex price
`p`, demand selection `x ∈ Z p` and supply selection `y ∈ Y p` satisfy `x ≤ y` in every
good. -/
theorem equilibrium_exists [Nonempty S] (E : CorrProductionEconomy S) :
    ∃ p ∈ priceSimplex S, ∃ x ∈ E.Z p, ∃ y ∈ E.Y p, ∀ s, x s ≤ y s := by
  obtain ⟨p, hp, n, hn, hle⟩ := SetValuedGND.setValued_gnd (E.KZ - E.KY)
    (E.KZ_convex.sub E.KY_convex) (by
      have h : E.KZ - E.KY = (fun pr : (S → ℝ) × (S → ℝ) => pr.1 - pr.2) '' (E.KZ ×ˢ E.KY) := by
        ext n
        constructor
        · intro hn
          obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.1 hn
          exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact Set.mem_sub.2 ⟨a, ha, b, hb, rfl⟩
      rw [h]
      exact (E.KZ_compact.prod E.KY_compact).image continuous_sub)
    (((E.Z_nonempty 0).mono (E.Z_sub 0)).sub ((E.Y_nonempty 0).mono (E.Y_sub 0)))
    (fun p => E.Z p - E.Y p) (fun p => Set.sub_subset_sub (E.Z_sub p) (E.Y_sub p))
    (fun p => (E.Z_convex p).sub (E.Y_convex p))
    (fun p => (E.Z_nonempty p).sub (E.Y_nonempty p))
    E.net_closed
    (fun p hp n hn => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.1 hn
      have hw := E.walras p hp x hx y hy
      have h : ∑ s, p s * (x - y) s = (∑ s, p s * x s) - ∑ s, p s * y s := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun s _ => by rw [Pi.sub_apply]; ring)
      rw [h]
      linarith)
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.1 hn
  refine ⟨p, hp, x, hx, y, hy, fun s => ?_⟩
  have := hle s
  rw [Pi.sub_apply] at this
  linarith

/-- Non-vacuity witness for `equilibrium_exists`: two goods, constant
demand correspondence `Z p = {![1, 1]}` and constant supply correspondence
`Y p = {![2, 2]}`, with the same singletons as the compact convex bounds.
Every structure field holds (Walras' law because prices are non-negative)
and the headline is applied to this economy. -/
theorem witness_equilibrium_exists :
    ∃ E : CorrProductionEconomy (Fin 2),
      (∀ p, E.Z p = {![1, 1]}) ∧ (∀ p, E.Y p = {![2, 2]}) ∧
      E.KZ = {![1, 1]} ∧ E.KY = {![2, 2]} ∧
      (∀ p ∈ priceSimplex (Fin 2), ∀ x ∈ E.Z p, ∀ y ∈ E.Y p,
        (∑ s, p s * x s) ≤ (∑ s, p s * y s)) ∧
      ∃ p ∈ priceSimplex (Fin 2), ∃ x ∈ E.Z p, ∃ y ∈ E.Y p,
        ∀ s, x s ≤ y s := by
  have hclosed : ∀ a : Fin 2 → ℝ,
      IsClosed {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) | pr.2 ∈ ({a} : Set (Fin 2 → ℝ))} := by
    intro a
    have heq : {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) | pr.2 ∈ ({a} : Set (Fin 2 → ℝ))}
        = Set.univ ×ˢ {a} := by
      ext pr
      simp
    rw [heq]
    exact isClosed_univ.prod isClosed_singleton
  let E : CorrProductionEconomy (Fin 2) := {
    Z := fun _ => {![1, 1]}
    Y := fun _ => {![2, 2]}
    KZ := {![1, 1]}
    KY := {![2, 2]}
    KZ_convex := convex_singleton _
    KY_convex := convex_singleton _
    KZ_compact := isCompact_singleton
    KY_compact := isCompact_singleton
    Z_sub := fun _ => Set.Subset.refl _
    Y_sub := fun _ => Set.Subset.refl _
    Z_convex := fun _ => convex_singleton _
    Y_convex := fun _ => convex_singleton _
    Z_nonempty := fun _ => Set.singleton_nonempty _
    Y_nonempty := fun _ => Set.singleton_nonempty _
    Z_closed := hclosed _
    Y_closed := hclosed _
    walras := by
      intro p hp x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      apply Finset.sum_le_sum
      intro s _
      have hps : 0 ≤ p s := hp.1 s
      have hle : (![1, 1] : Fin 2 → ℝ) s ≤ (![2, 2] : Fin 2 → ℝ) s := by
        fin_cases s <;> norm_num
      exact mul_le_mul_of_nonneg_left hle hps }
  exact ⟨E, fun _ => rfl, fun _ => rfl, rfl, rfl, E.walras,
    E.equilibrium_exists⟩

/-- NEGATIVE for `equilibrium_exists`, dropping the named field `walras`.
The same constant correspondences with demand and supply swapped,
`Z p = {![2, 2]}` and `Y p = {![1, 1]}`, satisfy every other field
(convex compact bounds, convex non-empty values, closed graphs), but
Walras' law fails at `p = ![1 / 2, 1 / 2]` and no price, demand selection
and supply selection satisfy `x s ≤ y s` in every good. -/
theorem equilibrium_exists_NEGATIVE :
    Convex ℝ ({![2, 2]} : Set (Fin 2 → ℝ)) ∧
    Convex ℝ ({![1, 1]} : Set (Fin 2 → ℝ)) ∧
    IsCompact ({![2, 2]} : Set (Fin 2 → ℝ)) ∧
    IsCompact ({![1, 1]} : Set (Fin 2 → ℝ)) ∧
    (∀ p : Fin 2 → ℝ, (fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) p ⊆ {![2, 2]}) ∧
    (∀ p : Fin 2 → ℝ, (fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) p ⊆ {![1, 1]}) ∧
    (∀ p : Fin 2 → ℝ, Convex ℝ ((fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) p)) ∧
    (∀ p : Fin 2 → ℝ, Convex ℝ ((fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) p)) ∧
    (∀ p : Fin 2 → ℝ, ((fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) p).Nonempty) ∧
    (∀ p : Fin 2 → ℝ, ((fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) p).Nonempty) ∧
    IsClosed {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      pr.2 ∈ (fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) pr.1} ∧
    IsClosed {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      pr.2 ∈ (fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) pr.1} ∧
    ¬ (∀ p ∈ priceSimplex (Fin 2),
        ∀ x ∈ (fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) p,
        ∀ y ∈ (fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) p,
        (∑ s, p s * x s) ≤ (∑ s, p s * y s)) ∧
    ¬ ∃ p ∈ priceSimplex (Fin 2),
        ∃ x ∈ (fun _ => ({![2, 2]} : Set (Fin 2 → ℝ))) p,
        ∃ y ∈ (fun _ => ({![1, 1]} : Set (Fin 2 → ℝ))) p,
        ∀ s, x s ≤ y s := by
  have hclosed : ∀ a : Fin 2 → ℝ,
      IsClosed {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) | pr.2 ∈ ({a} : Set (Fin 2 → ℝ))} := by
    intro a
    have heq : {pr : (Fin 2 → ℝ) × (Fin 2 → ℝ) | pr.2 ∈ ({a} : Set (Fin 2 → ℝ))}
        = Set.univ ×ˢ {a} := by
      ext pr
      simp
    rw [heq]
    exact isClosed_univ.prod isClosed_singleton
  refine ⟨convex_singleton _, convex_singleton _, isCompact_singleton,
    isCompact_singleton, fun _ => Set.Subset.refl _,
    fun _ => Set.Subset.refl _, fun _ => convex_singleton _,
    fun _ => convex_singleton _, fun _ => Set.singleton_nonempty _,
    fun _ => Set.singleton_nonempty _, hclosed _, hclosed _, ?_, ?_⟩
  · intro hwal
    have h := hwal ![1 / 2, 1 / 2]
      ⟨fun s => by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
      ![2, 2] rfl ![1, 1] rfl
    norm_num [Fin.sum_univ_two] at h
  · rintro ⟨p, -, x, hx, y, hy, hle⟩
    rw [Set.mem_singleton_iff] at hx hy
    have h0 := hle 0
    rw [hx, hy] at h0
    norm_num at h0

end CorrProductionEconomy

#print axioms SetValuedGND.setValued_gnd
#print axioms CorrProductionEconomy.net_closed
#print axioms CorrProductionEconomy.equilibrium_exists
#print axioms CorrProductionEconomy.witness_equilibrium_exists
#print axioms CorrProductionEconomy.equilibrium_exists_NEGATIVE
