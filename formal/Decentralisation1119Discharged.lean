/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Mathlib.Analysis.Convex.Deriv
import ConcaveDecentral
import RamseyConcave

/-!
# Decentralisation 1119 discharged (Stage 1685)

Roadmap closure 1667--1696, Milestone 47, Stage 1685:
`Decentralisation1119Discharged`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage
1119 `ConcaveDecentral.planner_is_equilibrium` /
`equilibrium_is_planner` are conditional on a supplied
supergradient sequence; Stage 1634 derived that sequence
only for interior CRRA. This stage derives it for every concave
utility differentiable at interior consumption along the path
(Stage 1680's argument, restated since sibling drafts are not
imported), and composes both Stage 1119 directions at the
constructed sequence `d t = deriv u (cons α A δ k t)`.

**Results.** `decentralisation_derived`: both directions of Stage
1119 with derived, non-negative supergradients, conditional on
Euler growth and transversality for the constructed sequence and
on interiority/differentiability along the path.

**Built on.** Stage 1119 `planner_is_equilibrium` and
`equilibrium_is_planner` composed in proof; Mathlib convex slope
lemmas for the supergradient construction.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology, discount, concave `u`, path `k > 0` | Supplied |
| Interior consumption, differentiability at each date, `0 ≤ deriv u (cons …)` | Supplied; interiority load-bearing (Stage 1681) |
| Supergradient sequence `d t = deriv u (cons …)` and support on `x ≥ 0` | Derived here |
| Euler growth and Ramsey transversality for `d` | Supplied (Stage 1684 derives tuple TVC, a different statement) |
| Household optimality and planner optimality, both directions | Derived (Stage 1119 at constructed `d`) |
| Envelope theorem deriving Euler growth from optimality | Not claimed; open |

**NEGATIVE.** `corner_blocks_discharge_NEGATIVE`: at zero
consumption square-root utility has no finite supergradient, so
the interiority hypothesis cannot be dropped from the discharge.

**Non-vacuity.** `witness_concrete`: linear utility has derived
supergradient `1` at consumption `1`; the path hypotheses of the
headline remain supplied data, not witnessed.

**Status: PARTIAL (COMPOSE).** The supergradient leg of Stage 1119
is discharged for general concave interior-differentiable utility,
not only CRRA. Euler growth, transversality, interiority and
utility convergence remain supplied exactly as tabled; quoting
this as unconditional decentralisation overclaims by those legs.

**Not claimed.** Unconditional decentralisation, Class B
interiority, or Euler growth from planner optimality.
-/

namespace Decentralisation1119Discharged

open Filter Topology

/-- Supergradient construction (Stage 1680 restated): concave,
interior, differentiable implies derivative supports on `x ≥ 0`. -/
theorem supergradient_of_concave {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (hd : DifferentiableAt ℝ u c) :
    ∀ x : ℝ, 0 ≤ x → u x ≤ u c + deriv u c * (x - c) := by
  intro x hx
  have hconv : ConvexOn ℝ (Set.Ici 0) (-u) := hu.neg
  have hderiv : HasDerivAt (-u) (-deriv u c) c := hd.hasDerivAt.neg
  rcases lt_trichotomy x c with h | h | h
  · have hslope := hconv.slope_le_of_hasDerivAt hx hc.le h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hle := (div_le_iff₀ (by linarith : (0 : ℝ) < c - x)).mp hslope
    linarith
  · subst h
    simp
  · have hslope := hconv.le_slope_of_hasDerivAt hc.le hx h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hle := (le_div_iff₀ (by linarith : (0 : ℝ) < x - c)).mp hslope
    linarith

/-- **Headline (COMPOSE, PARTIAL).** Both Stage 1119 directions at
the derived supergradient sequence. -/
theorem decentralisation_derived {α A δ β : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) {k : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hc : ∀ t, 0 < RamseySufficient.cons α A δ k t)
    (hdiff : ∀ t, DifferentiableAt ℝ u
      (RamseySufficient.cons α A δ k t))
    (hdnn : ∀ t, 0 ≤ deriv u (RamseySufficient.cons α A δ k t))
    (heu : ∀ t, deriv u (RamseySufficient.cons α A δ k t)
      = β * ConcaveDecentral.Rp α A δ k (t + 1)
        * deriv u (RamseySufficient.cons α A δ k (t + 1)))
    (htvc : Tendsto (fun T : ℕ => β ^ T
        * deriv u (RamseySufficient.cons α A δ k T) * k (T + 1))
      atTop (𝓝 0))
    {a' : ℕ → ℝ} (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 ≤ RamseyDecentral.hcons
      (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k) a' t)
    {q : ℕ → ℝ} (hq0 : q 0 = k 0) (hq : ∀ t, 0 ≤ q t)
    (hqf : ∀ t, q (t + 1) ≤ RamseyConcave.fK α A δ (q t))
    (U U' U'' : ℝ)
    (hU : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * u (RamseySufficient.cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * u (RamseyDecentral.hcons
          (ConcaveDecentral.Rp α A δ k)
          (ConcaveDecentral.wp α A k) a' t)) atTop (𝓝 U'))
    (hU'' : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        β ^ t * u (RamseySufficient.cons α A δ q t))
      atTop (𝓝 U'')) :
    U' ≤ U ∧ U'' ≤ U ∧
      ∀ t, ∀ x : ℝ, 0 ≤ x →
        u x ≤ u (RamseySufficient.cons α A δ k t)
          + deriv u (RamseySufficient.cons α A δ k t)
            * (x - RamseySufficient.cons α A δ k t) := by
  have hsg : ∀ t, ∀ x : ℝ, 0 ≤ x →
      u x ≤ u (RamseySufficient.cons α A δ k t)
        + deriv u (RamseySufficient.cons α A δ k t)
          * (x - RamseySufficient.cons α A δ k t) :=
    fun t => supergradient_of_concave (hc t) hu (hdiff t)
  obtain ⟨hmain, -⟩ := ConcaveDecentral.planner_is_equilibrium
    (d := fun t => deriv u (RamseySufficient.cons α A δ k t))
    hβ u hk hsg hdnn heu htvc h0 ha' hc' U U' hU hU'
  have hrev := ConcaveDecentral.equilibrium_is_planner
    (d := fun t => deriv u (RamseySufficient.cons α A δ k t))
    hα hα1 hA hβ u hk hsg hdnn heu htvc hq0 hq hqf U U'' hU hU''
  exact ⟨hmain, hrev, hsg⟩

/-- **NEGATIVE.** Interiority cannot be dropped: no finite
supergradient for square-root utility at zero consumption. -/
theorem corner_blocks_discharge_NEGATIVE :
    ¬ ∃ d : ℝ, 0 ≤ d ∧ ∀ x : ℝ, 0 ≤ x →
        Real.sqrt x ≤ Real.sqrt 0 + d * (x - 0) := by
  rintro ⟨d, hd, h⟩
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hpos : (0 : ℝ) < 1 / (d + 1) := div_pos one_pos hd1
  have hx := h ((1 / (d + 1)) ^ 2) (sq_nonneg _)
  rw [Real.sqrt_sq hpos.le, Real.sqrt_zero, sub_zero, zero_add] at hx
  have hfrac : d / (d + 1) < 1 := (div_lt_one hd1).mpr (by linarith)
  have hlt : d * ((1 / (d + 1)) ^ 2) < 1 / (d + 1) := by
    have heq : d * ((1 / (d + 1)) ^ 2)
        = (d / (d + 1)) * (1 / (d + 1)) := by
      field_simp [hd1.ne']
    rw [heq]
    calc (d / (d + 1)) * (1 / (d + 1))
        < 1 * (1 / (d + 1)) := mul_lt_mul_of_pos_right hfrac hpos
      _ = 1 / (d + 1) := one_mul _
  linarith

/-- **Non-vacuity witness.** Linear utility: derived supergradient
supports at consumption `1`. -/
theorem witness_concrete :
    ∀ x : ℝ, 0 ≤ x →
      x ≤ 1 + deriv (fun y : ℝ => y) 1 * (x - 1) := by
  have hu : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    linarith [hab]
  exact supergradient_of_concave one_pos hu differentiableAt_id


/-- **Strict witness.** The headline applied at `α = δ = β = 1 / 2`,
`A = 1`, zero utility, constant capital `1`, constant
alternative and planner paths `1`, and values `U = U' = U'' = 0`.
Consumption on the constant path is `1 / 2`. Every hypothesis
is discharged at these values in the proof. -/
theorem headline_witness :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      ∀ t, ∀ x : ℝ, 0 ≤ x →
        (fun _ : ℝ => (0 : ℝ)) x
          ≤ (fun _ : ℝ => (0 : ℝ))
              (RamseySufficient.cons (1 / 2) 1 (1 / 2)
                (fun _ => (1 : ℝ)) t)
            + deriv (fun _ : ℝ => (0 : ℝ))
                (RamseySufficient.cons (1 / 2) 1 (1 / 2)
                  (fun _ => (1 : ℝ)) t)
              * (x - RamseySufficient.cons (1 / 2) 1 (1 / 2)
                  (fun _ => (1 : ℝ)) t) := by
  have hcons : ∀ t, RamseySufficient.cons (1 / 2) 1 (1 / 2)
      (fun _ => (1 : ℝ)) t = 1 / 2 := by
    intro t
    norm_num [RamseySufficient.cons, RamseyConcave.fK]
  have hhcons : ∀ t, 0 ≤ RamseyDecentral.hcons
      (ConcaveDecentral.Rp (1 / 2) 1 (1 / 2) (fun _ => (1 : ℝ)))
      (ConcaveDecentral.wp (1 / 2) 1 (fun _ => (1 : ℝ)))
      (fun _ => (1 : ℝ)) t := by
    intro t
    have h := RamseyDecentral.budget_resources (1 / 2) 1 (1 / 2)
      1 one_pos
    unfold RamseyDecentral.hcons ConcaveDecentral.Rp
      ConcaveDecentral.wp
    norm_num [RamseyConcave.fK] at h ⊢
    linarith [h]
  exact decentralisation_derived (α := 1 / 2) (A := 1)
    (δ := 1 / 2) (β := 1 / 2) (u := fun _ : ℝ => (0 : ℝ))
    (by norm_num) (by norm_num) one_pos (by norm_num)
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by simp⟩
    (k := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (fun t => by rw [hcons t]; norm_num)
    (fun _ => differentiableAt_const 0)
    (fun _ => by simp)
    (fun _ => by simp)
    (by simp)
    (a' := fun _ => (1 : ℝ)) rfl (fun _ => by norm_num) hhcons
    (q := fun _ => (1 : ℝ)) rfl (fun _ => by norm_num)
    (fun _ => by norm_num [RamseyConcave.fK])
    0 0 0 (by simp) (by simp) (by simp)

/-- **Strict NEGATIVE: `hU'` dropped.** Same concrete model, but
with the alternative value restamped to `U' = 1`. The discounted
utility sums are still `0`, so the convergence hypothesis for
`U' = 1` is false and the headline leg `U' ≤ U` is `1 ≤ 0`,
also false. -/
theorem alternative_value_drop_NEGATIVE :
    (Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
        (1 / 2 : ℝ) ^ t * (fun _ : ℝ => (0 : ℝ))
          (RamseySufficient.cons (1 / 2) 1 (1 / 2)
            (fun _ => (1 : ℝ)) t)) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
          (1 / 2 : ℝ) ^ t * (fun _ : ℝ => (0 : ℝ))
            (RamseyDecentral.hcons
              (ConcaveDecentral.Rp (1 / 2) 1 (1 / 2)
                (fun _ => (1 : ℝ)))
              (ConcaveDecentral.wp (1 / 2) 1 (fun _ => (1 : ℝ)))
              (fun _ => (1 : ℝ)) t)) atTop (𝓝 1) ∧
      ¬ (1 : ℝ) ≤ 0 := by
  refine ⟨by simp, ?_, by norm_num⟩
  have h0 : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n,
      (1 / 2 : ℝ) ^ t * (fun _ : ℝ => (0 : ℝ))
        (RamseyDecentral.hcons
          (ConcaveDecentral.Rp (1 / 2) 1 (1 / 2)
            (fun _ => (1 : ℝ)))
          (ConcaveDecentral.wp (1 / 2) 1 (fun _ => (1 : ℝ)))
          (fun _ => (1 : ℝ)) t)) atTop (𝓝 0) := by simp
  intro h1
  have := tendsto_nhds_unique h0 h1
  norm_num at this

end Decentralisation1119Discharged

#print axioms Decentralisation1119Discharged.supergradient_of_concave
#print axioms Decentralisation1119Discharged.decentralisation_derived
#print axioms
  Decentralisation1119Discharged.corner_blocks_discharge_NEGATIVE
#print axioms Decentralisation1119Discharged.witness_concrete

#print axioms Decentralisation1119Discharged.headline_witness
#print axioms Decentralisation1119Discharged.alternative_value_drop_NEGATIVE
