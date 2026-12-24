/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MarkovShocks
import KnifeDichotomy
import BirkhoffNonErgodic
import ErgodicShares

/-!
# Stochastic stability and its failure boundaries (Stage 1049)

**Status: PROVED.**

Where the stochastic results stop holding.

* `ratio_vanishes`: with no contributions, a holder whose return factor `g k` is below another's
  `g h` sees its holding ratio `x k / x h` fall to zero.
* `flip_boundary` (NEGATIVE): the two-state law with `p = q = 1` never converges (Stage 1041).
* `knife_edge_1049` (Stage 630's `dichotomy`): a zero-mean random walk returns near its start
  infinitely often almost surely, and only then. Equal long-run returns are a knife edge.
* `nonergodic_1049` (Stage 625's `shares_nonergodic`): without ergodicity, long-run shares depend
  on the path, and each outcome can have positive probability.
* `ergodic_takeover_1049` (Stage 638's `share_one_ae`): without contributions, the type with the
  largest long-run log return takes everything almost surely.

**Status.** PROVED for the statements above. They mark the boundary: stability results need
contributions (the floor of Stages 607 and 1013), ergodicity and a chain that does not flip.

**Not claimed here.** Stability for general dynamic stochastic economies with production. Global
stability is not assumed anywhere.
-/

namespace StochasticBoundaries

theorem ratio_vanishes {gk gh xk xh : ℝ} (hk : 0 ≤ gk) (hlt : gk < gh) :
    Filter.Tendsto (fun n : ℕ => (gk ^ n * xk) / (gh ^ n * xh)) Filter.atTop
      (nhds 0) := by
  have hgh : 0 < gh := lt_of_le_of_lt hk hlt
  have hr : |gk / gh| < 1 := by
    rw [abs_of_nonneg (div_nonneg hk hgh.le), div_lt_one hgh]; exact hlt
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (xk / xh)
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  rw [div_pow]
  rcases eq_or_ne xh 0 with hx | hx
  · simp [hx]
  · field_simp

theorem flip_boundary {x : ℝ} (hx : x ≠ 1 / 2) :
    ¬ ∃ L, Filter.Tendsto (fun n => (MarkovShocks.step 1 1)^[n] x) Filter.atTop (nhds L) :=
  MarkovShocks.no_convergence_flip hx

/-- Stage 630: the knife-edge dichotomy. -/
alias knife_edge_1049 := KnifeDichotomy.dichotomy
/-- Stage 625: non-ergodic returns, path-dependent shares. -/
alias nonergodic_1049 := BirkhoffNonErgodic.shares_nonergodic
/-- Stage 638: ergodic returns without contributions, one type takes all. -/
alias ergodic_takeover_1049 := ErgodicShares.share_one_ae

/-- Composition (fix-brief alias round, PARTIAL integration): `ratio_vanishes`
composed with Stage 638's `share_one_ae` (`ergodic_takeover_1049`), applied in
the proof, not merely cited. `knife_edge_1049` and `nonergodic_1049` remain
aliases not used in proofs; stability for general dynamic stochastic economies
with production remains OPEN. -/
theorem ratio_ergodic_composition {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]
    [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
    {ν : MeasureTheory.Measure (ℕ → Sx)} [MeasureTheory.IsProbabilityMeasure ν]
    (hν : Ergodic ErgodicShares.shift ν) {g : Hh → Sx → ℝ}
    (hg : ∀ h s, 0 < g h s) {h : Hh}
    (hgap : ∀ k, k ≠ h → ∫ y, Real.log (g k (y 0)) ∂ν <
      ∫ y, Real.log (g h (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t h, 0 < x y t h)
    (hstep : ∀ y t k, x y (t + 1) h / x y (t + 1) k =
      x y t h / x y t k * (g h (y t) / g k (y t)))
    {gk gh xk xh : ℝ} (hk : 0 ≤ gk) (hlt : gk < gh) :
    (∀ᵐ y ∂ν, Filter.Tendsto (fun n => x y n h / ∑ k, x y n k) Filter.atTop
        (nhds 1)) ∧
      Filter.Tendsto (fun n : ℕ => (gk ^ n * xk) / (gh ^ n * xh)) Filter.atTop
        (nhds 0) :=
  ⟨ergodic_takeover_1049 hν hg hgap hx hstep, ratio_vanishes hk hlt⟩

/-- Witness for `ratio_ergodic_composition`: two types, one state, Dirac law on
the constant path (ergodic, since the shift fixes it), returns `2` for type `0`
and `1` for type `1`, holdings `2 ^ t` and `1`; locally `gk = xk = xh = 1`,
`gh = 2`. Hypotheses checked and the composition applied. -/
theorem ratio_ergodic_composition_witness :
    Ergodic ErgodicShares.shift
        (MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))) ∧
      (∀ (h : Fin 2) (s : Fin 1), 0 < (fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) h s) ∧
      (∀ k : Fin 2, k ≠ 0 →
        ∫ y, Real.log ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) k (y 0))
            ∂(MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))) <
          ∫ y, Real.log ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) 0 (y 0))
            ∂(MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1)))) ∧
      (∀ (y : ℕ → Fin 1) (t : ℕ) (h : Fin 2),
        0 < (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t h) ∧
      (∀ (y : ℕ → Fin 1) (t : ℕ) (k : Fin 2),
        (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y (t + 1) 0 /
            (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y (t + 1) k =
          (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t 0 /
              (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t k *
            ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) 0 (y t) /
              (fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) k (y t))) ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧
      (∀ᵐ y ∂(MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))),
        Filter.Tendsto
          (fun n => (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y n 0 /
            ∑ k : Fin 2, (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y n k)
          Filter.atTop (nhds 1)) ∧
      Filter.Tendsto (fun n : ℕ => ((1 : ℝ) ^ n * 1) / (2 ^ n * 1)) Filter.atTop
        (nhds 0) := by
  have hmeas : Measurable (ErgodicShares.shift (Sx := Fin 1)) := by
    unfold ErgodicShares.shift
    exact Measurable.of_eval
      (f := fun y : ℕ → Fin 1 => fun i : ℕ => y (i + 1))
      fun i => measurable_pi_apply (i + 1)
  have herg : Ergodic ErgodicShares.shift
      (MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))) := by
    refine ⟨⟨hmeas, ?_⟩, ⟨fun {s} _ _ => ?_⟩⟩
    · exact MeasureTheory.Measure.map_dirac' hmeas
        (fun _ : ℕ => (0 : Fin 1))
    · rw [Filter.eventuallyEmptyOrUniv_iff]
      by_cases ha : (fun _ : ℕ => (0 : Fin 1)) ∈ s
      · exact Or.inl (by rwa [MeasureTheory.ae_dirac_eq])
      · exact Or.inr (by rwa [MeasureTheory.ae_dirac_eq])
  have hg : ∀ (h : Fin 2) (s : Fin 1), 0 < (fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) h s := by
    intro h s; fin_cases h <;> norm_num
  have hgap : ∀ k : Fin 2, k ≠ 0 →
      ∫ y, Real.log ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) k (y 0))
          ∂(MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))) <
        ∫ y, Real.log ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) 0 (y 0))
          ∂(MeasureTheory.Measure.dirac (fun _ : ℕ => (0 : Fin 1))) := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hx : ∀ (y : ℕ → Fin 1) (t : ℕ) (h : Fin 2),
      0 < (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t h := by
    intro y t h
    by_cases hh : h = 0
    · simp only [hh, ite_true]
      exact pow_pos (by norm_num) t
    · simp only [hh, ite_false]
      norm_num
  have hstep : ∀ (y : ℕ → Fin 1) (t : ℕ) (k : Fin 2),
      (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y (t + 1) 0 /
          (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y (t + 1) k =
        (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t 0 /
            (fun (_ : ℕ → Fin 1) (t : ℕ) (k : Fin 2) => if k = 0 then (2 : ℝ) ^ t else 1) y t k *
          ((fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) 0 (y t) /
            (fun (k : Fin 2) (_ : Fin 1) => if k = 0 then (2 : ℝ) else 1) k (y t)) := by
    intro y t k
    fin_cases k <;> simp [pow_succ]
  exact ⟨herg, hg, hgap, hx, hstep, by norm_num, by norm_num,
    ratio_ergodic_composition herg hg hgap hx hstep (by norm_num) (by norm_num)⟩

/-- NEGATIVE for `ratio_ergodic_composition`: dropping the named hypothesis
`hlt` (`gk < gh`) in `ratio_vanishes`, same model with `gk = gh = xk = xh = 1`:
the ratio is constantly `1` and does not vanish. -/
theorem ratio_ergodic_composition_NEGATIVE :
    ¬ Filter.Tendsto (fun n : ℕ => ((1 : ℝ) ^ n * 1) / (1 ^ n * 1)) Filter.atTop
      (nhds 0) := by
  intro hlim
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) :=
    hlim.congr fun n => by simp
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

end StochasticBoundaries

#print axioms StochasticBoundaries.ratio_vanishes
#print axioms StochasticBoundaries.flip_boundary
#print axioms StochasticBoundaries.knife_edge_1049
#print axioms StochasticBoundaries.nonergodic_1049
#print axioms StochasticBoundaries.ergodic_takeover_1049
#print axioms StochasticBoundaries.ratio_ergodic_composition
#print axioms StochasticBoundaries.ratio_ergodic_composition_witness
#print axioms StochasticBoundaries.ratio_ergodic_composition_NEGATIVE
