/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeCapitalTransition

/-!
# Post-wage capital accumulation (Stage 1444) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1444.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `ComputeCapitalTransition.kc_converges`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `unit_exponent_NEGATIVE (NEGATIVE)`: dropping the exponent hypothesis `α < 1` at `α = 1`, with the other hypotheses in force, makes compute capital tend to zero while the headline limit value is one, so the headline conclusion fails.
* `headline_bridge_witness`: concrete values `A = 1`, `α = 1 / 2`, `β = 1 / 2`, `K0 = 1`, one household holding all labour and capital, and constant outflow rate `1 / 2` satisfy every headline hypothesis, and the proof applies `headline_bridge`.

**Supplied:** exactly the hypotheses of `ComputeCapitalTransition.kc_converges`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, its concrete witness
instance, and the NEGATIVE boundary stated above.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `ComputeCapitalTransition.kc_converges`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageCapitalAccumulation

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ComputeCapitalTransition.kc_converges`, used here as the proof;
its hypotheses are supplied, not re-derived in this module. -/
theorem headline_bridge :
    ∀ {ι : Type*} [Fintype ι] {A α β K0 : ℝ},
  0 < A →
    0 < α →
      α < 1 →
        0 < β →
          0 < K0 →
            ∀ (θ lam q Kc0 δstar : ℝ) (δw δr δo : ℕ → ℝ),
              q ≠ 0 →
                Filter.Tendsto (ComputeCapitalTransition.δc δw δr δo) Filter.atTop (nhds δstar) →
                  0 < δstar →
                    δstar ≤ 1 →
                      (∀ (t : ℕ), ComputeCapitalTransition.δc δw δr δo t ≤ 1) →
                        ∀ (h : JointHouseholdSaving.Households ι K0),
                          Filter.Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h) Filter.atTop
                            (nhds (lam * (θ * (1 - α * β) * (A * EndogenousStationaryGE.Ks A α β ^ α)) / q / δstar)) :=
  @ComputeCapitalTransition.kc_converges
#print axioms PostWageCapitalAccumulation.headline_bridge

/-- NEGATIVE (hypothesis drop): the exponent hypothesis `α < 1`
cannot be dropped. At `A = 1`, `α = 1`, `β = 1 / 2`, `K0 = 1`, one
household holding all labour and capital, taste and investment
shares one, unit hardware price, zero initial compute capital and
constant total outflow rate `1 / 2`, every other headline
hypothesis holds and `α < 1` fails. Goods capital is `(1 / 2) ^ t`,
derived investment is `(1 / 2) ^ (t + 1)`, compute capital is
`t * (1 / 2) ^ t` and tends to zero, while the headline limit
value at these parameters is one, so the headline conclusion
fails. -/
theorem unit_exponent_NEGATIVE :
    ∃ h : JointHouseholdSaving.Households (Fin 1) 1,
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ ¬ (1 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
        Filter.Tendsto (ComputeCapitalTransition.δc
            (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))) Filter.atTop (nhds (1 / 2)) ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
        (∀ t : ℕ, ComputeCapitalTransition.δc
            (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ)) t ≤ 1) ∧
        ¬ Filter.Tendsto (ComputeCapitalTransition.Kc 1 1 (1 / 2) 1
            1 1 1 0 (fun _ : ℕ => (1 / 2 : ℝ))
            (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ)) h)
          Filter.atTop (nhds (1 * (1 * (1 - 1 * (1 / 2)) *
            (1 * EndogenousStationaryGE.Ks 1 1 (1 / 2) ^ (1 : ℝ))) /
            1 / (1 / 2))) := by
  refine ⟨⟨fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ => by norm_num, fun _ => by norm_num,
        fun _ => Or.inl (by norm_num), by simp, by simp⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, fun t => by
      norm_num [ComputeCapitalTransition.δc], ?_⟩
  · have heq : ComputeCapitalTransition.δc
        (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
        (fun _ : ℕ => (0 : ℝ)) = fun _ : ℕ => (1 / 2 : ℝ) := by
      funext t
      norm_num [ComputeCapitalTransition.δc]
    rw [heq]
    exact tendsto_const_nhds
  · have hKp : ∀ t : ℕ,
        JointHouseholdSaving.Kp 1 1 (1 / 2) 1 t = (1 / 2 : ℝ) ^ t := by
      intro t
      induction t with
      | zero => simp [JointHouseholdSaving.Kp]
      | succ t ih =>
          rw [JointHouseholdSaving.Kp,
            JointHouseholdSaving.output_one, ih]
          simp [Real.rpow_one, pow_succ]
          ring
    have hYp : ∀ t : ℕ,
        JointHouseholdSaving.Yp 1 1 (1 / 2) 1 t = (1 / 2 : ℝ) ^ t := by
      intro t
      rw [JointHouseholdSaving.Yp, JointHouseholdSaving.output_one,
        hKp t]
      simp [Real.rpow_one]
    have hinv : ∀ t : ℕ, ComputeCapitalTransition.inv 1 1 (1 / 2) 1
        1 1 1 ⟨fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ => by norm_num, fun _ => by norm_num,
        fun _ => Or.inl (by norm_num), by simp, by simp⟩ t = (1 / 2 : ℝ) ^ (t + 1) := by
      intro t
      rw [ComputeCapitalTransition.investment_derived
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        1 1 1 _ t, hYp t]
      norm_num [pow_succ]
      ring
    have hKc : ∀ t : ℕ, ComputeCapitalTransition.Kc 1 1 (1 / 2) 1
        1 1 1 0 (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
        (fun _ : ℕ => (0 : ℝ)) ⟨fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ => by norm_num, fun _ => by norm_num,
        fun _ => Or.inl (by norm_num), by simp, by simp⟩ t =
        (t : ℝ) * (1 / 2 : ℝ) ^ t := by
      intro t
      induction t with
      | zero => simp [ComputeCapitalTransition.Kc]
      | succ t ih =>
          rw [ComputeCapitalTransition.Kc, ih, hinv t]
          norm_num [ComputeCapitalTransition.δc, pow_succ]
          ring
    have hzero : Filter.Tendsto (ComputeCapitalTransition.Kc 1 1
        (1 / 2) 1 1 1 1 0 (fun _ : ℕ => (1 / 2 : ℝ))
        (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ)) ⟨fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ => by norm_num, fun _ => by norm_num,
        fun _ => Or.inl (by norm_num), by simp, by simp⟩)
        Filter.atTop (nhds 0) := by
      have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (r := (1 / 2 : ℝ)) (by norm_num)
      refine hlim.congr (fun t => ?_)
      rw [hKc t]
      simp
    intro hlim
    have hval : (1 : ℝ) * (1 * (1 - 1 * (1 / 2)) *
        (1 * EndogenousStationaryGE.Ks 1 1 (1 / 2) ^ (1 : ℝ))) /
        1 / (1 / 2) = 1 := by
      norm_num [EndogenousStationaryGE.Ks]
    rw [hval] at hlim
    have huniq := tendsto_nhds_unique hlim hzero
    norm_num at huniq
#print axioms PostWageCapitalAccumulation.unit_exponent_NEGATIVE

/-- Non-vacuity witness: concrete values, including an explicit
one-household object, satisfying every headline hypothesis, with
the headline conclusion obtained by applying `headline_bridge`. -/
theorem headline_bridge_witness :
    ∃ h : JointHouseholdSaving.Households (Fin 1) 1,
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
        Filter.Tendsto (ComputeCapitalTransition.δc
            (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))) Filter.atTop (nhds (1 / 2)) ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
        (∀ t : ℕ, ComputeCapitalTransition.δc
            (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ)) t ≤ 1) ∧
        Filter.Tendsto (ComputeCapitalTransition.Kc 1 (1 / 2) (1 / 2)
            1 1 1 1 0 (fun _ : ℕ => (1 / 2 : ℝ))
            (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ)) h)
          Filter.atTop (nhds (1 * (1 * (1 - (1 / 2) * (1 / 2)) *
            (1 * EndogenousStationaryGE.Ks 1 (1 / 2) (1 / 2) ^
              (1 / 2 : ℝ))) / 1 / (1 / 2))) := by
  have hδlim : Filter.Tendsto (ComputeCapitalTransition.δc
      (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
      (fun _ : ℕ => (0 : ℝ))) Filter.atTop (nhds (1 / 2)) := by
    have heq : ComputeCapitalTransition.δc
        (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
        (fun _ : ℕ => (0 : ℝ)) = fun _ : ℕ => (1 / 2 : ℝ) := by
      funext t
      norm_num [ComputeCapitalTransition.δc]
    rw [heq]
    exact tendsto_const_nhds
  have hδle : ∀ t : ℕ, ComputeCapitalTransition.δc
      (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
      (fun _ : ℕ => (0 : ℝ)) t ≤ 1 :=
    fun t => by norm_num [ComputeCapitalTransition.δc]
  exact ⟨⟨fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ => by norm_num, fun _ => by norm_num,
        fun _ => Or.inl (by norm_num), by simp, by simp⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hδlim, by norm_num, by norm_num, hδle,
    headline_bridge (ι := Fin 1) (A := 1) (α := 1 / 2) (β := 1 / 2)
      (K0 := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1 1 1 0 (1 / 2)
      (fun _ : ℕ => (1 / 2 : ℝ)) (fun _ : ℕ => (0 : ℝ))
      (fun _ : ℕ => (0 : ℝ)) (by norm_num) hδlim (by norm_num)
      (by norm_num) hδle _⟩
#print axioms PostWageCapitalAccumulation.headline_bridge_witness

end PostWageCapitalAccumulation
