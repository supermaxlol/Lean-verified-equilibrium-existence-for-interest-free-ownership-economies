/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ViabilityForever

/-!
# Autonomous economy crisis recovery (Stage 1460) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1460.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `ViabilityForever.recovery_then_forever`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `no_recovery_at_or_below_depreciation_NEGATIVE (NEGATIVE)`: the shocked witness budget satisfies
  the pre-recovery leg through date `2` at the same constant stock, rates and floor, but is not
  viable forever: recovery alone, without the post-recovery viability hypothesis, does not give
  the conclusion.
* `headline_bridge_witness`: `ViabilityForever.witnessBudget` at constant stock `4`, investment
  `1`, wear `1 / 4`, floor `4`, re-entry date `0`, satisfying both headline legs and applying
  `headline_bridge`.

**Supplied:** exactly the hypotheses of `ViabilityForever.recovery_then_forever`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, the NEGATIVE and the witness.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library in the integrated library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `ViabilityForever.recovery_then_forever`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace AutonomousEconomyCrisisRecovery

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ViabilityForever.recovery_then_forever`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ}
  {Clearing : ℕ → Prop} {B : ℝ} {t₀ : ℕ},
  (∀ t ≤ t₀, Clearing t ∧ B ≤ Kc t ∧ 0 ≤ b.cash t ∧ b.reserve t ≤ b.cash t) →
    ViabilityForever.ViableForever (ViabilityForever.shiftBudget b t₀) (fun t => Kc (t + t₀)) (fun t => I (t + t₀))
        (fun t => δw (t + t₀)) (fun t => δr (t + t₀)) (fun t => δo (t + t₀)) (fun t => Clearing (t + t₀)) B →
      ViabilityForever.ViableForever b Kc I δw δr δo Clearing B ∧
        ∀ {S : Type*} [Fintype S] (tech : ComputeTechnologyMarkovShocks.TechShock S)
          (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S) (Kc0 I δbad Kstar : ℝ),
          0 < δbad →
            δbad ≤ 1 →
              (∀ (t : ℕ),
                  δbad ≤ ComputeTechnologyMarkovShocks.δcS tech (h t) ∧
                    ComputeTechnologyMarkovShocks.δcS tech (h t) ≤ 1) →
                (∀ (s : S) (Kc : ℝ), 0 ≤ π s Kc ∧ π s Kc ≤ I) →
                  0 ≤ Kc0 →
                    I / δbad < Kstar →
                      (∀ (t : ℕ),
                          0 ≤ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ∧
                            StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ≤
                              I / δbad + (1 - δbad) ^ t * (Kc0 - I / δbad)) ∧
                        ∃ t, StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t < Kstar :=
  @ViabilityForever.recovery_then_forever
#print axioms AutonomousEconomyCrisisRecovery.headline_bridge

/-- NEGATIVE (same model, hypothesis dropped): the shocked witness
budget, rent zero from date `2`, at the same constant stock `4`,
investment `1`, wear `1 / 4` and floor `4` as the witness. It
satisfies the pre-recovery leg through date `2`, but it is not
viable forever (the shocked leg of
`ViabilityForever.viability_forever_witness`), so recovery through a
date without the post-recovery viability hypothesis does not give
the headline conclusion. -/
theorem no_recovery_at_or_below_depreciation_NEGATIVE :
    (∀ t ≤ 2, (fun _t : ℕ => True) t ∧ (4 : ℝ) ≤
          (fun _t : ℕ => (4 : ℝ)) t ∧
        0 ≤ ViabilityForever.witnessBudgetShocked.cash t ∧
        ViabilityForever.witnessBudgetShocked.reserve t ≤
          ViabilityForever.witnessBudgetShocked.cash t) ∧
      ¬ ViabilityForever.ViableForever
          ViabilityForever.witnessBudgetShocked (fun _t : ℕ => 4)
          (fun _t : ℕ => 1) (fun _t : ℕ => 1 / 4)
          (fun _t : ℕ => 0) (fun _t : ℕ => 0)
          (fun _t : ℕ => True) 4 := by
  constructor
  · intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp [ViabilityForever.witnessBudgetShocked,
        ComputeFirmBudgetPath.Budget.cash,
        ComputeFirmBudgetPath.Budget.reserve,
        ComputeFirmBudgetPath.Budget.net, Finset.sum_range_succ]
    norm_num
  · intro hv
    obtain ⟨T, hT, -⟩ :=
      ViabilityForever.viability_forever_witness.2.2.2
    exact hT (hv (2 + T))
#print axioms AutonomousEconomyCrisisRecovery.no_recovery_at_or_below_depreciation_NEGATIVE

/-- Non-vacuity witness: `ViabilityForever.witnessBudget` at constant
stock `4`, investment `1`, wear `1 / 4`, clearing everywhere and
floor `4`, with re-entry date `0`. The pre-recovery leg holds at
date `0`; the post-recovery leg is the shifted budget, viable
forever by `ViabilityForever.viable_shift` from
`ViabilityForever.viability_forever_witness`; `headline_bridge`
gives the full headline conclusion. -/
theorem headline_bridge_witness :
    (∀ t ≤ 0, (fun _t : ℕ => True) t ∧ (4 : ℝ) ≤
          (fun _t : ℕ => (4 : ℝ)) t ∧
        0 ≤ ViabilityForever.witnessBudget.cash t ∧
        ViabilityForever.witnessBudget.reserve t ≤
          ViabilityForever.witnessBudget.cash t) ∧
      ViabilityForever.ViableForever
          (ViabilityForever.shiftBudget
            ViabilityForever.witnessBudget 0)
          (fun t => (fun _t : ℕ => (4 : ℝ)) (t + 0))
          (fun t => (fun _t : ℕ => (1 : ℝ)) (t + 0))
          (fun t => (fun _t : ℕ => (1 / 4 : ℝ)) (t + 0))
          (fun t => (fun _t : ℕ => (0 : ℝ)) (t + 0))
          (fun t => (fun _t : ℕ => (0 : ℝ)) (t + 0))
          (fun t => (fun _t : ℕ => True) (t + 0)) 4 ∧
        ViabilityForever.ViableForever
            ViabilityForever.witnessBudget (fun _t : ℕ => 4)
            (fun _t : ℕ => 1) (fun _t : ℕ => 1 / 4)
            (fun _t : ℕ => 0) (fun _t : ℕ => 0)
            (fun _t : ℕ => True) 4 ∧
          ∀ {S : Type*} [Fintype S]
            (tech : ComputeTechnologyMarkovShocks.TechShock S)
            (π : StochasticComputeCapitalPolicy.Policy S)
            (h : ℕ → S) (Kc0 I δbad Kstar : ℝ),
            0 < δbad →
              δbad ≤ 1 →
                (∀ t : ℕ,
                    δbad ≤ ComputeTechnologyMarkovShocks.δcS tech (h t) ∧
                      ComputeTechnologyMarkovShocks.δcS tech (h t) ≤ 1) →
                  (∀ (s : S) (Kc : ℝ), 0 ≤ π s Kc ∧ π s Kc ≤ I) →
                    0 ≤ Kc0 →
                      I / δbad < Kstar →
                        (∀ t : ℕ,
                            0 ≤ StochasticComputeCapitalPolicy.pathKc
                                  tech π h Kc0 t ∧
                              StochasticComputeCapitalPolicy.pathKc
                                  tech π h Kc0 t ≤
                                I / δbad +
                                  (1 - δbad) ^ t * (Kc0 - I / δbad)) ∧
                          ∃ t, StochasticComputeCapitalPolicy.pathKc
                              tech π h Kc0 t < Kstar := by
  have hpre : ∀ t ≤ 0, (fun _t : ℕ => True) t ∧ (4 : ℝ) ≤
        (fun _t : ℕ => (4 : ℝ)) t ∧
      0 ≤ ViabilityForever.witnessBudget.cash t ∧
      ViabilityForever.witnessBudget.reserve t ≤
        ViabilityForever.witnessBudget.cash t := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [ViabilityForever.witnessBudget,
      ComputeFirmBudgetPath.Budget.cash,
      ComputeFirmBudgetPath.Budget.reserve]
  have hpost : ViabilityForever.ViableForever
      (ViabilityForever.shiftBudget ViabilityForever.witnessBudget 0)
      (fun t => (fun _t : ℕ => (4 : ℝ)) (t + 0))
      (fun t => (fun _t : ℕ => (1 : ℝ)) (t + 0))
      (fun t => (fun _t : ℕ => (1 / 4 : ℝ)) (t + 0))
      (fun t => (fun _t : ℕ => (0 : ℝ)) (t + 0))
      (fun t => (fun _t : ℕ => (0 : ℝ)) (t + 0))
      (fun t => (fun _t : ℕ => True) (t + 0)) 4 :=
    fun T => ViabilityForever.viable_shift (t₀ := 0) (T := T)
      (by simpa using
        ViabilityForever.viability_forever_witness.1 T)
  exact ⟨hpre, hpost, headline_bridge hpre hpost⟩
#print axioms AutonomousEconomyCrisisRecovery.headline_bridge_witness

end AutonomousEconomyCrisisRecovery
