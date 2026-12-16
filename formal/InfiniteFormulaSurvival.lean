/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Infinite-horizon survival (Stage 1503)

Roadmap 1467--1516 (Full Formula), Stage 1503: `InfiniteFormulaSurvival`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
mentioned in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires `bridge_headline` to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The landed leg is used in the bridge headline, not re-derived.

**Supplied:** the initial buffer and the stated geometric decay factor one half.
**Derived:** positivity at every horizon, the uniform bound, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim infinite survival of any real system; positivity of a decaying stated buffer is not a survival guarantee. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `halvingBuffer_pos_le` is the scalar headline. `halving_buffer_pos_necessary_NEGATIVE` replaces the off-model floor NEGATIVE and drops `hb : 0 < b` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel characterisation at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace InfiniteFormulaSurvival

noncomputable section

/-- Stated buffer at horizon `n` under halving. -/
def halvingBuffer (b : ℝ) (n : ℕ) : ℝ := b * (1 / 2) ^ n

/-- Scalar headline: a positive halving buffer stays positive and
below its initial value at every horizon. -/
theorem halvingBuffer_pos_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < halvingBuffer b n ∧ halvingBuffer b n ≤ b := by
  unfold halvingBuffer
  constructor
  · positivity
  · have hpow : (1 / 2 : ℝ) ^ n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith

/-- NEGATIVE: `hb : 0 < b` is dropped from `halvingBuffer_pos_le`.
The horizon is stated; the headline conjunction fails. -/
theorem halving_buffer_pos_necessary_NEGATIVE :
    ¬ (0:ℝ) < -8 ∧
    ¬ (0 < halvingBuffer (-8) 3 ∧ halvingBuffer (-8) 3 ≤ -8) := by
  refine ⟨by norm_num, ?_⟩
  intro h
  norm_num [halvingBuffer] at h

/-- Witness: `halvingBuffer_pos_le` at stated numbers. -/
theorem witness_concrete :
    0 < halvingBuffer 8 3 ∧ halvingBuffer 8 3 ≤ 8 :=
  halvingBuffer_pos_le (by norm_num) 3

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (s0 : ESCBookBudgetDynamics.EndogenousState I P J) :
    s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b ↔ ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J) (sel : ℕ → EndogenousDateConsistency.DerivedSelection J), state 0 = s0 ∧ ∀ t : ℕ, state t ∈ InvariantDomainAndTruncation.InvariantStates (P := P) par menu b ∧ EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧ EndogenousFiniteHorizonExistence.Step' par (sel t) (state t) (state (t + 1)) :=
  WholeDomainSuccessorClosure.mem_kernel_iff_path par menu b s0

/-- Bridge witness: `bridge_headline` at the landed stationary witness economy
and witness state. Kernel membership is OPEN. -/
theorem bridge_witness :
    EndogenousDateConsistency.witnessState ∈
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ↔
      ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1)) (sel : ℕ → EndogenousDateConsistency.DerivedSelection
            (Fin 1)),
        state 0 = EndogenousDateConsistency.witnessState ∧
        ∀ t : ℕ, state t ∈
            InvariantDomainAndTruncation.InvariantStates (P := Unit)
              EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ∧
          EndogenousDateConsistency.DerivedRegime EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessBounds
            (state t) (sel t) ∧
          EndogenousFiniteHorizonExistence.Step' EndogenousFiniteHorizonExistence.stationaryParams (sel t)
            (state t) (state (t + 1)) :=
  bridge_headline (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds
    EndogenousDateConsistency.witnessState

#print axioms InfiniteFormulaSurvival.halvingBuffer
#print axioms InfiniteFormulaSurvival.halving_buffer_pos_necessary_NEGATIVE
#print axioms InfiniteFormulaSurvival.witness_concrete
#print axioms InfiniteFormulaSurvival.bridge_headline

#print axioms InfiniteFormulaSurvival.halvingBuffer_pos_le
#print axioms InfiniteFormulaSurvival.bridge_witness

end

end InfiniteFormulaSurvival
