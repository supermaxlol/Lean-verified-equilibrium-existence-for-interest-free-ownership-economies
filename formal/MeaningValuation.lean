/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Meaning as information, receiver and valuation (Stage 1507)

Roadmap 1467--1516 (Full Formula), Stage 1507: `MeaningValuation`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** stated information, receiver capacity and valuation factors.
**Derived:** the product form, its vanishing conditions, and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a theory of meaning; only the stated product layer is formalised, the relational account remains open. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `meaning_nonneg` is the scalar headline. `meaning_nonneg_receiver_necessary_NEGATIVE` replaces the vanishing-receiver NEGATIVE and drops `h2 : 0 ≤ receiver` only. `witness_concrete` applies the headline. `bridge_witness` applies `meaning_valuation` at the landed witness state. Status remains PARTIAL.
-/


namespace MeaningValuation

noncomputable section

/-- Stated meaning value: information times receiver times valuation. -/
def meaningValue (info receiver valuation : ℝ) : ℝ :=
  info * receiver * valuation

theorem meaning_zero_of_no_receiver (info valuation : ℝ) :
    meaningValue info 0 valuation = 0 := by
  unfold meaningValue
  ring

theorem meaning_nonneg {info receiver valuation : ℝ} (h1 : 0 ≤ info)
    (h2 : 0 ≤ receiver) (h3 : 0 ≤ valuation) :
    0 ≤ meaningValue info receiver valuation := by
  unfold meaningValue
  positivity

/-- NEGATIVE: `h2 : 0 ≤ receiver` is dropped from `meaning_nonneg`.
Information and valuation non-negativity hold; meaning fails. -/
theorem meaning_nonneg_receiver_necessary_NEGATIVE :
    (0:ℝ) ≤ 100 ∧ (0:ℝ) ≤ 5 ∧ ¬ (0:ℝ) ≤ -1 ∧
    ¬ (0:ℝ) ≤ meaningValue 100 (-1) 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num [meaningValue]⟩

theorem meaning_valuation {info receiver valuation : ℝ} (h1 : 0 ≤ info)
    (h2 : 0 ≤ receiver) (h3 : 0 ≤ valuation) {I P J : Type*} (sstate : CanonicalEconomicState.State I P J) :
    (0 ≤ meaningValue info receiver valuation ∧
    meaningValue info 0 valuation = 0) ∧
    (CanonicalEconomicState.capital sstate = sstate.K ∧ CanonicalEconomicState.computeCapacity sstate = sstate.Kc ∧ CanonicalEconomicState.cash sstate = sstate.stocks.cash ∧ CanonicalEconomicState.reserve sstate = sstate.stocks.reserve) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨meaning_nonneg h1 h2 h3, meaning_zero_of_no_receiver info valuation⟩
  ·
    exact ⟨(CanonicalEconomicState.accessors_eq_fields sstate).1, (CanonicalEconomicState.accessors_eq_fields sstate).2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.2.1⟩

/-- Witness: `meaning_nonneg` at stated numbers. -/
theorem witness_concrete :
    (0:ℝ) ≤ meaningValue 2 3 4 ∧ meaningValue 2 3 4 = 24 :=
  ⟨meaning_nonneg (by norm_num) (by norm_num) (by norm_num),
    by norm_num [meaningValue]⟩

/-- Bridge witness: `meaning_valuation` at stated numbers and the
landed witness state. -/
theorem bridge_witness :
    ((0:ℝ) ≤ meaningValue 2 3 4 ∧ meaningValue 2 0 4 = 0) ∧
    (CanonicalEconomicState.capital CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.K ∧
      CanonicalEconomicState.computeCapacity CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.Kc ∧
      CanonicalEconomicState.cash CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.cash ∧
      CanonicalEconomicState.reserve CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.reserve) :=
  meaning_valuation (by norm_num) (by norm_num) (by norm_num) CanonicalEconomicState.witnessState

#print axioms MeaningValuation.meaningValue
#print axioms MeaningValuation.meaning_zero_of_no_receiver
#print axioms MeaningValuation.meaning_nonneg
#print axioms MeaningValuation.meaning_nonneg_receiver_necessary_NEGATIVE
#print axioms MeaningValuation.meaning_valuation
#print axioms MeaningValuation.witness_concrete

#print axioms MeaningValuation.bridge_witness

end

end MeaningValuation
