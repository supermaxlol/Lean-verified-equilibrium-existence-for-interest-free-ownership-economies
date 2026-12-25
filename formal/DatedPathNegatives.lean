/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DatedJointExistence
import MarkovGovernance

/-!
# What each condition of the dated path is for

Stages 1786 to 1789 give one dated path and four headlines on it. Each has a boundary
in bare numbers and says that a counterexample on the same model is missing. Stage 1798
has nine such numbers. Stage 1665 asks for one on its package. This file gives them,
for five of the nine readings of Stage 1798.
Each one changes one given of the witness economy of the dated path, `witnessPar`, and
shows that the headline fails there.

## Results, all NEGATIVE

- `no_patience_NEGATIVE` (Stage 1786): with patience at zero no equilibrium path exists.
  Nobody saves, and capital is gone at the next date.
- `no_capital_part_NEGATIVE` (Stage 1787): with capital's part of output at zero claims
  pay nothing, next shares cannot be worked out, and no path exists.
- `shares_two_NEGATIVE` (Stage 1788): with first shares that add up to two no path exists,
  so ballots weighed by shares add up to one only through that condition.
- `no_start_NEGATIVE` (Stage 1789): without capital at the start no path exists.
- `wrong_legs_NEGATIVE` (Stage 1798): on the witness path itself, five false readings
  fail: payouts as large as output, no wear, saving at patience, a floor that one
  holder leaves room for, and capital that stays.
- `package_NEGATIVE` (Stage 1665): the package without patience below one in its votes.
  Its leg on votes with no last date fails, at three voters and three rules.

## Limits

- These say which conditions are needed. They do not raise the older headlines, whose
  model has output in a straight line in capital. The complete core replaces it.
-/

namespace DatedPathNegatives

open Finset DatedJointExistence

/-- **NEGATIVE: patience above zero is needed (PROVED).** -/
theorem no_patience_NEGATIVE :
    ¬ ∃ z, JointEquilibrium { witnessPar with β := fun _ => 0 } z := by
  rintro ⟨z, h1, h2, -, h4, h5⟩
  have hs := (h1 0).2.2.2.2.2.1
  have hK := h2 0
  have h0 := (h1 (0 + 1)).1
  rw [hK, hs, h4, h5] at h0
  norm_num [witnessPar, sOf, aggPatience] at h0

/-- **NEGATIVE: capital must have a part of output (PROVED).** With no part, claims pay
nothing, so there is no value from which next shares can be worked out, and no path
exists. -/
theorem no_capital_part_NEGATIVE : ¬ ∃ z, JointEquilibrium { witnessPar with α := 0 } z := by
  rintro ⟨z, h1, -, h3, -, -⟩
  have h := (h1 (0 + 1)).2.1 0
  rw [h3 0] at h
  simp [successorShares, CanonicalJointTuple.postIssuanceShares, dividendPool] at h

/-- **NEGATIVE: first shares must add up to one (PROVED).** -/
theorem shares_two_NEGATIVE : ¬ ∃ z, JointEquilibrium { witnessPar with x0 := fun _ => 2 } z := by
  rintro ⟨z, h1, -, -, -, h5⟩
  have := (h1 0).2.2.1
  rw [h5] at this
  norm_num at this

/-- **NEGATIVE: there must be capital at the start (PROVED).** -/
theorem no_start_NEGATIVE : ¬ ∃ z, JointEquilibrium { witnessPar with K0 := 0 } z := by
  rintro ⟨z, h1, -, -, h4, -⟩
  have := (h1 0).1
  rw [h4] at this
  norm_num at this

/-- **NEGATIVE: false readings on the path itself (PROVED).** Take any equilibrium path of
the witness economy. At date 0 the payout is not output. Next capital is not what it
would be without wear, nor the same as before. The part saved is not patience. And
the one holder has all claims, so no floor of an eighth for others holds. -/
theorem wrong_legs_NEGATIVE : ∀ z, JointEquilibrium witnessPar z →
    (z 0).ph ≠ witnessPar.A * (z 0).K ∧
    (z 1).K ≠ (z 0).K + (z 0).s * (witnessPar.A * (z 0).K) ∧ (z 1).K ≠ (z 0).K ∧
    (z 0).kappa 0 ≠ witnessPar.β 0 ∧ ¬ (z 0).x 0 ≤ 1 - (z 0).floor := by
  rintro z ⟨h1, h2, -, h4, h5⟩
  have h := h1 0
  have e1 : (z 0).ph = 1 := by
    rw [h.2.2.2.2.2.2.2.2.2.1, h4]; norm_num [dividendPool, witnessPar]
  have e2 : (z 0).s = 1 / 8 := by
    rw [h.2.2.2.2.2.1, h4, h5]; norm_num [sOf, aggPatience, witnessPar]
  have e3 : (z 0).kappa 0 = 1 / 3 := by
    rw [h.2.2.2.2.1]; norm_num [focKappa, witnessPar]
  have e4 : (z 0).x 0 = 1 := by rw [h5]; rfl
  have e5 : (z 0).floor = 1 / 8 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have e6 : (z 1).K = 3 / 4 := by
    have := h2 0
    rw [e2, h4] at this
    rw [this]; norm_num [witnessPar]
  have e0 : (z 0).K = 1 := h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e0]; norm_num [witnessPar]
  · rw [e6, e0, e2]; norm_num [witnessPar]
  · rw [e6, e0]; norm_num
  · rw [e3]; norm_num [witnessPar]
  · rw [e4, e5]; norm_num

/-- The witness economy has a path, so the statements above are about something. -/
theorem path_exists : ∃ z, JointEquilibrium witnessPar z := witness_concrete.imp fun _ h => h.1

/-- **NEGATIVE: the package of Stage 1665 without patience below one (PROVED).** One leg of
it is a consistent way to vote with no last date. At patience one it fails, for three
voters with equal votes, a quota of one half and bounded payoffs. All other conditions
of that leg hold. -/
theorem package_NEGATIVE :
    ¬ Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium
      ((fun _ _ => (1 : ℝ) / 3) : Fin 3 → Fin 3 → ℝ) ((fun _ => (1 : ℝ) / 2) : Fin 3 → ℝ)
      MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG 1) ∧
    Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium
      ((fun _ _ => (1 : ℝ) / 3) : Fin 3 → Fin 3 → ℝ) ((fun _ => (1 : ℝ) / 2) : Fin 3 → ℝ)
      MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG (1 / 2)) := by
  obtain ⟨h1, h2, -, -, -, h3, h⟩ := MarkovGovernance.mixed_stationary_equilibrium_beta_one_NEGATIVE
  exact ⟨h, MarkovGovernance.mixed_stationary_equilibrium_exists h1 h2 (by norm_num)
    (by norm_num) 2 (by norm_num) h3⟩

end DatedPathNegatives

#print axioms DatedPathNegatives.no_patience_NEGATIVE
#print axioms DatedPathNegatives.no_capital_part_NEGATIVE
#print axioms DatedPathNegatives.shares_two_NEGATIVE
#print axioms DatedPathNegatives.no_start_NEGATIVE
#print axioms DatedPathNegatives.wrong_legs_NEGATIVE
#print axioms DatedPathNegatives.path_exists
#print axioms DatedPathNegatives.package_NEGATIVE
