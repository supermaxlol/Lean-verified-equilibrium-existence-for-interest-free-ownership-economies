/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceInterface
import EvidenceMechanism

/-!
# The information and evidence economy (Stage 1050)

The world is in a true state or a false one. A test reports on it with a false-positive rate
`α` and a false-negative rate `β`. The prior probability of the true state is `p`.

* `accuracy`: the test is right with probability `p (1 - β) + (1 - p) (1 - α)`.
* `accuracy_mono_alpha`, `accuracy_mono_beta`: lowering either error rate never lowers accuracy.
* `perfect_test`: with no errors the test is always right.
* `uninformative` (NEGATIVE): when `α + β = 1`, a positive report is as likely in either state,
  so the report carries no information about the state.

Built on earlier stages: Stage 532's `reads_only_reports` (`reads_only_reports_532`): decisions
depend on reports, not on the world. Stage 821's `evidence_equilibrium`
(`evidence_equilibrium_821`): an equilibrium with endogenous test design and verification.

**Not claimed here.** That reporters are truthful. Every result follows from the stated error
rates.
-/

namespace EvidenceEconomy

/-- Probability that the test is right. -/
def accuracy (p α β : ℝ) : ℝ := p * (1 - β) + (1 - p) * (1 - α)

theorem accuracy_mono_alpha {p α α' β : ℝ} (hp : p ≤ 1) (h : α' ≤ α) :
    accuracy p α β ≤ accuracy p α' β := by
  unfold accuracy; nlinarith

theorem accuracy_mono_beta {p α β β' : ℝ} (hp : 0 ≤ p) (h : β' ≤ β) :
    accuracy p α β ≤ accuracy p α β' := by
  unfold accuracy; nlinarith

theorem perfect_test (p : ℝ) : accuracy p 0 0 = 1 := by unfold accuracy; ring

/-- **A test with `α + β = 1` is uninformative (NEGATIVE).** The chance of a positive report is
`1 - β` in the true state and `α` in the false state, and these are equal. -/
theorem uninformative {α β : ℝ} (h : α + β = 1) : 1 - β = α := by linarith

/-- Stage 532: decisions read reports, not the world. -/
alias reads_only_reports_532 := EvidenceInterface.reads_only_reports
/-- Stage 821: equilibrium with endogenous evidence. -/
alias evidence_equilibrium_821 := EvidenceMechanism.evidence_equilibrium

/-- Composition (fix-brief alias round): `accuracy_mono_alpha` composed with Stage 821's
`evidence_equilibrium` (`evidence_equilibrium_821`), applied in the proof: the equilibrium
strictness `σs` exists with the false-claim gain nonpositive, and lowering the false-positive
rate does not lower accuracy. -/
theorem accuracy_equilibrium_composition
    {p α α' β π d w a b B k m : ℝ} (hp : p ≤ 1) (hα : α' ≤ α)
    (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k) :
    ∃ σs, accuracy p α β ≤ accuracy p α' β ∧ EvidenceMechanism.s0 a B k ≤ σs ∧ σs ≤ 1 ∧
      ClaimsIncentive.gain (1 - EvidenceMechanism.al a σs) B k ≤ 0 := by
  obtain ⟨h1, h2, h3, -, -⟩ :=
    evidence_equilibrium_821 (π := π) (d := d) (w := w) (b := b) (m := m) ha hB hk
  exact ⟨_, accuracy_mono_alpha hp hα, h1, h2, h3⟩

/-- Witness for `accuracy_equilibrium_composition` at `p = 1/2`, `α = 1/4`, `α' = 0`,
`β = 1/4`, `a = k = 1`, `B = 0`; hypotheses checked and the composition applied. -/
theorem accuracy_equilibrium_composition_witness :
    (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      ∃ σs, accuracy (1 / 2) (1 / 4) (1 / 4) ≤ accuracy (1 / 2) 0 (1 / 4) ∧
        EvidenceMechanism.s0 1 0 1 ≤ σs ∧ σs ≤ 1 ∧
        ClaimsIncentive.gain (1 - EvidenceMechanism.al 1 σs) 0 1 ≤ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact accuracy_equilibrium_composition (π := 0) (d := 0) (w := 0) (b := 0) (m := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `accuracy_mono_alpha`: dropping the named hypothesis `hp` (`p ≤ 1`) in the
same model breaks monotonicity: at `p = 2`, `α = 1`, `α' = 0`, `β = 0`, accuracy falls from
`2` to `1`, while `hα` still holds. -/
theorem accuracy_mono_alpha_NEGATIVE :
    (0 : ℝ) ≤ 1 ∧ ¬ accuracy 2 1 0 ≤ accuracy 2 0 0 := by
  norm_num [accuracy]

/-- NEGATIVE for the stage composition `accuracy_equilibrium_composition`: dropping its named
hypothesis `hp` (`p ≤ 1`), with `hα`, `ha`, `hB` and `hk` still holding, the composed
conclusion fails for every equilibrium strictness `σs`. At `p = 2`, `α = 1`, `α' = 0`,
`β = 0`, `a = k = 1`, `B = 0`, the accuracy leg fails (accuracy falls from `2` to `1`). -/
theorem accuracy_equilibrium_composition_NEGATIVE_dropping_hp :
    ¬ (2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      ¬ ∃ σs, accuracy 2 1 0 ≤ accuracy 2 0 0 ∧
        EvidenceMechanism.s0 1 0 1 ≤ σs ∧ σs ≤ 1 ∧
        ClaimsIncentive.gain (1 - EvidenceMechanism.al 1 σs) 0 1 ≤ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨-, h, -⟩
  norm_num [accuracy] at h

end EvidenceEconomy

#print axioms EvidenceEconomy.accuracy_mono_alpha
#print axioms EvidenceEconomy.accuracy_mono_beta
#print axioms EvidenceEconomy.perfect_test
#print axioms EvidenceEconomy.uninformative
#print axioms EvidenceEconomy.reads_only_reports_532
#print axioms EvidenceEconomy.evidence_equilibrium_821
#print axioms EvidenceEconomy.accuracy_equilibrium_composition
#print axioms EvidenceEconomy.accuracy_equilibrium_composition_witness
#print axioms EvidenceEconomy.accuracy_mono_alpha_NEGATIVE
#print axioms EvidenceEconomy.accuracy_equilibrium_composition_NEGATIVE_dropping_hp
