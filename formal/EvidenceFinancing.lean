/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceMechanism
import GeneralEvidence

/-!

**Status: PARTIAL.**
# Evidence, verification and financing in one equilibrium (Stage 1059)

A funder finances a claim of size `m` against a pool. False claims gain `G`; checks find them
with probability `a` and impose `F`; each check costs `c` per claim financed.

* `financed_honest`: when `G ≤ a F`, the net gain of a false claim, `G - a F`, is not positive.
* `financing_feasible`: the outlay for `n` claims, `n m` in payments plus `n a c` in checks, is
  within the funds when `n (m + a c)` is.

These two are accounting steps; the substance of this stage is in the earlier equilibria it
joins.

Built on earlier stages: Stage 821's `evidence_equilibrium` (`evidence_821`) and Stage 824's
`general_equilibrium` (`general_824`): equilibria with endogenous tests and verification. Stage
855's collusion-proof equilibrium is joined in Stage 1054 (`collusion_proof_855` there); its
module cannot be imported beside Stage 824's, because both define the same lower-level names.

**Status.** PARTIAL for the block goal. The pieces above are proved; one equilibrium in which
evidence quality, audit rates and the financing of the productive economy of Stage 1024 are all
determined together is not.

**Not claimed here.** That witnesses are truthful. Results follow from the evidence system's
assumptions.

**Composition correction.** `collusion_proof_855` is related and NOT used in the proof in this file. Wording above saying this file composes or joins it should be read that way.
-/

namespace EvidenceFinancing

theorem financed_honest {G F a : ℝ} (h : G ≤ a * F) : G - a * F ≤ 0 := by linarith

theorem financing_feasible {n m a c funds : ℝ} (h : n * (m + a * c) ≤ funds) :
    n * m + n * (a * c) ≤ funds := by linarith

/-- Stage 821: the evidence equilibrium. -/
alias evidence_821 := EvidenceMechanism.evidence_equilibrium
/-- Stage 824: the general evidence equilibrium. -/
alias general_824 := GeneralEvidence.general_equilibrium

/-- Composition (fix-brief alias round): `financed_honest` composed with Stage 821's
`evidence_equilibrium` (`evidence_821`), applied in the proof at the same audit rate `a`:
the financed claim's false gain is nonpositive and an equilibrium strictness `σs` exists
with the evidence gain nonpositive. -/
theorem financed_evidence_composition {G F a π d w b B k m : ℝ}
    (h : G ≤ a * F) (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k) :
    ∃ σs, G - a * F ≤ 0 ∧ EvidenceMechanism.s0 a B k ≤ σs ∧ σs ≤ 1 ∧
      ClaimsIncentive.gain (1 - EvidenceMechanism.al a σs) B k ≤ 0 := by
  obtain ⟨h1, h2, h3, -, -⟩ :=
    evidence_821 (π := π) (d := d) (w := w) (b := b) (m := m) ha hB hk
  exact ⟨_, financed_honest h, h1, h2, h3⟩

/-- Witness for `financed_evidence_composition` at `G = 1`, `F = 2`, `a = k = 1`, `B = 0`;
hypotheses checked and the composition applied. -/
theorem financed_evidence_composition_witness :
    (1 : ℝ) ≤ 1 * 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      ∃ σs, (1 : ℝ) - 1 * 2 ≤ 0 ∧ EvidenceMechanism.s0 1 0 1 ≤ σs ∧ σs ≤ 1 ∧
        ClaimsIncentive.gain (1 - EvidenceMechanism.al 1 σs) 0 1 ≤ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact financed_evidence_composition (π := 0) (d := 0) (w := 0) (b := 0) (m := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `financed_evidence_composition`: dropping the named hypothesis `h`
(`G ≤ a * F`) in the same model breaks honesty: at `G = 3`, `F = 2`, `a = 1`,
`3 - 1 * 2 ≤ 0` is false, while `ha`, `hB` and `hk` still hold. -/
theorem financed_evidence_composition_NEGATIVE :
    ¬ ∀ G F a B k : ℝ, 0 < a → 0 ≤ B → 0 < k →
      ∃ σs, G - a * F ≤ 0 ∧ EvidenceMechanism.s0 a B k ≤ σs ∧ σs ≤ 1 ∧
        ClaimsIncentive.gain (1 - EvidenceMechanism.al a σs) B k ≤ 0 := by
  intro h
  obtain ⟨_, h1, -⟩ := h 3 2 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

end EvidenceFinancing

#print axioms EvidenceFinancing.financed_honest
#print axioms EvidenceFinancing.financing_feasible
#print axioms EvidenceFinancing.evidence_821
#print axioms EvidenceFinancing.general_824
#print axioms EvidenceFinancing.financed_evidence_composition
#print axioms EvidenceFinancing.financed_evidence_composition_witness
#print axioms EvidenceFinancing.financed_evidence_composition_NEGATIVE
