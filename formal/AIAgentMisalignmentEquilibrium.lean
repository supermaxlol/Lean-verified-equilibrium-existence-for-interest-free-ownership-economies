/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CaptureConcentration

/-!
# AI agent misalignment equilibrium (Stage 1765)

Integrated in v2.34. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §7): strategic AI agents with their own
objectives, as distinct from autonomous capital (1426, 1455,
1458, 1603 and the 1734 bridge are cited, not reproved). The
exact published base composed in-proof is `CaptureConcentration`
(Stage 1083), the P9 claim-conversion concentration leg used at
Stage 1658. No equilibrium predicate is redefined and no
Integrated stage is imported.

**Headline.** Two boundaries, stated separately. (i) Control
concentration: at a supplied simplex distribution `x` of AI
compute/control shares capped by `M`, Herfindahl concentration
lies between the equal-shares floor `1 / card` and `M`, and any
majority operator forces it above `1 / 4`
(`control_cap_and_majority`, composing
`CaptureConcentration.herfindahl_ge`, `herfindahl_le_max`,
`majority_floor`); merging two positive operators (collusion)
strictly raises squared concentration by exactly `2ab`
(`collusion_raises_concentration`). (ii) Alignment boundary: a
deviation gain `d` against penalty `q` is strictly deterred iff
the penalty exceeds the gain (`penalty_above_gain_aligns`).

**Kill criterion applied.** AI agent utilities/policies, the
derivation of `x` from compute ownership in the Stage 1656/1716
joint tuple, and any multi-agent equilibrium selection would
each be a new supplied field; they are labelled PARTIAL below
and the stage stops there. No AI-agent equilibrium existence is
claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Control distribution `x`, cap `M`, simplex hypotheses | Supplied hypotheses |
| Deviation gain `d`, penalty `q`, aligned payoff `u` | Supplied hypotheses |
| Concentration floor/cap/majority bound; collusion increment `2ab`; deterrence threshold | Derived in-proof from the named base theorems / arithmetic |
| Agent objectives and policies; derivation of `x` from tuple; equilibrium selection | Not claimed; PARTIAL residual |

**NEGATIVE.** `penalty_below_gain_misaligns_NEGATIVE`: if
`q < d`, deviation is strictly profitable, so alignment is not a
best response -- audit/penalty below the deviation gain does not
align the agent.

**Non-vacuity.** `witness_concrete`: shares `![3/4, 1/4]` have
concentration `5/8 > 1/4`; gain `2` against penalty `3` deters,
against penalty `1` does not.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the control headline at shares `![3/4, 1/4]` with cap `3/4`, and the alignment leg at gain `2`, penalty `3`. `hM_drop_NEGATIVE` drops the cap hypothesis in the same share model at cap `1/2`; that hypothesis and the concentration cap leg are both false. Hollow legs: the penalty alignment and misalignment legs are arithmetic rearrangements, so those legs are PARTIAL as equilibrium content.

**Status: PARTIAL.** The concentration and deterrence boundaries
are exact; agent-objective, tuple-identification and
equilibrium-selection residuals above are not discharged.
-/

namespace AIAgentMisalignmentEquilibrium

/-- **Headline (control leg).** Capped simplex control shares:
concentration between the equal-shares floor and the cap, with
the majority floor, composed from Stage 1083. -/
theorem control_cap_and_majority {ι : Type*} [Fintype ι]
    [Nonempty ι] {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) {M : ℝ} (hM : ∀ i, x i ≤ M) :
    1 / (Fintype.card ι : ℝ) ≤ CaptureConcentration.herf x ∧
    CaptureConcentration.herf x ≤ M ∧
    ∀ k, 1 / 2 < x k → 1 / 4 < CaptureConcentration.herf x :=
  ⟨CaptureConcentration.herfindahl_ge hx1,
   CaptureConcentration.herfindahl_le_max hx0 hx1 hM,
   fun _k hk => CaptureConcentration.majority_floor hk⟩

/-- **Collusion leg (separate).** Merging two positive operators
raises squared concentration by exactly `2ab > 0`. -/
theorem collusion_raises_concentration {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b ∧
    a ^ 2 + b ^ 2 < (a + b) ^ 2 := by
  constructor
  · ring
  · nlinarith [mul_pos ha hb]

/-- **Alignment boundary.** Penalty above deviation gain makes
deviation strictly worse than aligning. -/
theorem penalty_above_gain_aligns {u d q : ℝ} (h : d < q) :
    u + d - q < u := by linarith

/-- **NEGATIVE.** Penalty below deviation gain: deviation is
strictly profitable, alignment is not a best response. -/
theorem penalty_below_gain_misaligns_NEGATIVE {u d q : ℝ}
    (h : q < d) : u < u + d - q ∧ ¬ (u + d - q ≤ u) := by
  constructor <;> linarith

/-- **Non-vacuity witness.** Concentration `5/8` at
`![3/4, 1/4]`; deterrence both ways at gain `2`. -/
theorem witness_concrete :
    CaptureConcentration.herf ![3 / 4, 1 / 4] = 5 / 8 ∧
    (1 : ℝ) / 4 < CaptureConcentration.herf ![3 / 4, 1 / 4] ∧
    (10 : ℝ) + 2 - 3 < 10 ∧ (10 : ℝ) < 10 + 2 - 1 := by
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]


/-- **Strict headline witness.** Control headline applied at
shares `![3/4, 1/4]` with cap `3/4`, and the alignment leg at
utility `10`, deviation gain `2`, penalty `3`. -/
theorem headline_witness :
    (1 / (Fintype.card (Fin 2) : ℝ)
        ≤ CaptureConcentration.herf ![3 / 4, 1 / 4] ∧
      CaptureConcentration.herf ![3 / 4, 1 / 4] ≤ 3 / 4 ∧
      ∀ k, (1 : ℝ) / 2 < ![3 / 4, 1 / 4] k →
        1 / 4 < CaptureConcentration.herf ![3 / 4, 1 / 4]) ∧
    (10 : ℝ) + 2 - 3 < 10 := by
  have hx0 : ∀ i : Fin 2, 0 ≤ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hx1 : ∑ i, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_two]
  have hM : ∀ i : Fin 2,
      (![3 / 4, 1 / 4] : Fin 2 → ℝ) i ≤ 3 / 4 :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨control_cap_and_majority hx0 hx1 hM,
    penalty_above_gain_aligns (by norm_num)⟩

/-- **Strict NEGATIVE (drop `hM`).** Same shares `![3/4, 1/4]`
with cap lowered to `1/2`: the cap hypothesis is false at
holder `0` and the headline concentration cap leg
`herf ≤ 1/2` is false; the concentration is `5/8`. -/
theorem hM_drop_NEGATIVE :
    ¬ (∀ i, ![3 / 4, 1 / 4] i ≤ (1 / 2 : ℝ)) ∧
    ¬ (CaptureConcentration.herf ![3 / 4, 1 / 4] ≤ 1 / 2) := by
  constructor
  · intro h
    have h0 := h 0
    norm_num at h0
  · norm_num [CaptureConcentration.herf, Fin.sum_univ_two]

end AIAgentMisalignmentEquilibrium

#print axioms AIAgentMisalignmentEquilibrium.control_cap_and_majority
#print axioms AIAgentMisalignmentEquilibrium.collusion_raises_concentration
#print axioms AIAgentMisalignmentEquilibrium.penalty_above_gain_aligns
#print axioms
  AIAgentMisalignmentEquilibrium.penalty_below_gain_misaligns_NEGATIVE
#print axioms AIAgentMisalignmentEquilibrium.witness_concrete
#print axioms AIAgentMisalignmentEquilibrium.headline_witness
#print axioms AIAgentMisalignmentEquilibrium.hM_drop_NEGATIVE
