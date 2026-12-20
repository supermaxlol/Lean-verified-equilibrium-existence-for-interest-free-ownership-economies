import ChallengeRound

/-! Stage 553: groups of attesters under a challenge round.

Stage 549 shows that with a challenger and a check that sees the truth, each attester's best report is the truth
whatever the others do. Here groups are covered.

(i) `pay_own`: once the final outcome is the truth, an attester's pay depends only on its own report.
(ii) `coalition_proof`: from the all-truthful profile, any change of reports (by any group) leaves some changed attester
     strictly worse off. So no group can coordinate on a deviation that helps all its members: truthful reporting is a
     strong equilibrium.

Status: PROVED for this model, under stage 549's assumptions (the check sees the truth; someone challenges every wrong
outcome). Side payments within a group are stage 560 (`SidePayments`). -/
noncomputable section
open scoped Classical

namespace CoalitionChallenge
open QuorumConsistency StakeSlash ChallengeRound

variable {A : Type*} [Fintype A]

/-- Final outcome with a challenger who disputes every wrong outcome. -/
def fin (k : ℕ) (r : A → Bool) (θ : Bool) : Bool := final k r θ (decide (acc k r ≠ θ))

/-- (i) Pay depends only on the attester's own report. -/
theorem pay_own (R S g : ℝ) (k : ℕ) (θ : Bool) (r : A → Bool) (a : A) :
    pay' R S g (fin k r θ) r a = (if r a = θ then R else -S) + (if θ = true then g else 0) := by
  unfold fin; rw [final_true]; rfl

/-- (ii) Any group deviation from truth hurts some deviator. -/
theorem coalition_proof {R S g : ℝ} (hRS : -S < R) (k : ℕ) (θ : Bool) (r : A → Bool)
    (hr : r ≠ fun _ => θ) :
    ∃ a, r a ≠ θ ∧ pay' R S g (fin k r θ) r a < pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a := by
  obtain ⟨a, ha⟩ : ∃ a, r a ≠ θ := by
    by_contra h; push Not at h; exact hr (funext h)
  refine ⟨a, ha, ?_⟩
  rw [pay_own, pay_own, ite_eq_right ha, ite_eq_left rfl]
  linarith

/-- Witness for `coalition_proof`: three attesters, reward `2`, stake `1`, private
gain `5`, threshold `2`, truth `true`, reports `![false, true, true]`; the headline
is applied to this deviation. -/
theorem coalition_proof_witness :
    ∃ a, (![false, true, true] : Fin 3 → Bool) a ≠ true ∧
      pay' 2 1 5 (fin 2 ![false, true, true] true) ![false, true, true] a
        < pay' 2 1 5 (fin 2 (fun _ : Fin 3 => true) true) (fun _ : Fin 3 => true) a := by
  refine coalition_proof (by norm_num) 2 true ![false, true, true] ?_
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- NEGATIVE for `coalition_proof`, dropping the named hypothesis `hRS` (`-S < R`)
in the same model with reward `-2`: the deviating attester is paid `4` against `3`
for truth, so no deviator is strictly worse off. -/
theorem coalition_proof_NEGATIVE :
    ¬ (-(1 : ℝ) < -2) ∧
      ¬ ∃ a, (![false, true, true] : Fin 3 → Bool) a ≠ true ∧
        pay' (-2) 1 5 (fin 2 ![false, true, true] true) ![false, true, true] a
          < pay' (-2) 1 5 (fin 2 (fun _ : Fin 3 => true) true) (fun _ : Fin 3 => true) a := by
  constructor
  · norm_num
  · rintro ⟨a, ha, hlt⟩
    rw [pay_own, pay_own] at hlt
    fin_cases a <;> simp at ha hlt <;> norm_num at hlt

end CoalitionChallenge

end

#print axioms CoalitionChallenge.pay_own
#print axioms CoalitionChallenge.coalition_proof
#print axioms CoalitionChallenge.coalition_proof_witness
#print axioms CoalitionChallenge.coalition_proof_NEGATIVE
