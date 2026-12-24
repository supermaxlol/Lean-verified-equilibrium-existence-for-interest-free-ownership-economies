/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MeaningfulAppeal1843

/-!
# An appeal that must answer: duty, deadline and capacity

Stage 1843 calls an appeal meaningful when seven conditions hold. Its sixth, that some
outcome is a reversal or a return, is true of every appeal, and its theorem on reversal
assumes that the new decision approves. Stage 1840 does not say which outcome a reviewer
owes, and Stage 1841 does not say what follows when no answer comes. This file adds the
duty, the default and the cost of capacity. The appeal, the gate and the outcomes are
those of the stages.

## Results

- `answer_follows_rule` (**PROVED**): a reviewer who gives the outcome owed leaves the
  decision that the rule gives on the corrected evidence, whatever was decided before.
- `wrong_denial_reversed` (**PROVED**): when the corrected quantity is the one in the
  world, and it covers the claim, the answer is an approval. Nothing about the answer
  is assumed.
- `right_denial_stands` (**PROVED**): when it does not cover the claim, the denial stays.
- `by_the_deadline` (**PROVED**): with the rule as the default, the decision after the
  deadline is the one the rule gives, whenever the reviewer acts, or if never.
- `capacity_iff` (**PROVED**): the queue of appeals stays bounded exactly when the
  budget pays for as many reviews at each date as there are new appeals.

## Witness and NEGATIVE

- `appeal_witness`: the appeal of the common path is answered with an approval by date
  43, even with no reviewer.
- `free_choice_NEGATIVE`: every condition of Stage 1843 holds, the corrected evidence
  meets the rule, and the reviewer upholds the denial.
- `silent_reviewer_NEGATIVE`: without a default a reviewer who never acts keeps a wrong
  denial for ever.
- `short_budget_NEGATIVE`: a budget one review short leaves more waiting than any
  number one names.

## Limits

- The rule is the one in force. Whether it is a good rule is not at issue.
- What the world holds must be observed. An appeal repairs a wrong record, not a
  wrong observation that nobody contests.
- One budget and equal cost for each review.
-/

namespace AppealThatAnswers

open InstitutionalAccessControl

/-- The outcome a reviewer owes: uphold when the rule, on the corrected evidence, gives
the same outcome, and otherwise replace the decision. -/
def owed (a : Appeal) (redecision : GateDecision) : AppealOutcome :=
  if redecision.outcome = a.challenged.outcome then .upheld else .reversed

/-- **The answer follows the rule (PROVED).** -/
theorem answer_follows_rule (a : Appeal) (red : GateDecision) :
    (applyOutcome a (owed a red) red).outcome = red.outcome := by
  unfold owed
  split_ifs with h
  · exact h.symm
  · rfl

/-- What is in order before the quantity is looked at: scope, check, integrity, a rule
that admits the evidence, and a gate that asks for no facility. -/
def InOrder (spec : GateSpec) (ev : EvidenceRecord) (t : Time) : Prop :=
  ev.verification = VerificationStatus.verified ∧ Admissible ev spec.rulebook t ∧
    spec.action ≠ Action.financing

/-- **A wrong denial is reversed (PROVED).** The corrected quantity is the one in the
world, and it covers the claim. Then the owed answer to the appeal is an approval. -/
theorem wrong_denial_reversed {spec : GateSpec} {a : Appeal} {ev : EvidenceRecord} {q : ℕ}
    {t : Time} {w : World} (ho : InOrder spec (correctEvidence ev q) t)
    (hw : conditionQuantity w a.challenged.claim.asset = some q)
    (hq : ClaimTrue w a.challenged.claim) :
    let red := resubmit spec a.challenged.claim (correctEvidence ev q) [] t
    (applyOutcome a (owed a red) red).outcome = GateOutcome.approved := by
  intro red
  rw [answer_follows_rule]
  obtain ⟨-, q', hq', hle⟩ := hq
  have : q' = q := Option.some_injective _ (hq'.symm.trans hw)
  subst this
  exact resubmit_approved_of_legs _ _ _ _ _ ho.2.1.1 ho.1 ho.2.1.2.1 ho.2.1 hle ho.2.2

/-- **A right denial stands (PROVED).** The corrected quantity falls short of the claim.
Then the owed answer is a denial. -/
theorem right_denial_stands {spec : GateSpec} {a : Appeal} {ev : EvidenceRecord} {q : ℕ}
    {t : Time} (ho : InOrder spec (correctEvidence ev q) t)
    (hq : q < a.challenged.claim.quantity) :
    let red := resubmit spec a.challenged.claim (correctEvidence ev q) [] t
    (applyOutcome a (owed a red) red).outcome = GateOutcome.denied := by
  intro red
  rw [answer_follows_rule]
  have h1 := ho.2.1.1
  have h2 := ho.2.1.2.1
  have h3 := (admissibleBool_iff _ _ _).2 ho.2.1
  simp only [red, resubmit, evaluate, h1, h2, h3, ho.1, ne_eq, not_true_eq_false, ite_false,
    Bool.true_eq_false]
  simp [correctEvidence, hq]

/-- The decision in force at date `t`. A reviewer who acts at `r` within the bound gives
the owed answer from `r` on. After the bound the rule decides by itself. Before that the
challenged decision holds. -/
def inForce (a : Appeal) (red : GateDecision) (review : Option Time) (bound t : Time) :
    GateDecision :=
  if (∃ r ∈ review, r ≤ t ∧ r ≤ a.filedAt + bound) ∨ a.filedAt + bound < t then
    applyOutcome a (owed a red) red
  else a.challenged

/-- **An answer by the deadline (PROVED).** -/
theorem by_the_deadline (a : Appeal) (red : GateDecision) (review : Option Time)
    {bound t : Time} (ht : a.filedAt + bound < t) :
    (inForce a red review bound t).outcome = red.outcome := by
  unfold inForce
  rw [ite_eq_left (Or.inr ht), answer_follows_rule]

/-! ## Capacity -/

/-- Appeals waiting after `t` dates, when `n` come at each date and `c` are answered. -/
def waiting (n c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => waiting n c t + n - c

theorem waiting_zero {n c : ℕ} (h : n ≤ c) (t : ℕ) : waiting n c t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [waiting, ih, h]

theorem waiting_grows {n c : ℕ} (h : c ≤ n) (t : ℕ) : waiting n c t = t * (n - c) := by
  induction t with
  | zero => simp [waiting]
  | succ t ih => rw [waiting, ih, Nat.add_sub_assoc h]; ring

/-- **What an appeal right costs (PROVED).** Each review costs `k`, the budget at each
date is `B`, and `n` appeals come at each date. The number waiting stays under some
bound for ever exactly when the budget covers `n` reviews. Then nobody waits past the
date of filing. -/
theorem capacity_iff {n k B : ℕ} (hk : 0 < k) :
    (∃ M, ∀ t, waiting n (B / k) t ≤ M) ↔ n * k ≤ B := by
  rw [← Nat.le_div_iff_mul_le hk]
  constructor
  · rintro ⟨M, hM⟩
    by_contra h
    push Not at h
    have := hM (M + 1)
    rw [waiting_grows h.le] at this
    have h1 : 1 ≤ n - B / k := by omega
    nlinarith
  · exact fun h => ⟨0, fun t => (waiting_zero h t).le⟩

/-! ## Witness and NEGATIVE -/

/-- **Witness (PROVED).** The appeal of the common path is filed at 12 with a bound of 30.
Corrected evidence shows the 12 animals in the world. From date 43 the decision is an
approval, with a reviewer who acts at 20 or with none. -/
theorem appeal_witness :
    let red := resubmit recognitionGateSpec herdClaim (correctEvidence erroneousEvidence 12) [] 10
    canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      conditionQuantity canonicalWorld herdClaim.asset = some 12 ∧
      (inForce canonicalAppeal red (some 20) 30 20).outcome = GateOutcome.approved ∧
      (inForce canonicalAppeal red none 30 43).outcome = GateOutcome.approved := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **NEGATIVE: the seven conditions carry no duty (PROVED).** Every condition of Stage
1843 holds, and the corrected evidence meets the rule. A reviewer who upholds breaks
none of them, and the wrong denial stays. -/
theorem free_choice_NEGATIVE :
    let red := resubmit recognitionGateSpec herdClaim (correctEvidence erroneousEvidence 12) [] 10
    MeaningfulAppeal recognitionGateSpec canonicalGovernance canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      red.outcome = GateOutcome.approved ∧
      (applyOutcome canonicalAppeal .upheld red).outcome = GateOutcome.denied ∧
      owed canonicalAppeal red = .reversed :=
  ⟨canonical_meaningful_appeal, by decide, by decide, by decide⟩

/-- The decision in force when nothing follows from silence. -/
def noDefault (a : Appeal) (red : GateDecision) (review : Option Time) (t : Time) :
    GateDecision :=
  if ∃ r ∈ review, r ≤ t then applyOutcome a (owed a red) red else a.challenged

/-- **NEGATIVE: silence without a default (PROVED).** The reviewer never acts. Without a
default the wrong denial holds at every date. -/
theorem silent_reviewer_NEGATIVE (red : GateDecision) (t : Time) :
    (noDefault canonicalAppeal red none t).outcome = GateOutcome.denied := by
  have : (noDefault canonicalAppeal red none t) = canonicalAppeal.challenged := by
    simp [noDefault]
  rw [this]; decide

/-- **NEGATIVE: a budget one review short (PROVED).** Ten appeals at each date, and a
budget for nine. Every bound on the number waiting is passed. -/
theorem short_budget_NEGATIVE : (¬ ∃ M, ∀ t, waiting 10 (45 / 5) t ≤ M) ∧
    ∀ t, waiting 10 (50 / 5) t = 0 :=
  ⟨fun h => absurd ((capacity_iff (by norm_num)).1 h) (by norm_num),
    waiting_zero (by norm_num)⟩

end AppealThatAnswers

#print axioms AppealThatAnswers.answer_follows_rule
#print axioms AppealThatAnswers.wrong_denial_reversed
#print axioms AppealThatAnswers.right_denial_stands
#print axioms AppealThatAnswers.by_the_deadline
#print axioms AppealThatAnswers.capacity_iff
#print axioms AppealThatAnswers.appeal_witness
#print axioms AppealThatAnswers.free_choice_NEGATIVE
#print axioms AppealThatAnswers.silent_reviewer_NEGATIVE
#print axioms AppealThatAnswers.short_budget_NEGATIVE
