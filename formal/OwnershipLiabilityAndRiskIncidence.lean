/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import LimitedLiability

/-!
# Ownership liability and risk incidence (Stage 1541)

TEER roadmap 1517--1616, Stage 1541: `OwnershipLiabilityAndRiskIncidence`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `LiabilityLedger` and `liabilityTotal` / `liabilitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `LimitedLiability.split`)
* `witness_concrete` (concrete headline instance)

**Supplied:** loss shares and covers.
**Derived:** liability total, slack over loss due, NEGATIVE.


**Built on.** `LimitedLiability.split`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim liability caps are enforceable as stated. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipLiabilityAndRiskIncidence

noncomputable section

structure LiabilityLedger where
  /-- owner loss share. -/
  ownerLossShare : ℝ
  /-- creditor loss share. -/
  creditorLossShare : ℝ
  /-- guarantee cover. -/
  guaranteeCover : ℝ
  /-- insurance cover. -/
  insuranceCover : ℝ
  /-- reserve cover. -/
  reserveCover : ℝ
  /-- loss due. -/
  lossDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def liabilityTotal (a : LiabilityLedger) : ℝ :=
  a.ownerLossShare + a.creditorLossShare + a.guaranteeCover + a.insuranceCover + a.reserveCover

/-- Aggregate minus the final due quantity. -/
def liabilitySlack (a : LiabilityLedger) : ℝ :=
  liabilityTotal a - a.lossDue

theorem total_eq (a : LiabilityLedger) :
    liabilityTotal a = a.ownerLossShare + a.creditorLossShare + a.guaranteeCover + a.insuranceCover + a.reserveCover := rfl

theorem slack_pos_iff (a : LiabilityLedger) :
    0 < liabilitySlack a ↔ a.lossDue < liabilityTotal a := by
  unfold liabilitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : LiabilityLedger)
    (h : a.lossDue ≤ liabilityTotal a) : 0 ≤ liabilitySlack a := by
  unfold liabilitySlack; linarith

/-- NEGATIVE: same ledger with `hn` retained, with `hlink` dropped.
At `n = 10` and `f = 10` the split expression is `10` while the
liability total is `50`, and the slack identity fails. -/
theorem hlink_drop_NEGATIVE :
    0 ≤ (10 : ℝ) ∧
      ¬ liabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        max (10 - 10) 0 + min 10 10 ∧
      ¬ liabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ =
        10 - (⟨10, 10, 10, 10, 10, 40⟩ : LiabilityLedger).lossDue := by
  refine ⟨by norm_num, by norm_num [liabilityTotal], ?_⟩
  norm_num [liabilitySlack, liabilityTotal]

theorem headline {n f : ℝ} (a : LiabilityLedger) (hn : 0 ≤ n)
    (hlink : liabilityTotal a = max (n - f) 0 + min n f) :
    liabilitySlack a = n - a.lossDue := by
  have h := LimitedLiability.split (f := f) hn
  unfold liabilitySlack
  linarith

theorem witness_concrete :
    0 ≤ (50 : ℝ) ∧
      liabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        max (50 - 10) 0 + min 50 10 ∧
      liabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ =
        50 - (⟨10, 10, 10, 10, 10, 40⟩ : LiabilityLedger).lossDue := by
  have hn : 0 ≤ (50 : ℝ) := by norm_num
  have hlink : liabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ =
      max (50 - 10) 0 + min 50 10 := by norm_num [liabilityTotal]
  exact ⟨hn, hlink, headline (n := 50) (f := 10) _ hn hlink⟩

end

end OwnershipLiabilityAndRiskIncidence

#print axioms OwnershipLiabilityAndRiskIncidence.LiabilityLedger
#print axioms OwnershipLiabilityAndRiskIncidence.liabilityTotal
#print axioms OwnershipLiabilityAndRiskIncidence.liabilitySlack
#print axioms OwnershipLiabilityAndRiskIncidence.total_eq
#print axioms OwnershipLiabilityAndRiskIncidence.slack_pos_iff
#print axioms OwnershipLiabilityAndRiskIncidence.slack_nonneg_of_due_le_total
#print axioms OwnershipLiabilityAndRiskIncidence.hlink_drop_NEGATIVE
#print axioms OwnershipLiabilityAndRiskIncidence.headline
#print axioms OwnershipLiabilityAndRiskIncidence.witness_concrete
