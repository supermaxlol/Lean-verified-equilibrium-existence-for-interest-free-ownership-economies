/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipRightsBundle

/-!
# Ownership as separate rights: coordinates that move alone

Reconciliation against main `49bf9c62`: separate rights are already on
main in pieces. `OwnershipRightsBundle.BundleLedger` (Stage 1538,
PARTIAL) carries use, control, income, transfer, residual and liability
shares as supplied scalars; `ControlRights` separates control from
cash-flow share; `ControlRightsVsTitle1974` separates legal title from
effective control; `CapabilityVsFormalRights2019` separates a formal
right from capability and access. What no landed module states is the
coordinate-independence fact in one place, with exclusion and title
beside the bundle fields: each right can move while every other named
right stays fixed, so no one coordinate determines another, and the
existing bundle total does not see exclusion or title at all.

Exact reuse, applied in a proof: `OwnershipRightsBundle.total_eq`.

**Status: PARTIAL.** Coordinates are supplied quantities. Legal
enforceability, registration, contestation and any join to the vote
core remain OPEN. Holding a coordinate here establishes no material,
epistemic, institutional or normative validity by itself.
-/

namespace SeparateRightsCoordinates

noncomputable section

/-- Eight separate rights coordinates over one asset. Title and
exclusion sit beside the six bundle fields of Stage 1538; no field is
defined from another. -/
structure RightsVector where
  title : ℝ
  use : ℝ
  control : ℝ
  income : ℝ
  transfer : ℝ
  exclusion : ℝ
  residual : ℝ
  liability : ℝ

/-- The Stage 1538 bundle ledger seen by this vector: title and
exclusion are dropped, which is the point of the theorem below. -/
def toBundle (r : RightsVector) :
    OwnershipRightsBundle.BundleLedger where
  useShare := r.use
  controlShare := r.control
  incomeShare := r.income
  transferShare := r.transfer
  residualShare := r.residual
  liabilityShare := r.liability

/-- The existing bundle total is exactly the five bundle coordinates;
title, exclusion and liability do not enter it. -/
theorem bundle_total_eq (r : RightsVector) :
    OwnershipRightsBundle.bundleTotal (toBundle r) =
      r.use + r.control + r.income + r.transfer + r.residual :=
  OwnershipRightsBundle.total_eq (toBundle r)

/-- Changing title and exclusion alone does not change the bundle
total: the landed scalar bundle cannot see either right. -/
theorem title_exclusion_invisible_to_bundle (r : RightsVector)
    (t e : ℝ) :
    OwnershipRightsBundle.bundleTotal
        (toBundle { r with title := t, exclusion := e }) =
      OwnershipRightsBundle.bundleTotal (toBundle r) := by
  rw [bundle_total_eq, bundle_total_eq]

/-- Control moves alone: same title, use, income, transfer,
exclusion, residual and liability, different control. -/
theorem control_moves_alone (r : RightsVector) :
    ∃ r' : RightsVector,
      r'.title = r.title ∧ r'.use = r.use ∧ r'.income = r.income ∧
      r'.transfer = r.transfer ∧ r'.exclusion = r.exclusion ∧
      r'.residual = r.residual ∧ r'.liability = r.liability ∧
      r'.control ≠ r.control :=
  ⟨{ r with control := r.control + 1 }, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, by simp⟩

/-- Income moves alone: same title, use, control, transfer,
exclusion, residual and liability, different income. -/
theorem income_moves_alone (r : RightsVector) :
    ∃ r' : RightsVector,
      r'.title = r.title ∧ r'.use = r.use ∧ r'.control = r.control ∧
      r'.transfer = r.transfer ∧ r'.exclusion = r.exclusion ∧
      r'.residual = r.residual ∧ r'.liability = r.liability ∧
      r'.income ≠ r.income :=
  ⟨{ r with income := r.income + 1 }, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, by simp⟩

/-- Transfer moves alone, and liability moves alone, with every
other coordinate fixed in each case. -/
theorem transfer_and_liability_move_alone (r : RightsVector) :
    (∃ r' : RightsVector, r'.income = r.income ∧
      r'.control = r.control ∧ r'.transfer ≠ r.transfer) ∧
    (∃ r' : RightsVector, r'.income = r.income ∧
      r'.control = r.control ∧ r'.liability ≠ r.liability) :=
  ⟨⟨{ r with transfer := r.transfer + 1 }, rfl, rfl, by simp⟩,
   ⟨{ r with liability := r.liability + 1 }, rfl, rfl, by simp⟩⟩

/-- Witness: full title and exclusion, no use, control, income or
transfer, and the bundle total is the residual alone. -/
theorem witness_title_without_income :
    let r : RightsVector :=
      ⟨1, 0, 0, 0, 0, 1, 1, 0⟩
    r.title = 1 ∧ r.exclusion = 1 ∧ r.income = 0 ∧ r.control = 0 ∧
      OwnershipRightsBundle.bundleTotal (toBundle r) = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [bundle_total_eq]; norm_num

/-- NEGATIVE: income does not determine control. Two rights vectors
agree on income and on every coordinate except control, so no
function of income alone, and no reading of ownership as one share,
recovers who controls. -/
theorem income_not_determine_control_NEGATIVE :
    ¬ ∀ r s : RightsVector, r.income = s.income →
      r.control = s.control := by
  intro h
  have h1 := h ⟨1, 1, 0, 1, 0, 1, 1, 0⟩ ⟨1, 1, 1, 1, 0, 1, 1, 0⟩ rfl
  norm_num at h1

end

end SeparateRightsCoordinates

#print axioms SeparateRightsCoordinates.bundle_total_eq
#print axioms SeparateRightsCoordinates.witness_title_without_income
#print axioms SeparateRightsCoordinates.income_not_determine_control_NEGATIVE
