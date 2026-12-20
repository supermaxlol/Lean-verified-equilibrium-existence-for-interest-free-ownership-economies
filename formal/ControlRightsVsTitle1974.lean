/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MaterialDependency1973

/-!
# Control rights versus title (Stage 1974, Wave II)

Plan: distinguish legal ownership from actual operational
control. Key theorem target of Wave II: **ownership is not
equivalent to effective control.** The registry holds full
legal title to the machinery and the majority residual and
income claims of Stage 1970, yet the bank operates it under
the financing contract, holds the control-rights majority,
and carries an active veto. Title does not guarantee
productive discretion when contracts, financing,
infrastructure and dependency impose additional conditions
(Stages 1971-1973).

Overlap audit (exact): Stage 1970 `registryMachineryClaim`
/ `bankMachineryClaim` / `MajorityControl`, Stage 1971
`canonicalFinancingTerms`, Stage 1973
`financingDependency` / `CriticalDependency` composed over
the same machinery and actors. Title is a new coordinate,
distinct from residual share: the registry's title share
is 1000 per mille while its residual share is 600, and no
theorem here identifies the two.

**Status: PARTIAL (conditional).** The arrangement is
stipulated; how title is registered, contested or enforced
in law is OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- A control arrangement over one asset: legal title
holder and title share, actual operator and operational
share, and a veto holder with whether the veto is active.
Title, operation and veto are separate coordinates. -/
structure ControlArrangement where
  asset : MaterialAsset
  titleHolder : Institution
  titleShare : Nat
  operator : Institution
  operationalShare : Nat
  vetoHolder : Institution
  vetoActive : Bool
  deriving DecidableEq, Repr

/-- Legal title: the actor is the arrangement's title
holder. Nothing about operation follows from this alone. -/
def HasTitle (a : ControlArrangement)
    (i : Institution) : Prop :=
  a.titleHolder = i

instance (a : ControlArrangement) (i : Institution) :
    Decidable (HasTitle a i) := by
  unfold HasTitle
  infer_instance

/-- Effective control: the actor operates the asset, holds
the operational majority, and faces no active veto from
another actor. All three conditions are required. -/
def EffectiveControl (a : ControlArrangement)
    (i : Institution) : Prop :=
  a.operator = i ∧ 500 < a.operationalShare ∧
    ¬ (a.vetoActive = true ∧ a.vetoHolder ≠ i)

instance (a : ControlArrangement) (i : Institution) :
    Decidable (EffectiveControl a i) := by
  unfold EffectiveControl
  infer_instance

/-- Canonical arrangement on the common path: the registry
holds full legal title to the machinery; the bank operates
it with operational share 600 under the financing contract
and holds an active veto. -/
def canonicalControlArrangement : ControlArrangement :=
  ⟨MaterialAsset.machinery, registry, 1000, bank, 600,
    bank, true⟩

/-- Sufficient conditions, stated positively: title yields
effective control when the title holder also operates the
asset with an operational majority and faces no active
foreign veto. Ownership converts to control only under
these added conditions. -/
theorem title_with_operation_and_no_veto_controls
    (a : ControlArrangement) (i : Institution)
    (_htitle : HasTitle a i) (hoper : a.operator = i)
    (hmaj : 500 < a.operationalShare)
    (hveto : ¬ (a.vetoActive = true ∧ a.vetoHolder ≠ i)) :
    EffectiveControl a i :=
  ⟨hoper, hmaj, hveto⟩

/-- General headline (Stage 1974, true generalisation,
PARTIAL): for ANY control arrangement `a`, ANY title holder
`i` and ANY distinct operator `j` holding an operational
majority and facing no active foreign veto, ownership is
not equivalent to effective control in either direction:
`i` holds title without effective control, `j` effectively
controls without title, the verdicts are unchanged at every
title share `s`, and both universal implications (title
always controls; control always carries title) are refuted
by this one arrangement. Named conditions: `htitle`,
`hoper`, `hdistinct`, `hmaj`, `hveto`. No conclusion is a
supplied hypothesis: non-control of `i` and non-title of
`j` are derived from `hdistinct`, and share-irrelevance is
derived for all `s`. PARTIAL: the arrangement, majority and
veto position are supplied, not derived from contracts or
law; registration, contestation and enforcement of title
remain OPEN. -/
theorem ownership_not_equivalent_effective_control1974_PARTIAL
    (a : ControlArrangement) (i j : Institution)
    (htitle : HasTitle a i) (hoper : a.operator = j)
    (hdistinct : j ≠ i) (hmaj : 500 < a.operationalShare)
    (hveto : ¬ (a.vetoActive = true ∧ a.vetoHolder ≠ j)) :
    HasTitle a i ∧ ¬ EffectiveControl a i ∧
      EffectiveControl a j ∧ ¬ HasTitle a j ∧
      (∀ s : Nat,
        ¬ EffectiveControl { a with titleShare := s } i ∧
          EffectiveControl { a with titleShare := s } j) ∧
      ¬ (∀ (b : ControlArrangement) (k : Institution),
          HasTitle b k → EffectiveControl b k) ∧
      ¬ (∀ (b : ControlArrangement) (k : Institution),
          EffectiveControl b k → HasTitle b k) := by
  have hnoti : ¬ EffectiveControl a i := by
    intro h
    exact hdistinct (hoper.symm.trans h.1)
  have hcontrolj : EffectiveControl a j := ⟨hoper, hmaj, hveto⟩
  have hnotj : ¬ HasTitle a j := by
    intro h
    exact hdistinct (h.symm.trans htitle)
  refine ⟨htitle, hnoti, hcontrolj, hnotj, ?_, ?_, ?_⟩
  · intro s
    constructor
    · intro h
      exact hdistinct (hoper.symm.trans h.1)
    · exact ⟨hoper, hmaj, hveto⟩
  · intro hall
    exact hnoti (hall a i htitle)
  · intro hall
    exact hnotj (hall a j hcontrolj)

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): the general headline
applied to the canonical arrangement -- the registry holds
full title and the majority residual and income claims yet
does not effectively control the machinery; the bank
effectively controls it without title. Composition on the
same path: the control-rights majority (1970) and the
critical financing dependency (1973). -/
theorem ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL :
    HasTitle canonicalControlArrangement registry ∧
      canonicalControlArrangement.titleShare = 1000 ∧
      ¬ EffectiveControl canonicalControlArrangement
          registry ∧
      EffectiveControl canonicalControlArrangement bank ∧
      ¬ HasTitle canonicalControlArrangement bank ∧
      MajorityControl bankMachineryClaim ∧
      CriticalDependency financingDependency ∧
      ¬ (∀ (a : ControlArrangement) (i : Institution),
          HasTitle a i → EffectiveControl a i) ∧
      ¬ (∀ (a : ControlArrangement) (i : Institution),
          EffectiveControl a i → HasTitle a i) := by
  have h := ownership_not_equivalent_effective_control1974_PARTIAL
    canonicalControlArrangement registry bank rfl rfl
    (by decide) (by decide) (by decide)
  exact ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, by decide,
    materialDependency1973_canonical_check_PARTIAL.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Witness (Test A): the headline applied -- full title
with the bank operating, and the sufficient-conditions
theorem applied to the bank's own operational position
under a variant where title moves to the operator. -/
theorem witness_1974 :
    HasTitle canonicalControlArrangement registry ∧
      EffectiveControl canonicalControlArrangement bank ∧
      EffectiveControl
        { canonicalControlArrangement with
          titleHolder := bank } bank := by
  refine ⟨rfl,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.2.1,
    title_with_operation_and_no_veto_controls _ bank rfl rfl
      (by decide) ?_⟩
  intro hveto
  exact hveto.2 rfl

/-- NEGATIVE (Test B, dropped hypotheses: operation and
veto-freedom). Move operation to the title holder but leave
the bank's veto active, and the title holder still lacks
effective control; remove the veto as well and control
follows. Each dropped condition is load-bearing. -/
theorem title_operation_veto_NEGATIVE :
    ¬ EffectiveControl
        { canonicalControlArrangement with
          operator := registry } registry ∧
      EffectiveControl
        { canonicalControlArrangement with
          operator := registry, vetoActive := false }
        registry := by
  refine ⟨?_, ⟨rfl, by decide, by decide⟩⟩
  intro h
  exact h.2.2 ⟨rfl, by decide⟩

/-- NEGATIVE (Test B, dropped headline hypotheses, same
model: same machinery, title share 1000, operational share
600 unless the dropped leg is the share). Drop `hdistinct`
(operator is the title holder, veto aligned with the
operator) and title does convert to effective control; drop
`hmaj` (operational share 500, no majority) and the distinct
operator does not effectively control; drop `hveto` (active
veto held by the title holder) and the majority operator
still does not effectively control. Each named condition is
load-bearing for the headline separation. -/
theorem ownership_not_equivalent_effective_control1974_general_NEGATIVE :
    HasTitle ⟨MaterialAsset.machinery, registry, 1000,
        registry, 600, registry, true⟩ registry ∧
      EffectiveControl ⟨MaterialAsset.machinery, registry,
        1000, registry, 600, registry, true⟩ registry ∧
      ¬ EffectiveControl ⟨MaterialAsset.machinery, registry,
          1000, bank, 500, bank, true⟩ bank ∧
      ¬ EffectiveControl ⟨MaterialAsset.machinery, registry,
          1000, bank, 600, registry, true⟩ bank :=
  ⟨rfl, by decide, by decide, by decide⟩

/-- Hollow audit (Test D): the title share is not the
control verdict. Raising or lowering the registry's title
share changes no effective-control outcome, and full title
coexists with no control, so no headline conclusion is the
title field unfolded. -/
theorem title_share_not_control_hollow :
    ¬ EffectiveControl
        { canonicalControlArrangement with
          titleShare := 500 } registry ∧
      EffectiveControl
        { canonicalControlArrangement with
          titleShare := 0 } bank ∧
      canonicalControlArrangement.titleShare = 1000 := by
  exact ⟨by decide, by decide, rfl⟩

#print axioms MaterialPower.ownership_not_equivalent_effective_control1974_PARTIAL
#print axioms MaterialPower.ownership_not_equivalent_effective_control1974_general_NEGATIVE
#print axioms MaterialPower.ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL
#print axioms MaterialPower.title_operation_veto_NEGATIVE
#print axioms MaterialPower.witness_1974

end MaterialPower
