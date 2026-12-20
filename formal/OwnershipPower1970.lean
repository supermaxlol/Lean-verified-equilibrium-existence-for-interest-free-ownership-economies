/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProductivePower1969

/-!
# Ownership power (Stage 1970, Wave II)

Plan: ownership claims, residual rights, control rights and
income entitlements. The three rights are separate
coordinates of one claim over the same machinery as Stage
1969: a holder can carry the majority of residual and income
rights while carrying a minority of control rights. That
separation is what Stage 1974 turns into the key theorem
that ownership is not equivalent to effective control.

Overlap audit (exact): Stage 1969 `machineryCapacity` /
`MaterialAsset.machinery` / `machineryOperator` composed;
Stage 1865 `canonicalResources` holders reused by identity.
Earlier ownership-share ontologies (share-times-value wealth
over supplied shares) are a different ontology and are not
imported or identified; per-mille rights shares here are a
rights bundle, not a wealth coordinate. ESC Stages
1953-1960 are drafted, but their schema (holdings, shares,
capacity, contract compliance) carries no residual, income
and control rights coordinates, so deriving these claims
from it would require new supplied outcome fields; that
derivation stays OPEN named (kill criterion met, no
parameter-fitting), claims remain stipulated terms, not
ESC-recognised statuses, and the stage is PARTIAL for it.

**Status: PARTIAL (conditional).** Rights shares are
stipulated; how claims are issued, transferred, recognised
or enforced is OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- An ownership claim: residual, income and control rights
as separate per-mille shares over one asset. Collapsing
them into one ownership share is exactly what this stage
refuses. -/
structure OwnershipClaim where
  holder : Institution
  asset : MaterialAsset
  residualShare : Nat
  incomeShare : Nat
  controlShare : Nat
  deriving DecidableEq, Repr

/-- Income entitlement: income share applied to surplus, in
model units. Only the income coordinate enters. -/
def incomeEntitlement (c : OwnershipClaim) (surplus : Nat) :
    Nat :=
  c.incomeShare * surplus

/-- Majority control: strictly more than half the control
rights. Only the control coordinate enters. -/
def MajorityControl (c : OwnershipClaim) : Prop :=
  500 < c.controlShare

instance (c : OwnershipClaim) : Decidable (MajorityControl c) := by
  unfold MajorityControl
  infer_instance

/-- Canonical claim of the registry over the machinery:
majority residual and income rights, minority control
rights. The control majority sits with the financing bank
below, through contract. -/
def registryMachineryClaim : OwnershipClaim :=
  ⟨registry, MaterialAsset.machinery, 600, 600, 400⟩

/-- Canonical claim of the bank over the same machinery:
minority residual and income rights, majority control
rights acquired through the financing contract of Stage
1971. -/
def bankMachineryClaim : OwnershipClaim :=
  ⟨bank, MaterialAsset.machinery, 400, 400, 600⟩

/-- General theorem: income entitlement depends only on the
income coordinate; two claims differing only in residual
and control shares pay the same income on the same surplus. -/
theorem income_depends_only_on_income_share
    (c d : OwnershipClaim) (surplus : Nat)
    (h : c.incomeShare = d.incomeShare) :
    incomeEntitlement c surplus =
      incomeEntitlement d surplus := by
  unfold incomeEntitlement
  rw [h]

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): the two
canonical claims over the Stage 1969 machinery exhaust each
rights coordinate separately (residual, income and control
each sum to 1000 per mille), while the registry holds the
residual and income majorities and the bank holds the
control majority. Ownership rights are conserved per
coordinate and distributed differently per coordinate. -/
theorem ownershipPower1970_canonical_check_PARTIAL :
    registryMachineryClaim.asset = machineryCapacity.asset ∧
      registryMachineryClaim.residualShare +
          bankMachineryClaim.residualShare = 1000 ∧
      registryMachineryClaim.incomeShare +
          bankMachineryClaim.incomeShare = 1000 ∧
      registryMachineryClaim.controlShare +
          bankMachineryClaim.controlShare = 1000 ∧
      500 < registryMachineryClaim.residualShare ∧
      500 < registryMachineryClaim.incomeShare ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide,
    by decide, ?_⟩
  intro h
  unfold MajorityControl at h
  exact absurd h (by decide)

/-- Witness (Test A): on surplus 10 the registry's income
entitlement is 6000 model units and the bank's is 4000,
exhausting the surplus at per-mille scale, while control
majority remains with the bank. -/
theorem witness_1970 :
    incomeEntitlement registryMachineryClaim 10 = 6000 ∧
      incomeEntitlement bankMachineryClaim 10 = 4000 ∧
      incomeEntitlement registryMachineryClaim 10 +
          incomeEntitlement bankMachineryClaim 10 = 1000 * 10 ∧
      MajorityControl bankMachineryClaim := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis: control rights).
A claim carrying the registry's full residual and income
shares but no control rights pays the same income and
controls nothing: income entitlement does not imply control,
and residual majority does not repair the absence. -/
theorem income_without_control_NEGATIVE :
    incomeEntitlement
        { registryMachineryClaim with controlShare := 0 } 10 =
      incomeEntitlement registryMachineryClaim 10 ∧
      ¬ MajorityControl
        { registryMachineryClaim with controlShare := 0 } ∧
      500 < ({ registryMachineryClaim with
        controlShare := 0 } : OwnershipClaim).residualShare := by
  refine ⟨income_depends_only_on_income_share _ _ 10 rfl,
    ?_, by decide⟩
  intro h
  unfold MajorityControl at h
  exact absurd h (by decide)

/-- Hollow audit (Test D): the residual share is not the
control verdict. The registry claim has the larger residual
share and no control majority; the bank claim has the
smaller residual share and the control majority, so no
headline conclusion is one field unfolded. -/
theorem residual_not_control_hollow :
    bankMachineryClaim.residualShare <
        registryMachineryClaim.residualShare ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim ∧
      registryMachineryClaim.holder = machineryOperator := by
  refine ⟨by decide, by decide,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.2, rfl⟩

/-- General headline (Stage 1970, true generalisation, PARTIAL):
for ANY two claims `c d` over the asset of ANY productive
capacity `cap`, when each rights coordinate is conserved
(residual, income and control shares each sum to 1000 per
mille), `c` holds the residual and income majorities, `d`
holds the control majority, the surplus is positive and `q`
is a feasible output of `cap` (Stage 1969), then `c` has no
control majority, `d` is in the residual and income
minorities, the two income entitlements exhaust the surplus
at per-mille scale with `d` paid strictly less than `c`, and
`q` is bounded by every essential input of `cap` (Stage 1969
`feasible_bounded_by_each_input` composed in the proof).
This replaces the weaker relabelled lemma (equal income
shares pay equal income), which remains available as
`income_depends_only_on_income_share`; the closed canonical
conjunction is retained only as the witness check
`ownershipPower1970_canonical_check_PARTIAL`. PARTIAL: claim
issuance/transfer/recognition/enforcement and derivation of
the stipulated shares remain OPEN. -/
theorem ownershipPower1970_PARTIAL (c d : OwnershipClaim)
    (surplus : Nat) (cap : ProductiveCapacity) (q : Nat)
    (_hasset : c.asset = cap.asset)
    (hres : c.residualShare + d.residualShare = 1000)
    (hinc : c.incomeShare + d.incomeShare = 1000)
    (hctl : c.controlShare + d.controlShare = 1000)
    (hcres : 500 < c.residualShare)
    (hcinc : 500 < c.incomeShare)
    (hdctl : MajorityControl d) (hsurp : 0 < surplus)
    (hq : FeasibleOutput cap q) :
    ¬ MajorityControl c ∧ d.residualShare < 500 ∧
      d.incomeShare < 500 ∧
      incomeEntitlement c surplus +
          incomeEntitlement d surplus = 1000 * surplus ∧
      incomeEntitlement d surplus <
        incomeEntitlement c surplus ∧
      q ≤ cap.outputCap ∧ q ≤ cap.labour ∧
      q ≤ cap.technology ∧ q ≤ cap.energy := by
  have hd : 500 < d.controlShare := hdctl
  have hbounds := feasible_bounded_by_each_input cap q hq
  refine ⟨?_, by omega, by omega, ?_, ?_, hbounds.1,
    hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2⟩
  · intro h
    have hc : 500 < c.controlShare := h
    omega
  · unfold incomeEntitlement
    have hsum : c.incomeShare * surplus +
        d.incomeShare * surplus =
        (c.incomeShare + d.incomeShare) * surplus := by ring
    rw [hinc] at hsum
    exact hsum
  · unfold incomeEntitlement
    exact Nat.mul_lt_mul_of_lt_of_le (by omega)
      (Nat.le_refl surplus) hsurp

/-- Witness (Test A): the canonical registry/bank claims over
the Stage 1969 machinery, surplus 10, feasible output 2,
satisfy every headline hypothesis, and the headline is
applied to them. -/
theorem ownershipPower1970_PARTIAL_witness :
    ∃ (c d : OwnershipClaim) (surplus : Nat)
      (cap : ProductiveCapacity) (q : Nat),
      c.asset = cap.asset ∧
      c.residualShare + d.residualShare = 1000 ∧
      c.incomeShare + d.incomeShare = 1000 ∧
      c.controlShare + d.controlShare = 1000 ∧
      500 < c.residualShare ∧ 500 < c.incomeShare ∧
      MajorityControl d ∧ 0 < surplus ∧
      FeasibleOutput cap q ∧
      (¬ MajorityControl c ∧ d.residualShare < 500 ∧
        d.incomeShare < 500 ∧
        incomeEntitlement c surplus +
            incomeEntitlement d surplus = 1000 * surplus ∧
        incomeEntitlement d surplus <
          incomeEntitlement c surplus ∧
        q ≤ cap.outputCap ∧ q ≤ cap.labour ∧
        q ≤ cap.technology ∧ q ≤ cap.energy) := by
  refine ⟨registryMachineryClaim, bankMachineryClaim, 10,
    machineryCapacity, 2, rfl, rfl, rfl, rfl, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact feasible_of_within_bounds machineryCapacity 2
      (by decide) (by decide) (by decide) (by decide)
  · exact ownershipPower1970_PARTIAL _ _ 10 _ 2 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
      (feasible_of_within_bounds machineryCapacity 2
        (by decide) (by decide) (by decide) (by decide))

/-- NEGATIVE (Test B, dropped hypothesis: control-coordinate
conservation `hctl`). Same model: a claim with the registry's
residual/income majorities but also a control majority,
against the same bank claim, satisfies every other headline
hypothesis, yet the headline conclusion `¬ MajorityControl c`
fails. Conservation of the control coordinate is load-bearing. -/
theorem ownershipPower1970_general_NEGATIVE :
    (⟨registry, MaterialAsset.machinery, 600, 600, 600⟩ :
        OwnershipClaim).asset = machineryCapacity.asset ∧
      (⟨registry, MaterialAsset.machinery, 600, 600, 600⟩ :
          OwnershipClaim).residualShare +
        bankMachineryClaim.residualShare = 1000 ∧
      (⟨registry, MaterialAsset.machinery, 600, 600, 600⟩ :
          OwnershipClaim).incomeShare +
        bankMachineryClaim.incomeShare = 1000 ∧
      500 < (⟨registry, MaterialAsset.machinery, 600, 600,
        600⟩ : OwnershipClaim).residualShare ∧
      500 < (⟨registry, MaterialAsset.machinery, 600, 600,
        600⟩ : OwnershipClaim).incomeShare ∧
      MajorityControl bankMachineryClaim ∧
      ¬ ((⟨registry, MaterialAsset.machinery, 600, 600, 600⟩ :
          OwnershipClaim).controlShare +
        bankMachineryClaim.controlShare = 1000) ∧
      MajorityControl
        (⟨registry, MaterialAsset.machinery, 600, 600, 600⟩ :
          OwnershipClaim) ∧
      FeasibleOutput machineryCapacity 2 :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    by decide,
    feasible_of_within_bounds machineryCapacity 2
      (by decide) (by decide) (by decide) (by decide)⟩

#print axioms MaterialPower.ownershipPower1970_canonical_check_PARTIAL
#print axioms MaterialPower.ownershipPower1970_PARTIAL
#print axioms MaterialPower.income_without_control_NEGATIVE
#print axioms MaterialPower.witness_1970
#print axioms MaterialPower.ownershipPower1970_PARTIAL_witness
#print axioms MaterialPower.ownershipPower1970_general_NEGATIVE

end MaterialPower
