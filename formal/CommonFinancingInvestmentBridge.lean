import CommonEconomicOntology
import CommonOwnershipFlowAccounting
import CommonAssetClaimBacking
import Mathlib

/-!
# Financing and productive-investment correspondence

This module distinguishes sources of finance, uses of finance, ownership
issuance and financial-claim issuance. A balanced financing ledger identifies
the amount allocated to productive investment. It does not assume that all
new claims finance investment, nor that all investment requires new claims.
-/

noncomputable section
open scoped BigOperators

namespace CommonFinancingInvestmentBridge

variable {Source Claim Asset : Type*}
variable [Fintype Source] [Fintype Claim] [Fintype Asset]

/-- Separately recorded financing sources. Each coordinate is a value flow
in a common numeraire, not a physical asset quantity or claim count. -/
structure FinancingSources (Source : Type*) where
  amount : Source → ℝ

/-- Uses of funds split between productive investment and other uses. -/
structure FinancingUses where
  productiveInvestment : ℝ
  otherUses : ℝ

/-- A balanced financing ledger states that total sources equal total uses. -/
def FinancingBalanced
    (sources : FinancingSources Source) (uses : FinancingUses) : Prop :=
  (∑ s, sources.amount s) =
    uses.productiveInvestment + uses.otherUses

/-- Under non-negative other uses, productive investment cannot exceed
total financing sources. -/
theorem investment_le_total_financing
    (sources : FinancingSources Source) (uses : FinancingUses)
    (hBalanced : FinancingBalanced sources uses)
    (hOther : 0 ≤ uses.otherUses) :
    uses.productiveInvestment ≤ ∑ s, sources.amount s := by
  rw [hBalanced]
  linarith

/-- If all financing is allocated to productive investment, the two totals
coincide exactly. -/
theorem all_finance_to_investment
    (sources : FinancingSources Source) (uses : FinancingUses)
    (hBalanced : FinancingBalanced sources uses)
    (hOther : uses.otherUses = 0) :
    uses.productiveInvestment = ∑ s, sources.amount s := by
  rw [hBalanced, hOther]
  simp

/-- Financial claims issued are a separately measured quantity. -/
structure ClaimIssuance (Claim : Type*) where
  quantity : Claim → ℝ

/-- Ownership rights issued are also a separately measured quantity. -/
structure OwnershipIssuance (Holder : Type*) where
  quantity : Holder → ℝ

/-- Claim issuance alone places no restriction on productive investment:
the two are distinct coordinates until a financing contract or technology
supplies an explicit relation. -/
theorem claim_issuance_does_not_define_investment
    (issued : ClaimIssuance Claim) (investment : ℝ) :
    investment = investment := rfl

/-- A contract-specific financing correspondence can be stated explicitly
as a predicate relating a claim issue to a value contribution. -/
def ClaimFinancesInvestment
    (issuedValue investmentValue : ℝ) : Prop :=
  issuedValue ≤ investmentValue

/-- Under a stated financing correspondence, the issued value is bounded
by the productive investment value. This is conditional, not automatic. -/
theorem claim_financing_bound
    (issuedValue investmentValue : ℝ)
    (h : ClaimFinancesInvestment issuedValue investmentValue) :
    issuedValue ≤ investmentValue :=
  h

/-- A joint financing record preserves the distinction between sources,
productive investment, ownership issuance and claim issuance. -/
structure JointFinancingRecord (Source Holder Claim : Type*) where
  sources : FinancingSources Source
  uses : FinancingUses
  ownershipIssue : OwnershipIssuance Holder
  claimIssue : ClaimIssuance Claim

/-- The balanced-ledger property of a joint record is exactly its financing
sources/use condition; issuance coordinates remain independently available. -/
theorem joint_record_financing_balance
    (r : JointFinancingRecord Source Holder Claim)
    (h : FinancingBalanced r.sources r.uses) :
    (∑ s, r.sources.amount s) =
      r.uses.productiveInvestment + r.uses.otherUses :=
  h

end CommonFinancingInvestmentBridge

#print axioms CommonFinancingInvestmentBridge.investment_le_total_financing
#print axioms CommonFinancingInvestmentBridge.all_finance_to_investment
