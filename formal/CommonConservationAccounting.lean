import CommonEconomicOntology
import FormationLedgerCore
import Mathlib

/-!
# Common conservation and consolidated flow accounting

A dated flow account separates external resource flows from transfers among
agents inside the model. Bilateral internal transfers cancel under
consolidation; external inflows and outflows remain.
-/

noncomputable section
open scoped BigOperators

namespace CommonConservationAccounting

variable {Agent Date : Type*} [Fintype Agent]

/-- A bilateral transfer is recorded by source, recipient and date. -/
abbrev InternalTransfer (Agent Date : Type*) :=
  Agent → Agent → Date → ℝ

/-- External inflows and outflows are recorded separately by agent and date. -/
structure ExternalFlows (Agent Date : Type*) where
  inflow : Agent → Date → ℝ
  outflow : Agent → Date → ℝ

/-- Net internal receipts of an agent: receipts from others less transfers
made to others. -/
def internalNet
    (T : InternalTransfer Agent Date) (i : Agent) (t : Date) : ℝ :=
  (∑ j, T j i t) - (∑ j, T i j t)

/-- Net external resources of an agent. -/
def externalNet (E : ExternalFlows Agent Date) (i : Agent) (t : Date) : ℝ :=
  E.inflow i t - E.outflow i t

/-- The agent's consolidated net resource flow. -/
def netResourceFlow
    (T : InternalTransfer Agent Date) (E : ExternalFlows Agent Date)
    (i : Agent) (t : Date) : ℝ :=
  internalNet T i t + externalNet E i t

/-- Internal transfers cancel exactly when all agents are consolidated. -/
theorem internal_transfers_cancel
    (T : InternalTransfer Agent Date) (t : Date) :
    (∑ i, internalNet T i t) = 0 := by
  classical
  unfold internalNet
  rw [Finset.sum_sub_distrib]
  have hswap :
      (∑ i, ∑ j, T j i t) = (∑ i, ∑ j, T i j t) := by
    rw [Finset.sum_comm (f := fun i j => T i j t)]
  linarith

/-- Consolidated net resources equal external inflows less external
outflows. Internal transfers do not create aggregate resources. -/
theorem consolidated_flow_identity
    (T : InternalTransfer Agent Date) (E : ExternalFlows Agent Date)
    (t : Date) :
    (∑ i, netResourceFlow T E i t)
      = (∑ i, E.inflow i t) - (∑ i, E.outflow i t) := by
  classical
  unfold netResourceFlow externalNet
  rw [Finset.sum_add_distrib, internal_transfers_cancel]
  rw [Finset.sum_sub_distrib]

/-- If external inflows equal external outflows, aggregate net resource
flow is zero, regardless of the pattern of internal transfers. -/
theorem aggregate_zero_of_external_balance
    (T : InternalTransfer Agent Date) (E : ExternalFlows Agent Date)
    (t : Date)
    (hExternal : (∑ i, E.inflow i t) = (∑ i, E.outflow i t)) :
    (∑ i, netResourceFlow T E i t) = 0 := by
  rw [consolidated_flow_identity]
  linarith

/-- A typed market residual can be used as the external net-flow coordinate
for a market-specific conservation account. -/
theorem market_residual_as_external_net
    {Market Item : Type*}
    (F : CommonEconomicOntology.ResourceFlows Market Item Date)
    (m : Market) (x : Item) (t : Date) :
    CommonEconomicOntology.conservationResidual F m x t
      = F.supply m x t - F.demand m x t := rfl

end CommonConservationAccounting
