import CommonDynamicState
import Mathlib

/-!
# Common action and transition representation

Household, firm, investment and governance decisions are distinct typed
coordinates of one action profile. A subsystem is represented by a projection
of that profile, while its own admissibility predicate remains separate.
-/

namespace CommonActionTransition

variable {State HouseholdAction FirmAction InvestmentAction GovernanceAction Shock : Type*}

/-- Full action profile of the economy at one date. -/
structure ActionProfile
    (HouseholdAction FirmAction InvestmentAction GovernanceAction : Type*) where
  household : HouseholdAction
  firm : FirmAction
  investment : InvestmentAction
  governance : GovernanceAction

/-- Separate admissibility conditions for each decision-making subsystem. -/
structure ActionAdmissibility
    (S : Type*)
    (HA FA IA GA : Type*) where
  householdOK : S → HA → Prop
  firmOK : S → FA → Prop
  investmentOK : S → IA → Prop
  governanceOK : S → GA → Prop

/-- All subsystem conditions hold at the current state. -/
def JointlyAdmissible
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction) :
    Prop :=
  C.householdOK s a.household ∧
  C.firmOK s a.firm ∧
  C.investmentOK s a.investment ∧
  C.governanceOK s a.governance

/-- One common transition takes the state, complete action profile and shock
to the next economic state. -/
abbrev Transition (State HouseholdAction FirmAction InvestmentAction
    GovernanceAction Shock : Type*) :=
  State →
  ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction →
  Shock → State

/-- The transition restricted to admissible joint actions. -/
def AdmissibleSuccessors
    (T : Transition State HouseholdAction FirmAction InvestmentAction
      GovernanceAction Shock)
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State) (ε : Shock) : Set State :=
  {s' | ∃ a, JointlyAdmissible C s a ∧ T s a ε = s'}

/-- Every admissible subsystem coordinate is retained in the joint
admissibility certificate. -/
theorem joint_admissibility_components
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction)
    (h : JointlyAdmissible C s a) :
    C.householdOK s a.household ∧
    C.firmOK s a.firm ∧
    C.investmentOK s a.investment ∧
    C.governanceOK s a.governance := h

/-- A common transition induces a subsystem transition whenever the other
action coordinates are fixed. This is a projection theorem, not an
identification of the underlying decisions. -/
def householdSlice
    (T : Transition State HouseholdAction FirmAction InvestmentAction
      GovernanceAction Shock)
    (firm : FirmAction) (investment : InvestmentAction)
    (governance : GovernanceAction) :
    State → HouseholdAction → Shock → State :=
  fun s h ε => T s ⟨h, firm, investment, governance⟩ ε

/-- The household slice is exactly the common transition evaluated at the
corresponding joint action profile. -/
theorem householdSlice_spec
    (T : Transition State HouseholdAction FirmAction InvestmentAction
      GovernanceAction Shock)
    (firm : FirmAction) (investment : InvestmentAction)
    (governance : GovernanceAction)
    (s : State) (h : HouseholdAction) (ε : Shock) :
    householdSlice T firm investment governance s h ε =
      T s ⟨h, firm, investment, governance⟩ ε := rfl

/-- The joint admissibility predicate implies each subsystem's own
admissibility condition, without making those conditions identical. -/
theorem household_admissible_of_joint
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction)
    (h : JointlyAdmissible C s a) :
    C.householdOK s a.household := h.1

theorem firm_admissible_of_joint
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction)
    (h : JointlyAdmissible C s a) :
    C.firmOK s a.firm := h.2.1

theorem investment_admissible_of_joint
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction)
    (h : JointlyAdmissible C s a) :
    C.investmentOK s a.investment := h.2.2.1

theorem governance_admissible_of_joint
    (C : ActionAdmissibility State HouseholdAction FirmAction
      InvestmentAction GovernanceAction)
    (s : State)
    (a : ActionProfile HouseholdAction FirmAction InvestmentAction GovernanceAction)
    (h : JointlyAdmissible C s a) :
    C.governanceOK s a.governance := h.2.2.2

end CommonActionTransition
