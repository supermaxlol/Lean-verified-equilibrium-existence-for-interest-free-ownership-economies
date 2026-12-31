import Mathlib

/-!
# Common dynamic economic state

A history-dependent model admits a Markov representation when the proposed
state is sufficient for both successor-state evolution and the economically
relevant observables. The theorem below states this as an explicit
factorisation condition rather than assuming that every compressed state is
sufficient.
-/

namespace CommonDynamicState

variable {History State Action Shock Outcome : Type*}

/-- A state representation maps each observed history to its canonical
economic state. -/
structure StateRepresentation (History State : Type*) where
  encode : History → State

/-- A history-dependent dynamic system, before state compression. -/
structure HistoryDynamics
    (History Action Shock Outcome : Type*) where
  successor : History → Action → Shock → History
  observable : History → Outcome

/-- A Markov representation of the same system. -/
structure MarkovDynamics
    (State Action Shock Outcome : Type*) where
  successor : State → Action → Shock → State
  observable : State → Outcome

/-- The state is sufficient when both the next represented state and the
current observable factor through the encoded state. -/
structure IsSufficient
    (R : StateRepresentation History State)
    (H : HistoryDynamics History Action Shock Outcome)
    (M : MarkovDynamics State Action Shock Outcome) : Prop where
  successor_factor :
    ∀ h a ε,
      R.encode (H.successor h a ε) =
        M.successor (R.encode h) a ε
  observable_factor :
    ∀ h, H.observable h = M.observable (R.encode h)

/-- Under state sufficiency, histories with the same encoded state have
identical observables. -/
theorem observable_eq_of_same_state
    (R : StateRepresentation History State)
    (H : HistoryDynamics History Action Shock Outcome)
    (M : MarkovDynamics State Action Shock Outcome)
    (hs : IsSufficient R H M)
    {h₁ h₂ : History} (heq : R.encode h₁ = R.encode h₂) :
    H.observable h₁ = H.observable h₂ := by
  rw [hs.observable_factor h₁, hs.observable_factor h₂, heq]

/-- Under state sufficiency, histories with the same encoded state produce
the same next encoded state under the same action and shock. -/
theorem successor_state_eq_of_same_state
    (R : StateRepresentation History State)
    (H : HistoryDynamics History Action Shock Outcome)
    (M : MarkovDynamics State Action Shock Outcome)
    (hs : IsSufficient R H M)
    {h₁ h₂ : History} (heq : R.encode h₁ = R.encode h₂)
    (a : Action) (ε : Shock) :
    R.encode (H.successor h₁ a ε) =
      R.encode (H.successor h₂ a ε) := by
  rw [hs.successor_factor h₁ a ε, hs.successor_factor h₂ a ε, heq]

/-- The state compression preserves the complete one-step economic
description: observable and next-state coordinates are both history
independent conditional on the encoded state. -/
theorem one_step_representation_unique
    (R : StateRepresentation History State)
    (H : HistoryDynamics History Action Shock Outcome)
    (M : MarkovDynamics State Action Shock Outcome)
    (hs : IsSufficient R H M)
    {h₁ h₂ : History} (heq : R.encode h₁ = R.encode h₂)
    (a : Action) (ε : Shock) :
    H.observable h₁ = H.observable h₂ ∧
    R.encode (H.successor h₁ a ε) =
      R.encode (H.successor h₂ a ε) :=
  ⟨observable_eq_of_same_state R H M hs heq,
   successor_state_eq_of_same_state R H M hs heq a ε⟩

end CommonDynamicState
