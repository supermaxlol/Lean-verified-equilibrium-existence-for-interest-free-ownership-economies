import CommonDynamicState
import Mathlib

/-!
# Probabilistic sufficiency for the common economic state

The deterministic sufficiency theorem in CommonDynamicState identifies the
successor represented state for each fixed shock. This module adds the
probability-law condition needed for a genuine Markov representation:
the conditional shock law must itself factor through the encoded state.

It then proves equality of induced next-state probabilities for histories
with the same encoded state. No independence assumption is made.
-/

noncomputable section
open scoped BigOperators

namespace CommonMarkovStateCorrespondence

variable {History State Action Shock Outcome : Type*}
variable [Fintype Shock]

/-- A history-dependent conditional law of the next shock. -/
structure HistoryShockLaw (History Shock : Type*) where
  prob : History → Shock → ℝ

/-- A state-dependent conditional law of the next shock. -/
structure MarkovShockLaw (State Shock : Type*) where
  prob : State → Shock → ℝ

/-- The conditional shock law is represented by the encoded current state. -/
structure ShockLawFactorsThrough
    (R : CommonDynamicState.StateRepresentation History State)
    (H : HistoryShockLaw History Shock)
    (K : MarkovShockLaw State Shock) : Prop where
  factor :
    ∀ h ε, H.prob h ε = K.prob (R.encode h) ε

/-- Probability assigned to a successor state by the Markov representation,
given a current state and action. -/
def nextStateMass
    (M : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (K : MarkovShockLaw State Shock)
    (s : State) (a : Action) (s' : State) : ℝ :=
  ∑ ε, if M.successor s a ε = s' then K.prob s ε else 0

/-- Probability assigned to a represented successor state from a history.
The shock law is the history's actual conditional law; the successor map
is the represented Markov transition. -/
def historyNextStateMass
    (R : CommonDynamicState.StateRepresentation History State)
    (M : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (H : HistoryShockLaw History Shock)
    (h : History) (a : Action) (s' : State) : ℝ :=
  ∑ ε, if M.successor (R.encode h) a ε = s' then H.prob h ε else 0

/-- If the conditional shock law factors through the encoded state, the
history-induced successor distribution is exactly the Markov kernel's
successor distribution. -/
theorem historyNextStateMass_eq_markov
    (R : CommonDynamicState.StateRepresentation History State)
    (M : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (H : HistoryShockLaw History Shock)
    (K : MarkovShockLaw State Shock)
    (hK : ShockLawFactorsThrough R H K)
    (h : History) (a : Action) (s' : State) :
    historyNextStateMass R M H h a s' =
      nextStateMass M K (R.encode h) a s' := by
  unfold historyNextStateMass nextStateMass
  apply Finset.sum_congr rfl
  intro ε _
  rw [hK.factor h ε]

/-- Histories with the same encoded state induce identical conditional
distributions over represented successor states, provided the shock law
factors through that state. -/
theorem history_next_distribution_eq_of_same_state
    (R : CommonDynamicState.StateRepresentation History State)
    (M : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (H : HistoryShockLaw History Shock)
    (K : MarkovShockLaw State Shock)
    (hK : ShockLawFactorsThrough R H K)
    {h₁ h₂ : History}
    (heq : R.encode h₁ = R.encode h₂)
    (a : Action) (s' : State) :
    historyNextStateMass R M H h₁ a s' =
      historyNextStateMass R M H h₂ a s' := by
  rw [historyNextStateMass_eq_markov R M H K hK h₁ a s',
      historyNextStateMass_eq_markov R M H K hK h₂ a s', heq]

/-- A sufficient-state certificate combines deterministic transition
factorisation, observable factorisation, and probabilistic shock-law
factorisation. -/
structure ProbabilisticStateSufficient
    (R : CommonDynamicState.StateRepresentation History State)
    (HD : CommonDynamicState.HistoryDynamics History Action Shock Outcome)
    (MD : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (H : HistoryShockLaw History Shock)
    (K : MarkovShockLaw State Shock) : Prop where
  deterministic :
    CommonDynamicState.IsSufficient R HD MD
  shockLaw : ShockLawFactorsThrough R H K

/-- The complete probabilistic sufficiency certificate implies that
histories with the same state have the same represented next-state law. -/
theorem probabilistic_sufficiency_implies_same_next_law
    (R : CommonDynamicState.StateRepresentation History State)
    (HD : CommonDynamicState.HistoryDynamics History Action Shock Outcome)
    (MD : CommonDynamicState.MarkovDynamics State Action Shock Outcome)
    (H : HistoryShockLaw History Shock)
    (K : MarkovShockLaw State Shock)
    (hs : ProbabilisticStateSufficient R HD MD H K)
    {h₁ h₂ : History}
    (heq : R.encode h₁ = R.encode h₂)
    (a : Action) (s' : State) :
    historyNextStateMass R MD H h₁ a s' =
      historyNextStateMass R MD H h₂ a s' :=
  history_next_distribution_eq_of_same_state R MD H K hs.shockLaw heq a s'

end CommonMarkovStateCorrespondence

#print axioms CommonMarkovStateCorrespondence.historyNextStateMass_eq_markov
#print axioms CommonMarkovStateCorrespondence.history_next_distribution_eq_of_same_state
#print axioms CommonMarkovStateCorrespondence.probabilistic_sufficiency_implies_same_next_law
