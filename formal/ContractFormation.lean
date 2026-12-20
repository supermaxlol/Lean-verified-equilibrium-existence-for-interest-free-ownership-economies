/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EscrowDispatcher
import EscPrimitives

/-!
# Contract formation, consent and enforceable terms (Stage 1065)

A contract forms from an offer and an acceptance. The proposer must be one of the two parties, the
acceptor must be the other party, the accepted terms must be the offered terms, and the terms must
be enforceable: distinct parties and a positive amount.

* `forms_both_consent`: a formed contract was proposed by one party and accepted by the other, so
  both parties consented.
* `no_self_acceptance`: no one forms a contract by accepting their own offer.
* `third_party_no_form`: an acceptance by someone who is not a party forms nothing.
* `mismatch_no_form`: accepting different terms forms nothing.
* `forms_enforceable`: every formed contract has distinct parties and a positive amount.
* `forms_example`: an offer by the payer, accepted on the same terms by the payee, forms the
  contract when the parties differ and the amount is positive.

Built on earlier stages: `escrow_consent` is the escrow dispatcher's `accepted_sound`. An escrow
event the dispatcher accepts is a guarded step, so its consent check held. Formation here asks the
same of a contract: no step without the consent of the party it binds.

**Not claimed here.** Capacity, coercion, or legal or Shariah validity. Authentication of who made
an offer or an acceptance.
-/

namespace ContractFormation

open EscPrimitives

variable {P K : Type*} [DecidableEq P]

/-- An offer: the proposer and the terms. -/
structure Offer (P K : Type*) where
  proposer : P
  terms : Contract P K

/-- An acceptance: who accepts and the terms accepted. -/
structure Acceptance (P K : Type*) where
  acceptor : P
  terms : Contract P K

/-- Enforceable terms: distinct parties and a positive amount. -/
def Enforceable (c : Contract P K) : Prop := c.payer ≠ c.payee ∧ 0 < c.amount

/-- The other party to `c`, seen from `p`. -/
def other (c : Contract P K) (p : P) : P := if p = c.payer then c.payee else c.payer

/-- Formation. -/
def Forms (o : Offer P K) (a : Acceptance P K) : Prop :=
  (o.proposer = o.terms.payer ∨ o.proposer = o.terms.payee) ∧
    a.acceptor = other o.terms o.proposer ∧ a.terms = o.terms ∧ Enforceable o.terms

theorem forms_both_consent {o : Offer P K} {a : Acceptance P K} (h : Forms o a) :
    (o.proposer = o.terms.payer ∧ a.acceptor = o.terms.payee) ∨
      (o.proposer = o.terms.payee ∧ a.acceptor = o.terms.payer) := by
  obtain ⟨hp, ha, -, hne, -⟩ := h
  rcases hp with hp | hp
  · left; exact ⟨hp, by rw [ha]; simp [other, hp]⟩
  · right
    have : o.proposer ≠ o.terms.payer := hp ▸ fun h => hne h.symm
    exact ⟨hp, by rw [ha]; simp [other, this]⟩

theorem no_self_acceptance {o : Offer P K} {a : Acceptance P K} (h : Forms o a) :
    a.acceptor ≠ o.proposer := by
  have hne := h.2.2.2.1
  rcases forms_both_consent h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact fun e => hne e.symm
  · rw [h1, h2]; exact hne

theorem third_party_no_form {o : Offer P K} {a : Acceptance P K}
    (h1 : a.acceptor ≠ o.terms.payer) (h2 : a.acceptor ≠ o.terms.payee) : ¬ Forms o a := by
  intro h
  rcases forms_both_consent h with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact h2 h'
  · exact h1 h'

theorem mismatch_no_form {o : Offer P K} {a : Acceptance P K} (h : a.terms ≠ o.terms) :
    ¬ Forms o a := fun hf => h hf.2.2.1

theorem forms_enforceable {o : Offer P K} {a : Acceptance P K} (h : Forms o a) :
    Enforceable o.terms ∧ Enforceable a.terms := by
  rw [h.2.2.1]; exact ⟨h.2.2.2, h.2.2.2⟩

theorem forms_example (c : Contract P K) (hne : c.payer ≠ c.payee) (hpos : 0 < c.amount) :
    Forms ⟨c.payer, c⟩ ⟨c.payee, c⟩ :=
  ⟨Or.inl rfl, by simp [other], rfl, hne, hpos⟩

/-- Escrow dispatcher: an accepted event is a step whose consent check held. -/
alias escrow_consent := EscrowDispatcher.accepted_sound

/-- Composition (fix-brief alias round, PARTIAL integration): `forms_both_consent`
composed with the escrow dispatcher's `accepted_sound` (`escrow_consent`),
applied in the proof, not merely cited. A formed contract has both parties'
consent, and an accepted escrow event is a guarded step. -/
theorem forms_escrow_composition {A : Type*} [Fintype A] [DecidableEq A]
    (T : IntegerEscrow.Terms A) (consent settled : A → ℕ → ℕ → Prop)
    (cc sc : A → ℕ → ℕ → Bool)
    (hc : ∀ a n r, cc a n r = true → consent a n r)
    (hs : ∀ a n r, sc a n r = true → settled a n r)
    (s : IntegerEscrow.State A) (e : EscrowDispatcher.Event A)
    (ha : (EscrowDispatcher.dispatch T cc sc s e).accepted = true)
    {o : Offer P K} {a : Acceptance P K} (hf : Forms o a) :
    ((o.proposer = o.terms.payer ∧ a.acceptor = o.terms.payee) ∨
      (o.proposer = o.terms.payee ∧ a.acceptor = o.terms.payer)) ∧
      IntegerEscrow.Step T consent settled s
        (EscrowDispatcher.dispatch T cc sc s e).state :=
  ⟨forms_both_consent hf, escrow_consent T consent settled cc sc hc hs s e ha⟩

/-- Witness for `forms_escrow_composition`: the contract `0 → 1` of amount `7`
offered by `0` and accepted by `1`, and a one-actor escrow whose clock ticks
from `0` to `1` and is accepted; hypotheses checked and the composition
applied. -/
theorem forms_escrow_composition_witness :
    ∃ (T : IntegerEscrow.Terms (Fin 1)) (s : IntegerEscrow.State (Fin 1)),
      Forms (⟨0, ⟨0, 1, true, 7⟩⟩ : Offer (Fin 2) Bool)
          (⟨1, ⟨0, 1, true, 7⟩⟩ : Acceptance (Fin 2) Bool) ∧
        (EscrowDispatcher.dispatch T (fun _ _ _ => true) (fun _ _ _ => true) s
          (.tick 1)).accepted = true ∧
        ((0 = (0 : Fin 2) ∧ 1 = 1) ∨ (0 = 1 ∧ 1 = (0 : Fin 2))) ∧
        IntegerEscrow.Step T (fun _ _ _ => True) (fun _ _ _ => True) s
          (EscrowDispatcher.dispatch T (fun _ _ _ => true) (fun _ _ _ => true) s
            (.tick 1)).state := by
  refine ⟨⟨1, one_pos, 1, one_pos, 0, 0, 0, 0, le_refl 0, 0, 0, 0, 0⟩,
    ⟨⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩, .collecting, ∅, ∅, 0, ∅, ∅, 0⟩, ?_, ?_, ?_⟩
  · exact forms_example (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool) (by decide)
      (by norm_num)
  · exact (EscrowDispatcher.accepted_iff_guard _ _ _ _ _).2 (Nat.zero_le 1)
  · obtain ⟨hconsent, hstep⟩ := forms_escrow_composition
      (⟨1, one_pos, 1, one_pos, 0, 0, 0, 0, le_refl 0, 0, 0, 0, 0⟩ :
        IntegerEscrow.Terms (Fin 1))
      (fun _ _ _ => True) (fun _ _ _ => True)
      (fun _ _ _ => true) (fun _ _ _ => true)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (⟨⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩, .collecting, ∅, ∅, 0, ∅, ∅, 0⟩ :
        IntegerEscrow.State (Fin 1))
      (.tick 1)
      (by exact (EscrowDispatcher.accepted_iff_guard _ _ _ _ _).2 (Nat.zero_le 1))
      (forms_example (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool) (by decide)
        (by norm_num))
    exact ⟨by simpa using hconsent, hstep⟩

/-- NEGATIVE for `forms_escrow_composition`: dropping the named hypothesis
`hf` (`Forms o a`) breaks the consent conclusion in the same model: the payer
`0` accepting their own offer gives neither consent pattern, although the
escrow tick is still accepted. -/
theorem forms_escrow_composition_NEGATIVE :
    ∃ (T : IntegerEscrow.Terms (Fin 1)) (s : IntegerEscrow.State (Fin 1)),
      (EscrowDispatcher.dispatch T (fun _ _ _ => true) (fun _ _ _ => true) s
          (.tick 1)).accepted = true ∧
        ¬ ((0 = (0 : Fin 2) ∧ 0 = 1) ∨ (0 = 1 ∧ 0 = (0 : Fin 2))) := by
  refine ⟨⟨1, one_pos, 1, one_pos, 0, 0, 0, 0, le_refl 0, 0, 0, 0, 0⟩,
    ⟨⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩, .collecting, ∅, ∅, 0, ∅, ∅, 0⟩, ?_, by decide⟩
  exact (EscrowDispatcher.accepted_iff_guard _ _ _ _ _).2 (Nat.zero_le 1)

end ContractFormation

#print axioms ContractFormation.forms_both_consent
#print axioms ContractFormation.no_self_acceptance
#print axioms ContractFormation.third_party_no_form
#print axioms ContractFormation.mismatch_no_form
#print axioms ContractFormation.forms_enforceable
#print axioms ContractFormation.forms_example
#print axioms ContractFormation.escrow_consent
#print axioms ContractFormation.forms_escrow_composition
#print axioms ContractFormation.forms_escrow_composition_witness
#print axioms ContractFormation.forms_escrow_composition_NEGATIVE
