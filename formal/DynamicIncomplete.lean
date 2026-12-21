/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IncompleteNegishi
import ConsumptionFloor
import IncompleteStatePrices

/-!
# Dynamic incomplete markets with changing asset availability (Stage 1044)

The assets open at a date form a set `J`. A portfolio on `J` pays `∑ j ∈ J, v j • d j` across
states. Assets can open or close from one date to the next.

* `span_mono`: opening assets never removes a payoff: the marketed span on `J` lies inside the
  span on any larger set.
* `value_mono`: so the best attainable value of any objective over marketed payoffs weakly rises
  when assets open, and weakly falls when they close.
* `closing_loses` (NEGATIVE): closing an asset can remove a payoff that nothing else replicates.
  With two states and an asset for each, dropping one leaves its payoff out of reach.

Built on earlier stages: Stage 386's `exists_equilibrium_incomplete` (`incomplete_existence_386`):
equilibrium exists with incomplete markets and heterogeneous CRRA, for any fixed asset set.
Stage 390's `exists_equilibrium` (`sequential_390`): a sequential incomplete-markets equilibrium
on an event tree exists for `γ > 1`. Stage 643's `state_prices` (`state_prices_643`): positive
state prices at any household optimum.

**Not claimed here.** Equilibrium when the set of open assets is itself chosen in equilibrium.
-/

namespace DynamicIncomplete

open Finset BigOperators

variable {Ω : Type*}

/-- The payoffs marketed by the assets in `J`. -/
def span (d : ℕ → Ω → ℝ) (J : Finset ℕ) : Set (Ω → ℝ) :=
  {x | ∃ v : ℕ → ℝ, x = ∑ j ∈ J, v j • d j}

theorem span_mono (d : ℕ → Ω → ℝ) {J J' : Finset ℕ} (h : J ⊆ J') : span d J ⊆ span d J' := by
  rintro x ⟨v, rfl⟩
  refine ⟨fun j => if j ∈ J then v j else 0, ?_⟩
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · intro j _ hj; simp [hj]

theorem value_mono (d : ℕ → Ω → ℝ) {J J' : Finset ℕ} (h : J ⊆ J') (V : (Ω → ℝ) → ℝ)
    (hb : BddAbove (V '' span d J')) :
    ∀ x ∈ span d J, V x ≤ sSup (V '' span d J') :=
  fun x hx => le_csSup hb ⟨x, span_mono d h hx, rfl⟩

/-- **Closing an asset can lose a payoff (NEGATIVE).** -/
theorem closing_loses :
    ∃ (d : ℕ → Fin 2 → ℝ), d 1 ∈ span d {0, 1} ∧ d 1 ∉ span d {0} := by
  refine ⟨fun j s => if (j : ℕ) = s.val then 1 else 0, ⟨fun j => if j = 1 then 1 else 0, ?_⟩, ?_⟩
  · funext s; fin_cases s <;> simp
  · rintro ⟨v, hv⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp at h0 h1

/-- Stage 386: equilibrium with incomplete markets and heterogeneous CRRA. -/
alias incomplete_existence_386 := IncompleteNegishi.exists_equilibrium_incomplete
/-- Stage 390: a sequential incomplete-markets equilibrium on an event tree. -/
alias sequential_390 := ConsumptionFloor.exists_equilibrium
/-- Stage 643: positive state prices at any household optimum. -/
alias state_prices_643 := IncompleteStatePrices.state_prices

/-- Composition (fix-brief alias round, PARTIAL integration): `value_mono`
composed with Stage 386's `exists_equilibrium_incomplete`
(`incomplete_existence_386`), applied in the proof, not merely cited.
`sequential_390` and `state_prices_643` remain aliases not used in proofs;
equilibrium when the open asset set is itself chosen remains OPEN. -/
theorem value_incomplete_composition {I Sx J : Type*} [Fintype I] [Fintype Sx]
    [Fintype J] [Nonempty I] [Nonempty Sx] (π : I → Sx → ℝ) (hπ : ∀ i s, 0 < π i s)
    (γ : I → ℝ) (hγ : ∀ i, 0 < γ i) (u : I → ℝ → ℝ)
    (hu : ∀ i c, 0 < c → HasDerivAt (u i) (c ^ (-γ i)) c) (dA : J → Sx → ℝ)
    (e : I → J → ℝ) (he : ∀ i s, 0 < IncompleteNegishi.pay dA (e i) s)
    (d : ℕ → Ω → ℝ) {Jset Jset' : Finset ℕ} (h : Jset ⊆ Jset') (V : (Ω → ℝ) → ℝ)
    (hb : BddAbove (V '' span d Jset')) :
    (∃ ψ : Sx → ℝ, (∀ s, 0 < ψ s) ∧ ∃ θ : I → J → ℝ, ∑ i, θ i = ∑ i, e i ∧
        ∀ i, (∀ s, 0 < IncompleteNegishi.pay dA (θ i) s) ∧
          IncompleteNegishi.cost (IncompleteNegishi.qp ψ dA) (θ i) ≤
            IncompleteNegishi.cost (IncompleteNegishi.qp ψ dA) (e i) ∧
          ∀ θ' : J → ℝ, IncompleteNegishi.cost (IncompleteNegishi.qp ψ dA) θ' ≤
              IncompleteNegishi.cost (IncompleteNegishi.qp ψ dA) (e i) →
            (∀ s, 0 < IncompleteNegishi.pay dA θ' s) →
            IncompleteNegishi.EU (π i) (u i) dA θ' ≤
              IncompleteNegishi.EU (π i) (u i) dA (θ i)) ∧
      ∀ x ∈ span d Jset, V x ≤ sSup (V '' span d Jset') :=
  ⟨incomplete_existence_386 π hπ γ hγ u hu dA e he, value_mono d h V hb⟩

/-- Witness for `value_incomplete_composition`: one household, one state, one
asset, all beliefs, payoffs and endowments `1`, log utility; locally two states,
assets `{0} ⊆ {0, 1}` and the zero objective. Hypotheses checked and the
composition applied. -/
theorem value_incomplete_composition_witness :
    (∀ i s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) i s) ∧
      (∀ i : Fin 1, 0 < (fun _ => (1 : ℝ)) i) ∧
      (∀ i : Fin 1, ∀ c : ℝ, 0 < c →
        HasDerivAt ((fun _ => Real.log) i) (c ^ (-(fun _ => (1 : ℝ)) i)) c) ∧
      (∀ i s : Fin 1, 0 < IncompleteNegishi.pay
        ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ)
        (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) s) ∧
      ({0} : Finset ℕ) ⊆ {0, 1} ∧
      BddAbove ((fun _ : Fin 2 → ℝ => (0 : ℝ)) ''
        span (fun j s => if (j : ℕ) = s.val then (1 : ℝ) else 0) {0, 1}) ∧
      (∃ ψ : Fin 1 → ℝ, (∀ s, 0 < ψ s) ∧ ∃ θ : Fin 1 → Fin 1 → ℝ,
        ∑ i : Fin 1, θ i =
          ∑ i : Fin 1, ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i ∧
        ∀ i, (∀ s, 0 < IncompleteNegishi.pay
            ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) (θ i) s) ∧
          IncompleteNegishi.cost
              (IncompleteNegishi.qp ψ ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ))
              (θ i) ≤
            IncompleteNegishi.cost
              (IncompleteNegishi.qp ψ ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ))
              (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) ∧
          ∀ θ' : Fin 1 → ℝ,
            IncompleteNegishi.cost
                (IncompleteNegishi.qp ψ ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ)) θ' ≤
              IncompleteNegishi.cost
                (IncompleteNegishi.qp ψ ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ))
                (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) →
            (∀ s, 0 < IncompleteNegishi.pay
              ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) θ' s) →
            IncompleteNegishi.EU
                (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) ((fun _ => Real.log) i)
                ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) θ' ≤
              IncompleteNegishi.EU
                (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) ((fun _ => Real.log) i)
                ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) (θ i)) ∧
      ∀ x ∈ span (fun j s => if (j : ℕ) = s.val then (1 : ℝ) else 0) {0},
        (fun _ : Fin 2 → ℝ => (0 : ℝ)) x ≤
          sSup ((fun _ : Fin 2 → ℝ => (0 : ℝ)) ''
            span (fun j s => if (j : ℕ) = s.val then (1 : ℝ) else 0) {0, 1}) := by
  have hπ : ∀ i s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) i s := fun _ _ => by norm_num
  have hγ : ∀ i : Fin 1, 0 < (fun _ => (1 : ℝ)) i := fun _ => by norm_num
  have hu : ∀ i : Fin 1, ∀ c : ℝ, 0 < c →
      HasDerivAt ((fun _ => Real.log) i) (c ^ (-(fun _ => (1 : ℝ)) i)) c :=
    fun _ c hc => by simpa [Real.rpow_neg_one] using Real.hasDerivAt_log hc.ne'
  have he : ∀ i s : Fin 1, 0 < IncompleteNegishi.pay
      ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ)
      (((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i) s :=
    fun _ _ => by simp [IncompleteNegishi.pay]
  have hsub : ({0} : Finset ℕ) ⊆ {0, 1} := by decide
  have hb : BddAbove ((fun _ : Fin 2 → ℝ => (0 : ℝ)) ''
      span (fun j s => if (j : ℕ) = s.val then (1 : ℝ) else 0) {0, 1}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
  exact ⟨hπ, hγ, hu, he, hsub, hb,
    value_incomplete_composition (I := Fin 1) (Sx := Fin 1) (J := Fin 1) (Ω := Fin 2)
      _ hπ _ hγ _ hu _ _ he _ hsub _ hb⟩

/-- NEGATIVE for `value_incomplete_composition`: dropping the named hypothesis
`h` (`Jset ⊆ Jset'`, assets only open) in the same two-state model breaks
`span_mono`/`value_mono`: the span on `{0, 1}` is not inside the span on `{0}`,
as `closing_loses` already records. -/
theorem value_incomplete_composition_NEGATIVE :
    ¬ ({0, 1} : Finset ℕ) ⊆ {0} ∧
      ∃ d : ℕ → Fin 2 → ℝ, ¬ span d {0, 1} ⊆ span d {0} := by
  obtain ⟨d, hmem, hnot⟩ := closing_loses
  exact ⟨by decide, d, fun hsub => hnot (hsub hmem)⟩

end DynamicIncomplete

#print axioms DynamicIncomplete.span_mono
#print axioms DynamicIncomplete.value_mono
#print axioms DynamicIncomplete.closing_loses
#print axioms DynamicIncomplete.incomplete_existence_386
#print axioms DynamicIncomplete.sequential_390
#print axioms DynamicIncomplete.state_prices_643
#print axioms DynamicIncomplete.value_incomplete_composition
#print axioms DynamicIncomplete.value_incomplete_composition_witness
#print axioms DynamicIncomplete.value_incomplete_composition_NEGATIVE
