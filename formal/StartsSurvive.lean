/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilityForever
import CompleteLoopOutOfOrder

/-!
# Which starts survive, with the proof checked

Reconciliation against main `49bf9c62`. Already on main:
`ViabilityForever.viable_forever_iff_cumulative` (forever-viability
as cumulative conditions), `reserve_criterion` (the exact reserve),
`infinite_kernel_characterised` (the infinite kernel as floor,
non-negative goods stock and reserve covering every prefix deficit;
empty when deficits are unbounded), and `deficit_boundary_cases`
(summable deficits succeed at reserve exactly `2`, harmonic
deficits defeat every finite reserve). In the vote core itself,
`CompleteLoopOutOfOrder.survives_iff` already says which
institutional starts survive when shocks take no money and raise
no cost: cap above the cost of administration, or cap equal to it
with a full stock at the start.

This module is only the start-by-start reading of those results,
checked on named starts. A start survives when it lies in the
infinite kernel. Exact reuse, applied in proofs:
`ViabilityForever.infinite_kernel_characterised`,
`reserve_criterion` and `deficit_boundary_cases`.

**Status: PARTIAL.** The dated net flow `f` and the floor `B` are
supplied, and the core reading is the landed `survives_iff` under
its no-money-no-cost shocks. Which starts survive when shocks
take the stock or raise the cost again and again, with the flow
derived from the core equilibrium, is not claimed and remains
OPEN.
-/

namespace StartsSurvive

open Finset ViabilityForever

variable {S : Type*} {f : ℕ → ℝ} {B : ℝ}

/-- **Which starts survive.** A start survives for ever exactly
when its capacity is at or above the floor, its goods stock is
non-negative, and its reserve covers the cumulative net flow at
every date. -/
theorem survives_iff (x : ComputeSystemViability.SystemState S) :
    x ∈ InfiniteKernel f B ↔
      B ≤ x.Kc ∧ 0 ≤ x.K ∧
        ∀ t, 0 ≤ x.reserve + ∑ s ∈ Finset.range t, f s :=
  (infinite_kernel_characterised (B := B) f).1 x

/-- When the prefix deficits are bounded, the reserve condition is
one number: the reserve is at least the supremum prefix deficit.
That number is the least reserve with which a start above the
floor survives. -/
theorem survives_iff_reserve
    (hbdd : BddAbove
      (Set.range fun t => -(∑ s ∈ Finset.range t, f s)))
    (x : ComputeSystemViability.SystemState S) :
    x ∈ InfiniteKernel f B ↔
      B ≤ x.Kc ∧ 0 ≤ x.K ∧ prefixDeficit f ≤ x.reserve :=
  (infinite_kernel_characterised (B := B) f).2.1 hbdd x

/-- A start above the floor with reserve exactly the supremum
prefix deficit survives, when the deficits are bounded. -/
theorem least_reserve_survives
    (hbdd : BddAbove
      (Set.range fun t => -(∑ s ∈ Finset.range t, f s)))
    (x : ComputeSystemViability.SystemState S)
    (hfloor : B ≤ x.Kc) (hgoods : 0 ≤ x.K)
    (hreserve : x.reserve = prefixDeficit f) :
    x ∈ InfiniteKernel f B :=
  (survives_iff_reserve hbdd x).2 ⟨hfloor, hgoods, hreserve.ge⟩

/-- Any smaller reserve fails at some date one can point to: the
cumulative net flow first falls below minus the reserve. This is
`reserve_criterion` read in the failing direction. -/
theorem smaller_reserve_fails (R : ℝ) (hR : R < prefixDeficit f)
    (hbdd : BddAbove
      (Set.range fun t => -(∑ s ∈ Finset.range t, f s))) :
    ∃ t, R + ∑ s ∈ Finset.range t, f s < 0 := by
  by_contra hnone
  push_neg at hnone
  have h := ((reserve_criterion f R).1 hnone).2
  linarith

/-- When the prefix deficits are unbounded, no start survives, at
any reserve: the infinite kernel is empty. -/
theorem unbounded_no_start_survives
    (hunbdd : ¬ BddAbove
      (Set.range fun t => -(∑ s ∈ Finset.range t, f s))) :
    InfiniteKernel (S := S) f B = ∅ :=
  (infinite_kernel_characterised (B := B) f).2.2.1 hunbdd

/-- A surviving start still survives one date on, with the reserve
moved by that date's net flow and the flow shifted. -/
theorem survives_next (x : ComputeSystemViability.SystemState S)
    (hx : x ∈ InfiniteKernel f B) :
    { x with reserve := x.reserve + f 0 }
      ∈ InfiniteKernel (fun t => f (t + 1)) B :=
  (infinite_kernel_characterised (B := B) f).2.2.2 x hx

/-- Witness, checked on numbers: deficits `-(1/2)^s`, floor `4`.
The start with capacity `4`, no goods stock and reserve `2`
survives, because `prefixDeficit` of that flow is exactly `2`
(`deficit_boundary_cases`, applied). -/
theorem witness_survives :
    (⟨4, 0, 2, ()⟩ : ComputeSystemViability.SystemState Unit)
      ∈ InfiniteKernel (fun s => (-(1 / 2 : ℝ) ^ s)) 4 := by
  have hdef := deficit_boundary_cases
  rw [survives_iff]
  refine ⟨le_rfl, le_rfl, fun t => ?_⟩
  exact hdef.1 t

/-- NEGATIVE, dropping the reserve floor: the same start with
reserve `1` instead of `2` does not survive. At date `2` the
cumulative flow is `-(1 + 1/2)`, so reserve plus flow is `-1/2`. -/
theorem reserve_one_NEGATIVE :
    (⟨4, 0, 1, ()⟩ : ComputeSystemViability.SystemState Unit)
      ∉ InfiniteKernel (fun s => (-(1 / 2 : ℝ) ^ s)) 4 := by
  rw [survives_iff]
  rintro ⟨-, -, h⟩
  have h2 := h 2
  norm_num [Finset.sum_range_succ] at h2

/-- NEGATIVE, dropping the capacity floor: a start below the floor
does not survive however large its reserve is. Capacity `3`,
floor `4`, reserve `100`, same flow. -/
theorem below_floor_NEGATIVE :
    (⟨3, 0, 100, ()⟩ : ComputeSystemViability.SystemState Unit)
      ∉ InfiniteKernel (fun s => (-(1 / 2 : ℝ) ^ s)) 4 := by
  rw [survives_iff]
  rintro ⟨h, -, -⟩
  norm_num at h

/-- **The core reading, reused.** Which institutional starts
survive in the vote core, when shocks take no money and raise no
cost (`CompleteLoopOutOfOrder.survives_iff`, applied): some levy
rule under the cap `L` has the institution in order from some date
on for good exactly when the cap is above the cost of
administration, or equal to it with a full stock at the start.
Nothing else about the start counts. -/
theorem core_start_survives_iff {St : Type*} [Nonempty St]
    {e : St → InstitutionalAccessControl.Disturbance}
    {x0 y : InstitutionalAccessControl.InstitutionalState}
    (hx0 : InstitutionalAccessControl.InstitutionalViability x0)
    (hy : CompleteLoopRepairRisk.SameCharter x0 y)
    (hs : ∀ s, e s ≠ InstitutionalAccessControl.Disturbance.budgetCut ∧
      e s ≠ InstitutionalAccessControl.Disturbance.costSurge)
    (L : ℕ) :
    (∃ g : CompleteLoopRepairRisk.LevyRule St,
      (∀ h x, g h x ≤ L) ∧
      ∃ T, ∀ h : List St, T < h.length →
        InstitutionalAccessControl.InstitutionalViability
          (CompleteLoopOutOfOrder.startAt e x0 y g h)) ↔
    InstitutionalAccessControl.adminCost y < L ∨
      (InstitutionalAccessControl.adminCost y = L ∧
        InstitutionalAccessControl.adminCost y ≤ y.budget) :=
  CompleteLoopOutOfOrder.survives_iff hx0 hy hs L

/-- A cap above the cost of administration is enough, whatever
the stock at the start. -/
theorem core_start_cap_above_cost_survives {St : Type*} [Nonempty St]
    {e : St → InstitutionalAccessControl.Disturbance}
    {x0 y : InstitutionalAccessControl.InstitutionalState}
    (hx0 : InstitutionalAccessControl.InstitutionalViability x0)
    (hy : CompleteLoopRepairRisk.SameCharter x0 y)
    (hs : ∀ s, e s ≠ InstitutionalAccessControl.Disturbance.budgetCut ∧
      e s ≠ InstitutionalAccessControl.Disturbance.costSurge)
    {L : ℕ} (hL : InstitutionalAccessControl.adminCost y < L) :
    ∃ g : CompleteLoopRepairRisk.LevyRule St,
      (∀ h x, g h x ≤ L) ∧
      ∃ T, ∀ h : List St, T < h.length →
        InstitutionalAccessControl.InstitutionalViability
          (CompleteLoopOutOfOrder.startAt e x0 y g h) :=
  (core_start_survives_iff hx0 hy hs L).2 (Or.inl hL)

/-- NEGATIVE at the boundary: cap equal to the cost and a stock
below the cost at the start. No levy rule under the cap brings
the institution in order for good. -/
theorem core_start_cap_eq_cost_short_NEGATIVE {St : Type*}
    [Nonempty St]
    {e : St → InstitutionalAccessControl.Disturbance}
    {x0 y : InstitutionalAccessControl.InstitutionalState}
    (hx0 : InstitutionalAccessControl.InstitutionalViability x0)
    (hy : CompleteLoopRepairRisk.SameCharter x0 y)
    (hs : ∀ s, e s ≠ InstitutionalAccessControl.Disturbance.budgetCut ∧
      e s ≠ InstitutionalAccessControl.Disturbance.costSurge)
    {L : ℕ} (hL : InstitutionalAccessControl.adminCost y = L)
    (hshort : y.budget < InstitutionalAccessControl.adminCost y) :
    ¬ ∃ g : CompleteLoopRepairRisk.LevyRule St,
      (∀ h x, g h x ≤ L) ∧
      ∃ T, ∀ h : List St, T < h.length →
        InstitutionalAccessControl.InstitutionalViability
          (CompleteLoopOutOfOrder.startAt e x0 y g h) := by
  intro h
  rcases (core_start_survives_iff hx0 hy hs L).1 h with h1 | ⟨-, h2⟩
  · omega
  · omega

end StartsSurvive

#print axioms StartsSurvive.survives_iff
#print axioms StartsSurvive.survives_iff_reserve
#print axioms StartsSurvive.least_reserve_survives
#print axioms StartsSurvive.smaller_reserve_fails
#print axioms StartsSurvive.unbounded_no_start_survives
#print axioms StartsSurvive.witness_survives
#print axioms StartsSurvive.reserve_one_NEGATIVE
#print axioms StartsSurvive.below_floor_NEGATIVE
#print axioms StartsSurvive.core_start_survives_iff
#print axioms StartsSurvive.core_start_cap_eq_cost_short_NEGATIVE
