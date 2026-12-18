/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilityTVCStrong1806
import JointMarketOwnershipBalance1810

/-!
# Connect bridge: Stage 1806 viability/kernel/TVC migrated to the
# Stage 1810 dated path (PARTIAL)

Stage 1806 (`ViabilityTVCStrong1806`) restated the Stage 1803
constructive economy on duplicate `Prim`/`State` types and proved
only a one-step coordinate identification
(`successor_eq_1803`) with Stage 1803. Its path, viability
kernel, boundedness, discounted-shadow TVC and restricted Strong
legs were therefore stated on the duplicate types, not on the
genuine successor path of Stage 1810
(`JointMarketOwnershipBalance1810.path`) in Stage 1803 types.
That duplicate-type migration was a named survivor.

This file closes exactly that migration, and nothing more:

* the primitive/state identifications are inverse to each other
  (round trips both ways), so no coordinate is supplied or lost;
* the one-step identification is upgraded from coordinates to
  equality of successor states, and by induction the Stage 1806
  path is the Stage 1810 path at every date, same primitives,
  same initial state, same dated path;
* viability, the viability kernel (invariance and maximality
  under time-homogeneous primitives), boundedness and
  discounted-shadow TVC are transported to predicates on the
  Stage 1810 path, composing the exact Stage 1806 theorems
  `path_viable`, `kernel_invariant`, `kernel_maximal`,
  `bounded_of_contraction`, `tvc_of_bounded_shadow`;
* the Stage 1806 restricted Strong legs are restated on the
  Stage 1810 path in Stage 1803 functions
  (`restricted_strong_on_1810_path_PARTIAL`), composing
  `ViabilityTVCStrong1806.restricted_strong_PARTIAL`.

Supplied vs derived. Supplied, unchanged from Stage 1806: the
parameter `Restrictions`, the per-date positivity hypotheses
(base, aggregate saving, retained, income), capacity sum
nonzero, `lam < 1`, at least two holders, time homogeneity for
kernel invariance/maximality, and the named contraction / shadow
ratio bounds for boundedness/TVC. None of these is derived from
primitives here. Derived: the path identification itself and
every transported leg at the identified path. Not claimed:
Euler leg (still false at the witness, transported below as a
NEGATIVE on the Stage 1810 path), firm MPL optimisation,
governance menu/ballot derivation, uniform contestability
floor, boundedness/TVC from primitives, general Strong
existence. Counts unchanged: 0 closed-conditional,
2 NEGATIVE-bounded, 10 PARTIAL. No label upgrade.

Four tests. Witness: `witness_concrete` applies the path
identification at the Stage 1806/1803 witness (output `3`,
aggregate saving `3/4`, claim price `1/2`, successor capital
`5/4` on the Stage 1810 path, viable at date one).
NEGATIVE: `euler_and_zero_base_NEGATIVE` drops nothing and
shows the Euler candidate and the zero-base simplex leg still
fail after migration; `base_drop_NEGATIVE` drops the positive
base hypothesis of `path_viable_on_1810` at concrete numbers
and viability of the successor shares fails. Composition:
every headline leg is proved by applying the named Stage 1806
theorem and rewriting by the path identification. Hollow:
the transported predicates are defined from Stage 1803
functions on the Stage 1810 path, not as the Stage 1806
predicates renamed; the iff theorems are the content.
-/

namespace Join1806To1810Path

open Filter Topology

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Inverse of `ViabilityTVCStrong1806.to1803Prim`. -/
def from1803Prim (par : ConstructiveDatedEconomy1803.DatedPrimitives I J) :
    ViabilityTVCStrong1806.Prim I J where
  beta := par.beta
  endowment := par.endowment
  techA := par.techA
  techAc := par.techAc
  delta := par.delta
  deltaC := par.deltaC
  lam := par.lam
  retainedShare := par.retainedShare
  floorRule := par.floorRule
  shock := par.shock
  entryCost := par.entryCost
  sectorTech := par.sectorTech
  capacity := par.capacity
  alpha := par.alpha
  invShareK := par.invShareK

/-- Inverse of `ViabilityTVCStrong1806.to1803State`. -/
def from1803State (z : ConstructiveDatedEconomy1803.DatedState I) :
    ViabilityTVCStrong1806.State I where
  K := z.K
  Kc := z.Kc
  x := z.x

omit [Fintype I] [Fintype J] in
theorem prim_roundtrip (par : ViabilityTVCStrong1806.Prim I J) :
    from1803Prim (ViabilityTVCStrong1806.to1803Prim par) = par := rfl

omit [Fintype I] [Fintype J] in
theorem prim_roundtrip' (par :
    ConstructiveDatedEconomy1803.DatedPrimitives I J) :
    ViabilityTVCStrong1806.to1803Prim (from1803Prim par) = par := rfl

omit [Fintype I] [Fintype J] in
theorem state_roundtrip (z : ViabilityTVCStrong1806.State I) :
    from1803State (ViabilityTVCStrong1806.to1803State z) = z := rfl

omit [Fintype I] [Fintype J] in
theorem state_roundtrip' (z :
    ConstructiveDatedEconomy1803.DatedState I) :
    ViabilityTVCStrong1806.to1803State (from1803State z) = z := rfl

/-- One-step identification upgraded to equality of states,
composing Stage 1806 `successor_eq_1803`. -/
theorem successor_state_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.to1803State
        (ViabilityTVCStrong1806.successor par t z)
      = ConstructiveDatedEconomy1803.successor
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := by
  obtain ⟨hK, hKc, hx⟩ :=
    ViabilityTVCStrong1806.successor_eq_1803 par t z
  exact (ConstructiveDatedEconomy1803.DatedState.mk.injEq
    _ _ _ _ _ _).mpr ⟨hK, hKc, hx⟩

/-- **Path identification.** The Stage 1806 path, read in Stage
1803 types, is the Stage 1810 genuine successor path at the
identified primitives and initial state, at every date. -/
theorem path_eq_1810 [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J)
    (z0 : ViabilityTVCStrong1806.State I) (t : ℕ) :
    ViabilityTVCStrong1806.to1803State
        (ViabilityTVCStrong1806.path par z0 t)
      = JointMarketOwnershipBalance1810.path
          (ViabilityTVCStrong1806.to1803Prim par)
          (ViabilityTVCStrong1806.to1803State z0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show ViabilityTVCStrong1806.to1803State
        (ViabilityTVCStrong1806.successor par t
          (ViabilityTVCStrong1806.path par z0 t)) = _
    rw [successor_state_eq, ih,
      JointMarketOwnershipBalance1810.path_succ]

/-- Viability in Stage 1803 types: nonnegative capitals,
ownership simplex. Same legs as Stage 1806 `Viable`. -/
def Viable1803 (z : ConstructiveDatedEconomy1803.DatedState I) :
    Prop :=
  0 ≤ z.K ∧ 0 ≤ z.Kc ∧ (∀ i, 0 ≤ z.x i) ∧ ∑ i, z.x i = 1

theorem viable_iff (z : ViabilityTVCStrong1806.State I) :
    Viable1803 (ViabilityTVCStrong1806.to1803State z)
      ↔ ViabilityTVCStrong1806.Viable z := Iff.rfl

/-- **Path viability on the Stage 1810 path**, composing Stage
1806 `path_viable`. The positive-base hypothesis is supplied
per date, exactly as in Stage 1806; it is not derived. -/
theorem path_viable_on_1810 [Nonempty I]
    {par : ViabilityTVCStrong1806.Prim I J}
    (h : ViabilityTVCStrong1806.Restrictions par)
    {z0 : ViabilityTVCStrong1806.State I}
    (hz0 : ViabilityTVCStrong1806.Viable z0)
    (hbase : ∀ t, 0 < ViabilityTVCStrong1806.legacyValue par
        (ViabilityTVCStrong1806.path par z0 t)
      + ViabilityTVCStrong1806.retained par t
          (ViabilityTVCStrong1806.path par z0 t)
      + ViabilityTVCStrong1806.aggregateSaving par t
          (ViabilityTVCStrong1806.path par z0 t)) :
    ∀ t, Viable1803 (JointMarketOwnershipBalance1810.path
      (ViabilityTVCStrong1806.to1803Prim par)
      (ViabilityTVCStrong1806.to1803State z0) t) := by
  intro t
  rw [← path_eq_1810 par z0 t]
  exact (viable_iff _).mpr
    (ViabilityTVCStrong1806.path_viable h hz0 hbase t)

/-- Viability kernel on the Stage 1810 path, in Stage 1803
types. -/
def Kernel1803 (par :
    ConstructiveDatedEconomy1803.DatedPrimitives I J) :
    Set (ConstructiveDatedEconomy1803.DatedState I) :=
  {z0 | ∀ t, Viable1803
    (JointMarketOwnershipBalance1810.path par z0 t)}

/-- Kernel membership is the Stage 1806 kernel membership of
the inverse-identified initial state. No state is gained or
lost in migration. -/
theorem kernel1803_iff [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J)
    (z0 : ConstructiveDatedEconomy1803.DatedState I) :
    z0 ∈ Kernel1803 (ViabilityTVCStrong1806.to1803Prim par)
      ↔ from1803State z0 ∈ ViabilityTVCStrong1806.Kernel par := by
  constructor
  · intro hz t
    have h := hz t
    have hpath : JointMarketOwnershipBalance1810.path
        (ViabilityTVCStrong1806.to1803Prim par) z0 t
        = ViabilityTVCStrong1806.to1803State
            (ViabilityTVCStrong1806.path par
              (from1803State z0) t) := by
      rw [path_eq_1810, state_roundtrip']
    rw [hpath] at h
    exact (viable_iff _).mp h
  · intro hz t
    have h := hz t
    have hpath : JointMarketOwnershipBalance1810.path
        (ViabilityTVCStrong1806.to1803Prim par) z0 t
        = ViabilityTVCStrong1806.to1803State
            (ViabilityTVCStrong1806.path par
              (from1803State z0) t) := by
      rw [path_eq_1810, state_roundtrip']
    rw [hpath]
    exact (viable_iff _).mpr h

omit [Fintype I] [Fintype J] in
theorem timeHomogeneous_iff
    (par : ViabilityTVCStrong1806.Prim I J) :
    ViabilityTVCStrong1806.TimeHomogeneous par
      ↔ (∀ t, (ViabilityTVCStrong1806.to1803Prim par).shock t
            = (ViabilityTVCStrong1806.to1803Prim par).shock 0)
        ∧ ∀ t i, (ViabilityTVCStrong1806.to1803Prim par).endowment t i
            = (ViabilityTVCStrong1806.to1803Prim par).endowment 0 i :=
  Iff.rfl

/-- **Kernel invariance on the Stage 1810 path**, composing
Stage 1806 `kernel_invariant` under time-homogeneous
primitives. -/
theorem kernel1803_invariant [Nonempty I]
    {par : ViabilityTVCStrong1806.Prim I J}
    (hh : ViabilityTVCStrong1806.TimeHomogeneous par)
    {z0 : ConstructiveDatedEconomy1803.DatedState I}
    (hz0 : z0 ∈ Kernel1803
      (ViabilityTVCStrong1806.to1803Prim par)) :
    ConstructiveDatedEconomy1803.successor
        (ViabilityTVCStrong1806.to1803Prim par) 0 z0
      ∈ Kernel1803 (ViabilityTVCStrong1806.to1803Prim par) := by
  rw [kernel1803_iff] at hz0 ⊢
  have hsucc : from1803State
      (ConstructiveDatedEconomy1803.successor
        (ViabilityTVCStrong1806.to1803Prim par) 0 z0)
      = ViabilityTVCStrong1806.successor par 0
          (from1803State z0) := by
    have h := successor_state_eq par 0 (from1803State z0)
    rw [state_roundtrip'] at h
    rw [← h, state_roundtrip]
  rw [hsucc]
  exact ViabilityTVCStrong1806.kernel_invariant hh hz0

/-- **Kernel maximality on the Stage 1810 path**, composing
Stage 1806 `kernel_maximal`: every viable set invariant under
the Stage 1803 successor is contained in `Kernel1803`. -/
theorem kernel1803_maximal [Nonempty I]
    {par : ViabilityTVCStrong1806.Prim I J}
    (hh : ViabilityTVCStrong1806.TimeHomogeneous par)
    {S : Set (ConstructiveDatedEconomy1803.DatedState I)}
    (hS : S ⊆ {z | Viable1803 z})
    (hinv : ∀ z ∈ S, ConstructiveDatedEconomy1803.successor
      (ViabilityTVCStrong1806.to1803Prim par) 0 z ∈ S) :
    S ⊆ Kernel1803 (ViabilityTVCStrong1806.to1803Prim par) := by
  intro z0 hz0
  rw [kernel1803_iff]
  apply ViabilityTVCStrong1806.kernel_maximal hh
    (S := from1803State '' S)
  · rintro _ ⟨z, hz, rfl⟩
    exact hS hz
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨ConstructiveDatedEconomy1803.successor
      (ViabilityTVCStrong1806.to1803Prim par) 0 z, hinv z hz, ?_⟩
    have h := successor_state_eq par 0 (from1803State z)
    rw [state_roundtrip'] at h
    rw [← h, state_roundtrip]
  · exact ⟨z0, hz0, rfl⟩

/-- Boundedness on the Stage 1810 path, Stage 1803 types. -/
def Bounded1803 (par :
    ConstructiveDatedEconomy1803.DatedPrimitives I J)
    (z0 : ConstructiveDatedEconomy1803.DatedState I) : Prop :=
  ∃ B : ℝ, ∀ t,
    (JointMarketOwnershipBalance1810.path par z0 t).K ≤ B
    ∧ (JointMarketOwnershipBalance1810.path par z0 t).Kc ≤ B

theorem bounded1803_iff [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J)
    (z0 : ViabilityTVCStrong1806.State I) :
    Bounded1803 (ViabilityTVCStrong1806.to1803Prim par)
        (ViabilityTVCStrong1806.to1803State z0)
      ↔ ViabilityTVCStrong1806.BoundedPath par z0 := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun t => ?_⟩
    have h := hB t
    rw [← path_eq_1810 par z0 t] at h
    exact h
  · rintro ⟨B, hB⟩
    refine ⟨B, fun t => ?_⟩
    rw [← path_eq_1810 par z0 t]
    exact hB t

/-- Discounted-shadow TVC on the Stage 1810 path, in Stage
1803 functions. Separate predicate, not derived. -/
def DiscountedShadowTVC1803 (par :
    ConstructiveDatedEconomy1803.DatedPrimitives I J)
    (z0 : ConstructiveDatedEconomy1803.DatedState I) : Prop :=
  ∀ i, Tendsto (fun t => par.beta i ^ t
    * ConstructiveDatedEconomy1803.claimPrice par t
        (JointMarketOwnershipBalance1810.path par z0 t)
    / ConstructiveDatedEconomy1803.consumption par t
        (JointMarketOwnershipBalance1810.path par z0 t) i)
    atTop (𝓝 0)

omit [Fintype J] in
/-- Claim price agrees under the identification. -/
theorem claimPrice_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.claimPrice par t z
      = ConstructiveDatedEconomy1803.claimPrice
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := rfl

omit [Fintype J] in
/-- Consumption agrees under the identification. -/
theorem consumption_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) (i : I) :
    ViabilityTVCStrong1806.consumption par t z i
      = ConstructiveDatedEconomy1803.consumption
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) i := by
  simp [ViabilityTVCStrong1806.consumption,
    ViabilityTVCStrong1806.savingAmount,
    ViabilityTVCStrong1806.saveRate,
    ViabilityTVCStrong1806.income,
    ViabilityTVCStrong1806.wage,
    ViabilityTVCStrong1806.dividend,
    ViabilityTVCStrong1806.retained,
    ViabilityTVCStrong1806.profit,
    ViabilityTVCStrong1806.output,
    ViabilityTVCStrong1806.to1803Prim,
    ViabilityTVCStrong1806.to1803State,
    ConstructiveDatedEconomy1803.consumption,
    ConstructiveDatedEconomy1803.savingAmount,
    ConstructiveDatedEconomy1803.saveRate,
    ConstructiveDatedEconomy1803.income,
    ConstructiveDatedEconomy1803.nonLabourIncome,
    ConstructiveDatedEconomy1803.wage,
    ConstructiveDatedEconomy1803.labour,
    ConstructiveDatedEconomy1803.dividend,
    ConstructiveDatedEconomy1803.retained,
    ConstructiveDatedEconomy1803.profit,
    ConstructiveDatedEconomy1803.output, add_comm]

theorem tvc1803_iff [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J)
    (z0 : ViabilityTVCStrong1806.State I) :
    DiscountedShadowTVC1803
        (ViabilityTVCStrong1806.to1803Prim par)
        (ViabilityTVCStrong1806.to1803State z0)
      ↔ ViabilityTVCStrong1806.DiscountedShadowTVC par z0 := by
  constructor <;> intro h i
  · have hi := h i
    have heq : (fun t => par.beta i ^ t
        * ViabilityTVCStrong1806.claimPrice par t
            (ViabilityTVCStrong1806.path par z0 t)
        / ViabilityTVCStrong1806.consumption par t
            (ViabilityTVCStrong1806.path par z0 t) i)
        = (fun t =>
          (ViabilityTVCStrong1806.to1803Prim par).beta i ^ t
          * ConstructiveDatedEconomy1803.claimPrice
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t)
          / ConstructiveDatedEconomy1803.consumption
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t) i) := by
      funext t
      rw [← path_eq_1810 par z0 t, claimPrice_eq, consumption_eq]
      rfl
    rw [heq]
    exact hi
  · have hi := h i
    have heq : (fun t =>
          (ViabilityTVCStrong1806.to1803Prim par).beta i ^ t
          * ConstructiveDatedEconomy1803.claimPrice
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t)
          / ConstructiveDatedEconomy1803.consumption
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t) i)
        = (fun t => par.beta i ^ t
        * ViabilityTVCStrong1806.claimPrice par t
            (ViabilityTVCStrong1806.path par z0 t)
        / ViabilityTVCStrong1806.consumption par t
            (ViabilityTVCStrong1806.path par z0 t) i) := by
      funext t
      rw [← path_eq_1810 par z0 t, ← claimPrice_eq,
        ← consumption_eq]
      rfl
    rw [heq]
    exact hi


omit [Fintype J] in
/-- Income, saving, output, investment, sector and active
agree under the identification (same unfolding pattern as
`claimPrice_eq`). -/
theorem income_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) (i : I) :
    ViabilityTVCStrong1806.income par t z i
      = ConstructiveDatedEconomy1803.income
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) i := by
  simp [ViabilityTVCStrong1806.income,
    ViabilityTVCStrong1806.wage,
    ViabilityTVCStrong1806.dividend,
    ViabilityTVCStrong1806.retained,
    ViabilityTVCStrong1806.profit,
    ViabilityTVCStrong1806.output,
    ViabilityTVCStrong1806.to1803Prim,
    ViabilityTVCStrong1806.to1803State,
    ConstructiveDatedEconomy1803.income,
    ConstructiveDatedEconomy1803.nonLabourIncome,
    ConstructiveDatedEconomy1803.wage,
    ConstructiveDatedEconomy1803.labour,
    ConstructiveDatedEconomy1803.dividend,
    ConstructiveDatedEconomy1803.retained,
    ConstructiveDatedEconomy1803.profit,
    ConstructiveDatedEconomy1803.output, add_comm]

omit [Fintype J] in
theorem savingAmount_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) (i : I) :
    ViabilityTVCStrong1806.savingAmount par t z i
      = ConstructiveDatedEconomy1803.savingAmount
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) i := by
  simp [ViabilityTVCStrong1806.savingAmount,
    ViabilityTVCStrong1806.saveRate, income_eq,
    ConstructiveDatedEconomy1803.savingAmount,
    ConstructiveDatedEconomy1803.saveRate,
    ViabilityTVCStrong1806.to1803Prim]

omit [Fintype J] in
theorem aggregateSaving_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.aggregateSaving par t z
      = ConstructiveDatedEconomy1803.aggregateSaving
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := by
  simp [ViabilityTVCStrong1806.aggregateSaving,
    ConstructiveDatedEconomy1803.aggregateSaving,
    savingAmount_eq]

omit [Fintype I] [Fintype J] in
theorem retained_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.retained par t z
      = ConstructiveDatedEconomy1803.retained
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := by
  simp [ViabilityTVCStrong1806.retained,
    ViabilityTVCStrong1806.profit,
    ViabilityTVCStrong1806.output,
    ViabilityTVCStrong1806.to1803Prim,
    ViabilityTVCStrong1806.to1803State,
    ConstructiveDatedEconomy1803.retained,
    ConstructiveDatedEconomy1803.profit,
    ConstructiveDatedEconomy1803.output]

omit [Fintype I] [Fintype J] in
theorem output_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.output par t z
      = ConstructiveDatedEconomy1803.output
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := by
  simp [ViabilityTVCStrong1806.output,
    ViabilityTVCStrong1806.to1803Prim,
    ViabilityTVCStrong1806.to1803State,
    ConstructiveDatedEconomy1803.output]

omit [Fintype J] in
theorem investment_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) :
    ViabilityTVCStrong1806.investment par t z
      = ConstructiveDatedEconomy1803.investment
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) := by
  simp [ViabilityTVCStrong1806.investment,
    ConstructiveDatedEconomy1803.investment,
    aggregateSaving_eq, retained_eq]

omit [Fintype I] in
theorem sector_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J)
    (z : ViabilityTVCStrong1806.State I) (j : J) :
    ViabilityTVCStrong1806.sector par z j
      = ConstructiveDatedEconomy1803.sector
          (ViabilityTVCStrong1806.to1803Prim par)
          (ViabilityTVCStrong1806.to1803State z) j := by
  unfold ViabilityTVCStrong1806.sector
    ConstructiveDatedEconomy1803.sector
  rfl

omit [Fintype J] in
theorem active_eq [Nonempty I]
    (par : ViabilityTVCStrong1806.Prim I J) (t : ℕ)
    (z : ViabilityTVCStrong1806.State I) (j : J) :
    ViabilityTVCStrong1806.active par t z j
      = ConstructiveDatedEconomy1803.active
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State z) j := rfl

/-- **Restricted Strong legs on the Stage 1810 path**, in
Stage 1803 functions, composing Stage 1806
`restricted_strong_PARTIAL` and rewriting by the path
identification. Supplied hypotheses are exactly Stage
1806's; none is derived here. -/
theorem restricted_strong_on_1810_path_PARTIAL [Nonempty I]
    {par : ViabilityTVCStrong1806.Prim I J}
    (h : ViabilityTVCStrong1806.Restrictions par)
    {z0 : ViabilityTVCStrong1806.State I}
    (hz0 : ViabilityTVCStrong1806.Viable z0)
    (hbase : ∀ t, 0 < ViabilityTVCStrong1806.legacyValue par
        (ViabilityTVCStrong1806.path par z0 t)
      + ViabilityTVCStrong1806.retained par t
          (ViabilityTVCStrong1806.path par z0 t)
      + ViabilityTVCStrong1806.aggregateSaving par t
          (ViabilityTVCStrong1806.path par z0 t))
    (hS : ∀ t, 0 < ViabilityTVCStrong1806.aggregateSaving par t
      (ViabilityTVCStrong1806.path par z0 t))
    (hR : ∀ t, 0 < ViabilityTVCStrong1806.retained par t
      (ViabilityTVCStrong1806.path par z0 t))
    (hy : ∀ t i, 0 < ViabilityTVCStrong1806.income par t
      (ViabilityTVCStrong1806.path par z0 t) i)
    (hcap : ∑ j, par.capacity j ≠ 0)
    (hlam : par.lam < 1) (hn : 2 ≤ Fintype.card I) :
    (∀ t, Viable1803 (JointMarketOwnershipBalance1810.path
      (ViabilityTVCStrong1806.to1803Prim par)
      (ViabilityTVCStrong1806.to1803State z0) t))
    ∧ (∀ t i, ConstructiveDatedEconomy1803.consumption
          (ViabilityTVCStrong1806.to1803Prim par) t
          (JointMarketOwnershipBalance1810.path
            (ViabilityTVCStrong1806.to1803Prim par)
            (ViabilityTVCStrong1806.to1803State z0) t) i
        + ConstructiveDatedEconomy1803.savingAmount
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t) i
        = ConstructiveDatedEconomy1803.income
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t) i)
    ∧ (∀ t, (∑ i, ConstructiveDatedEconomy1803.consumption
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t) i)
        + ConstructiveDatedEconomy1803.investment
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t)
        = ConstructiveDatedEconomy1803.output
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t)
          + ∑ i, par.endowment t i)
    ∧ (∀ t, ConstructiveDatedEconomy1803.claimPrice
          (ViabilityTVCStrong1806.to1803Prim par) t
          (JointMarketOwnershipBalance1810.path
            (ViabilityTVCStrong1806.to1803Prim par)
            (ViabilityTVCStrong1806.to1803State z0) t)
        = ConstructiveDatedEconomy1803.aggregateSaving
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t)
          / (ConstructiveDatedEconomy1803.aggregateSaving
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t)
            + ConstructiveDatedEconomy1803.retained
                (ViabilityTVCStrong1806.to1803Prim par) t
                (JointMarketOwnershipBalance1810.path
                  (ViabilityTVCStrong1806.to1803Prim par)
                  (ViabilityTVCStrong1806.to1803State z0) t))
      ∧ ConstructiveDatedEconomy1803.claimPrice
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t) < 1
      ∧ ConstructiveDatedEconomy1803.claimPrice
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t)
          * ConstructiveDatedEconomy1803.investment
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t)
        = ConstructiveDatedEconomy1803.aggregateSaving
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t))
    ∧ (∀ t, ∑ j, ConstructiveDatedEconomy1803.sector
          (ViabilityTVCStrong1806.to1803Prim par)
          (JointMarketOwnershipBalance1810.path
            (ViabilityTVCStrong1806.to1803Prim par)
            (ViabilityTVCStrong1806.to1803State z0) t) j
        = (JointMarketOwnershipBalance1810.path
            (ViabilityTVCStrong1806.to1803Prim par)
            (ViabilityTVCStrong1806.to1803State z0) t).K)
    ∧ (∀ t j, ConstructiveDatedEconomy1803.active
          (ViabilityTVCStrong1806.to1803Prim par) t
          (JointMarketOwnershipBalance1810.path
            (ViabilityTVCStrong1806.to1803Prim par)
            (ViabilityTVCStrong1806.to1803State z0) t) j = true
        ↔ 0 < par.capacity j ∧ par.entryCost j
          ≤ ConstructiveDatedEconomy1803.claimPrice
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t)
            * par.sectorTech j)
    ∧ (∀ t i, (JointMarketOwnershipBalance1810.path
          (ViabilityTVCStrong1806.to1803Prim par)
          (ViabilityTVCStrong1806.to1803State z0) (t + 1)).x i
        < 1)
    ∧ (∀ t i, ∀ R c a : ℝ, 0 < R → 0 < c → 0 < a →
        c + a = ConstructiveDatedEconomy1803.income
            (ViabilityTVCStrong1806.to1803Prim par) t
            (JointMarketOwnershipBalance1810.path
              (ViabilityTVCStrong1806.to1803Prim par)
              (ViabilityTVCStrong1806.to1803State z0) t) i →
        Real.log c + par.beta i * Real.log (R * a)
          ≤ Real.log (ConstructiveDatedEconomy1803.consumption
              (ViabilityTVCStrong1806.to1803Prim par) t
              (JointMarketOwnershipBalance1810.path
                (ViabilityTVCStrong1806.to1803Prim par)
                (ViabilityTVCStrong1806.to1803State z0) t) i)
            + par.beta i
              * Real.log (R
                * ConstructiveDatedEconomy1803.savingAmount
                    (ViabilityTVCStrong1806.to1803Prim par) t
                    (JointMarketOwnershipBalance1810.path
                      (ViabilityTVCStrong1806.to1803Prim par)
                      (ViabilityTVCStrong1806.to1803State z0)
                      t) i)) := by
  obtain ⟨hviable, hbudget, hgoods, hclaim, hsector, hactive,
    hcontest, hopt⟩ :=
    ViabilityTVCStrong1806.restricted_strong_PARTIAL h hz0
      hbase hS hR hy hcap hlam hn
  refine ⟨fun t => ?_, fun t i => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t j => ?_, fun t i => ?_,
    fun t i R c a hR hc ha hbud => ?_⟩
  · rw [← path_eq_1810 par z0 t]
    exact (viable_iff _).mpr (hviable t)
  · rw [← path_eq_1810 par z0 t, ← consumption_eq,
      ← savingAmount_eq, ← income_eq]
    exact hbudget t i
  · rw [← path_eq_1810 par z0 t, ← investment_eq,
      ← output_eq]
    have hsum : (∑ i, ConstructiveDatedEconomy1803.consumption
          (ViabilityTVCStrong1806.to1803Prim par) t
          (ViabilityTVCStrong1806.to1803State
            (ViabilityTVCStrong1806.path par z0 t)) i)
        = ∑ i, ViabilityTVCStrong1806.consumption par t
            (ViabilityTVCStrong1806.path par z0 t) i :=
      Finset.sum_congr rfl fun i _ => (consumption_eq par t _ i).symm
    rw [hsum]
    exact hgoods t
  · obtain ⟨h1, h2, h3⟩ := hclaim t
    rw [← path_eq_1810 par z0 t, ← claimPrice_eq,
      ← aggregateSaving_eq, ← retained_eq, ← investment_eq]
    exact ⟨h1, h2, h3⟩
  · rw [← path_eq_1810 par z0 t]
    have hsum : (∑ j, ConstructiveDatedEconomy1803.sector
          (ViabilityTVCStrong1806.to1803Prim par)
          (ViabilityTVCStrong1806.to1803State
            (ViabilityTVCStrong1806.path par z0 t)) j)
        = ∑ j, ViabilityTVCStrong1806.sector par
            (ViabilityTVCStrong1806.path par z0 t) j :=
      Finset.sum_congr rfl fun j _ => (sector_eq par _ j).symm
    rw [hsum]
    exact hsector t
  · rw [← path_eq_1810 par z0 t, ← active_eq,
      ← claimPrice_eq]
    exact hactive t j
  · rw [← path_eq_1810 par z0 (t + 1)]
    exact hcontest t i
  · rw [← path_eq_1810 par z0 t, ← income_eq] at hbud
    rw [← path_eq_1810 par z0 t, ← consumption_eq,
      ← savingAmount_eq]
    exact hopt t i R c a hR hc ha hbud

/-- **Witness.** Path identification applied at the witness:
Stage 1810 path successor capital `5/4`, viable at date one,
claim price `1/2` and aggregate saving `3/4` in Stage 1803
functions. Composes Stage 1806 `witness_concrete`. -/
theorem witness_concrete :
    (JointMarketOwnershipBalance1810.path
        (ViabilityTVCStrong1806.to1803Prim
          ViabilityTVCStrong1806.witnessPar)
        (ViabilityTVCStrong1806.to1803State
          ViabilityTVCStrong1806.witnessState) 1).K = 5 / 4
    ∧ Viable1803 (JointMarketOwnershipBalance1810.path
        (ViabilityTVCStrong1806.to1803Prim
          ViabilityTVCStrong1806.witnessPar)
        (ViabilityTVCStrong1806.to1803State
          ViabilityTVCStrong1806.witnessState) 1)
    ∧ ConstructiveDatedEconomy1803.claimPrice
        (ViabilityTVCStrong1806.to1803Prim
          ViabilityTVCStrong1806.witnessPar) 0
        (ViabilityTVCStrong1806.to1803State
          ViabilityTVCStrong1806.witnessState) = 1 / 2
    ∧ ConstructiveDatedEconomy1803.aggregateSaving
        (ViabilityTVCStrong1806.to1803Prim
          ViabilityTVCStrong1806.witnessPar) 0
        (ViabilityTVCStrong1806.to1803State
          ViabilityTVCStrong1806.witnessState) = 3 / 4 := by
  obtain ⟨-, hS, -, hph, hK, -, hviable⟩ :=
    ViabilityTVCStrong1806.witness_concrete
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← path_eq_1810]
    exact hK
  · rw [← path_eq_1810]
    exact (viable_iff _).mpr hviable
  · rw [← claimPrice_eq]
    exact hph
  · have hsave : ViabilityTVCStrong1806.aggregateSaving
        ViabilityTVCStrong1806.witnessPar 0
        ViabilityTVCStrong1806.witnessState
        = ConstructiveDatedEconomy1803.aggregateSaving
            (ViabilityTVCStrong1806.to1803Prim
              ViabilityTVCStrong1806.witnessPar) 0
            (ViabilityTVCStrong1806.to1803State
              ViabilityTVCStrong1806.witnessState) := by
      simp [ViabilityTVCStrong1806.aggregateSaving,
        ViabilityTVCStrong1806.savingAmount,
        ViabilityTVCStrong1806.saveRate,
        ViabilityTVCStrong1806.income,
        ViabilityTVCStrong1806.wage,
        ViabilityTVCStrong1806.dividend,
        ViabilityTVCStrong1806.retained,
        ViabilityTVCStrong1806.profit,
        ViabilityTVCStrong1806.output,
        ViabilityTVCStrong1806.to1803Prim,
        ViabilityTVCStrong1806.to1803State,
        ConstructiveDatedEconomy1803.aggregateSaving,
        ConstructiveDatedEconomy1803.savingAmount,
        ConstructiveDatedEconomy1803.saveRate,
        ConstructiveDatedEconomy1803.income,
        ConstructiveDatedEconomy1803.nonLabourIncome,
        ConstructiveDatedEconomy1803.wage,
        ConstructiveDatedEconomy1803.labour,
        ConstructiveDatedEconomy1803.dividend,
        ConstructiveDatedEconomy1803.retained,
        ConstructiveDatedEconomy1803.profit,
        ConstructiveDatedEconomy1803.output, add_comm]
    rw [← hsave]
    exact hS

/-- **NEGATIVE after migration.** The Euler candidate still
fails at the witness (Stage 1806 `euler_candidate_NEGATIVE`,
values `c₁ = 15/8` against `3/2`), and the zero issuance base
still leaves the simplex (Stage 1806 `zero_base_NEGATIVE`).
Migration derives neither leg. -/
theorem euler_and_zero_base_NEGATIVE :
    ¬ ViabilityTVCStrong1806.EulerCandidate
        ViabilityTVCStrong1806.witnessPar
        ViabilityTVCStrong1806.witnessState
    ∧ (∑ _i : Fin 1, CanonicalJointTuple.postIssuanceShares 0
        (1 / 2) (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) _i) ≠ 1 :=
  ⟨ViabilityTVCStrong1806.euler_candidate_NEGATIVE,
    ViabilityTVCStrong1806.zero_base_NEGATIVE⟩

/-- **NEGATIVE, positive-base hypothesis dropped.** At zero
legacy base, zero retained and zero saving amounts, successor
shares sum to `0`, not `1`: viability of the successor is
false, so the supplied per-date base hypothesis in
`path_viable_on_1810` is load-bearing. Concrete numbers:
`postIssuanceShares 0 (1/2) 0 x` is identically `0`. -/
theorem base_drop_NEGATIVE :
    (∀ i : Fin 2, CanonicalJointTuple.postIssuanceShares 0
        (1 / 2) (fun _ => (0 : ℝ)) ![1 / 2, 1 / 2] i = 0)
    ∧ ¬ (∑ i : Fin 2, CanonicalJointTuple.postIssuanceShares 0
        (1 / 2) (fun _ => (0 : ℝ)) ![1 / 2, 1 / 2] i = 1) := by
  refine ⟨fun i => by
    simp [CanonicalJointTuple.postIssuanceShares], ?_⟩
  simp [CanonicalJointTuple.postIssuanceShares]

end Join1806To1810Path

#print axioms Join1806To1810Path.path_eq_1810
#print axioms Join1806To1810Path.path_viable_on_1810
#print axioms Join1806To1810Path.kernel1803_invariant
#print axioms Join1806To1810Path.kernel1803_maximal
#print axioms Join1806To1810Path.bounded1803_iff
#print axioms Join1806To1810Path.tvc1803_iff
#print axioms Join1806To1810Path.restricted_strong_on_1810_path_PARTIAL
#print axioms Join1806To1810Path.witness_concrete
#print axioms Join1806To1810Path.euler_and_zero_base_NEGATIVE
#print axioms Join1806To1810Path.base_drop_NEGATIVE
