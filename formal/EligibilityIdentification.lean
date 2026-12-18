/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilityTVCStrong1806
import FirmEntryContestability1805

/-!
# Duplicate identification: eligibility / entry cover

Status: PARTIAL (identification bridge only; no stage, no label
upgrade, residual counts unchanged 0 / 2 / 10).

Registry `ELI-3` (entry cover eligibility). Stage 1806
(`ViabilityTVCStrong1806`) restates Stage 1803's whole dated
economy over duplicated types `Prim`/`State` (saving rerun,
mechanism sprint) and already bridges the successor coordinates
(`successor_eq_1803` via `to1803Prim`/`to1803State`). What it
does *not* bridge is the eligibility leg: `active`, `claimPrice`
and `sector` exist in both modules under the same names. This
file proves they are the same objects under the existing
identification, so Stage 1805's exact activity characterisation
(`active_iff`: active iff positive capacity and cover) applies
verbatim to Stage 1806's `active`. That is the highest-leverage
eligibility identification available: after it, the 1806 copies
of `active`/`claimPrice`/`sector` (and, by the same argument,
the other restated coordinates) are deprecable aliases, not
second definitions. Downstream cone at head `3eb47ed`:
`ViabilityTVCStrong1806` has 0 importers, `ConstructiveDatedEconomy1803`
has 4 direct / 9 transitive importers, `FirmEntryContestability1805`
2 direct / 5 transitive — deprecation touches no downstream
module if done by aliasing inside 1806.

Four tests: (1) witness at Stage 1806's `witnessPar`/
`witnessState`; (2) NEGATIVE: dropping positive capacity makes
the sector inactive however good the cover, and dropping cover
makes a positive-capacity sector inactive — both hypotheses of
`active_iff` are load-bearing after transport; (3) composition:
`active_iff_1806` reuses `FirmEntryContestability1805.active_iff`
through the identification, it does not reprove it; (4) hollow
test: conclusions equate independently defined functions in two
modules / characterise 1806 activity by 1805's cover predicate,
neither is a supplied field.

Not claimed: that entry cover is firm optimisation (it is a
restricted rule, Stage 1803), that eligibility criteria are
legitimate (normative validity absent), or anything about the
planned access gates / ZK eligibility (`ELI-4`/`ELI-5`), which
remain unbuilt and must not duplicate this rule.
-/

namespace ConnectDuplicates.Eligibility

open ViabilityTVCStrong1806

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]

omit [Fintype J] [Nonempty I] in
/-- **Identification: claim price.** Stage 1806's `claimPrice`
is Stage 1803's under `to1803Prim`/`to1803State`. -/
theorem claimPrice_eq_1803 (par : Prim I J) (t : ℕ) (z : State I) :
    claimPrice par t z
      = ConstructiveDatedEconomy1803.claimPrice
          (to1803Prim par) t (to1803State z) := rfl

omit [Fintype I] [Nonempty I] in
/-- **Identification: sector allocation.** -/
theorem sector_eq_1803 (par : Prim I J) (z : State I) (j : J) :
    sector par z j
      = ConstructiveDatedEconomy1803.sector
          (to1803Prim par) (to1803State z) j := rfl

omit [Fintype J] [Nonempty I] in
/-- **Identification: eligibility.** Stage 1806's `active` is
Stage 1803's `active` under the identification. -/
theorem active_eq_1803 (par : Prim I J) (t : ℕ) (z : State I)
    (j : J) :
    active par t z j
      = ConstructiveDatedEconomy1803.active
          (to1803Prim par) t (to1803State z) j := rfl

omit [Fintype J] [Nonempty I] in
/-- Composition: Stage 1805's exact characterisation transported
to Stage 1806. Activity in 1806 is exactly positive capacity
plus cover, where cover is 1805's predicate at the identified
primitives. Reuses `FirmEntryContestability1805.active_iff`. -/
theorem active_iff_1806 (par : Prim I J) (t : ℕ) (z : State I)
    (j : J) :
    active par t z j = true
      ↔ 0 < par.capacity j ∧
        FirmEntryContestability1805.cover
          (to1803Prim par) t (to1803State z) j :=
  FirmEntryContestability1805.active_iff (to1803Prim par) t
    (to1803State z) j

omit [Fintype J] [Nonempty I] in
/-- **NEGATIVE (dropped capacity).** A zero-capacity sector is
inactive in 1806 even at zero entry cost (cover holds
trivially at nonneg claim price in the witness regime; here
stated unconditionally for capacity `0` with cost `0` and
nonneg price/tech via 1805's `cover_of_nonpos_cost`). Positive
capacity is load-bearing, matching the 1801 entry NEGATIVE. -/
theorem zero_capacity_inactive_NEGATIVE (par : Prim I J)
    (t : ℕ) (z : State I) (j : J)
    (hcap : par.capacity j = 0) :
    active par t z j = false := by
  rw [active_eq_1803]
  simp [ConstructiveDatedEconomy1803.active, to1803Prim, hcap]

omit [Fintype J] [Nonempty I] in
/-- **NEGATIVE (dropped cover).** Positive capacity alone does
not make a sector active: if entry cost exceeds cover, 1806
activity is false. Composes 1805's `active_false_iff`. -/
theorem no_cover_inactive_NEGATIVE (par : Prim I J) (t : ℕ)
    (z : State I) (j : J)
    (hcover : ¬ FirmEntryContestability1805.cover
      (to1803Prim par) t (to1803State z) j) :
    active par t z j = false := by
  rw [active_eq_1803]
  exact (FirmEntryContestability1805.active_false_iff
    (to1803Prim par) t (to1803State z) j).2
    (fun h => hcover h.2)

/-- Witness: at Stage 1806's concrete witness primitives the
single sector is active (capacity `1`, entry cost `0`, claim
price `1/2` by `witness_concrete`), and the identification
agrees with Stage 1803 at the same numbers. -/
theorem witness_concrete :
    active witnessPar 0 witnessState 0 = true ∧
    claimPrice witnessPar 0 witnessState = 1 / 2 ∧
    ConstructiveDatedEconomy1803.active
        (to1803Prim witnessPar) 0 (to1803State witnessState) 0
      = true := by
  refine ⟨?_, ViabilityTVCStrong1806.witness_concrete.2.2.2.1, ?_⟩
  · exact (active_iff_1806 witnessPar 0 witnessState 0).2
      ⟨by norm_num [witnessPar],
       by
         unfold FirmEntryContestability1805.cover
         rw [← claimPrice_eq_1803,
           ViabilityTVCStrong1806.witness_concrete.2.2.2.1]
         norm_num [to1803Prim, witnessPar]⟩
  · rw [← active_eq_1803]
    exact (active_iff_1806 witnessPar 0 witnessState 0).2
      ⟨by norm_num [witnessPar],
       by
         unfold FirmEntryContestability1805.cover
         rw [← claimPrice_eq_1803,
           ViabilityTVCStrong1806.witness_concrete.2.2.2.1]
         norm_num [to1803Prim, witnessPar]⟩

#print axioms ConnectDuplicates.Eligibility.claimPrice_eq_1803
#print axioms ConnectDuplicates.Eligibility.sector_eq_1803
#print axioms ConnectDuplicates.Eligibility.active_eq_1803
#print axioms ConnectDuplicates.Eligibility.active_iff_1806
#print axioms ConnectDuplicates.Eligibility.zero_capacity_inactive_NEGATIVE
#print axioms ConnectDuplicates.Eligibility.no_cover_inactive_NEGATIVE
#print axioms ConnectDuplicates.Eligibility.witness_concrete

end ConnectDuplicates.Eligibility
