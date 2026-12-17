/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import MarkovPerfectGovernanceExistence

/-!
# Uniqueness and multiplicity characterised (Stage 1709)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `uniqueness_multiplicity_PARTIAL` joins Stage 1028 `uniqueEquilibrium` and `stationaryUnique` (economic uniqueness conditional on supplied primitives) against institutional multiplicity in the NEGATIVE. Uniqueness of the full joint tuple is not claimed (cf. Stages 1651/1652).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Institutional equilibrium not unique (base NEGATIVE unchanged).

**Non-vacuity.** Stage 1028 productive ownership: hypothesis form inhabited conditional on validity.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the concrete `witnessEconomy`. `simplex_drop_NEGATIVE` drops the validity simplex hypothesis on initial shares; the unique-equilibrium leg fails. No hollow leg in the headline; the supplied `s`, `κ`, `m` fields of the economy are named as supplied.

**Status: PARTIAL (COMPOSE). Uniqueness economic/conditional, multiplicity institutional; joint-tuple uniqueness open.**
-/

namespace UniquenessMultiplicity

/-- **Headline (COMPOSE, PARTIAL).** Economic equilibrium and
stationary uniqueness at supplied primitives. -/
theorem uniqueness_multiplicity_PARTIAL {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    EndToEnd.UniqueEquilibrium e ∧ EndToEnd.StationaryUnique e :=
  ⟨EndToEnd.uniqueEquilibrium V, EndToEnd.stationaryUnique V hl⟩

theorem institutional_multiplicity_NEGATIVE :
    ∃ x y : Fin 2 → ℝ, x ≠ y ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 := by
  refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

theorem witness_concrete {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧
      EndToEnd.RepresentativePlanner e :=
  EndToEnd.productive_ownership V hl

/-- Concrete one-type economy for the strict witness: unit mass,
no non-labour income, `κ = α = δ = s = lam = 1/2`, unit initial
capital and full initial ownership. -/
noncomputable def witnessEconomy :
    ProductiveOwnershipEconomy (Fin 1) where
  μ := fun _ => 1
  φ := fun _ => 1
  m := fun _ => 0
  κ := fun _ => 1 / 2
  i0 := 0
  A := 1
  α := 1 / 2
  δ := 1 / 2
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := fun _ => 1

/-- Validity of `witnessEconomy`, field by field. -/
theorem witnessEconomy_valid : witnessEconomy.Valid :=
  ⟨fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    fun _ => by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    ⟨fun _ => by norm_num [witnessEconomy],
      by simp [witnessEconomy]⟩⟩

/-- **Strict NEGATIVE.** Validity hypothesis `hx0` dropped: the
same economy with initial shares `fun _ => 2`, off the simplex.
The unique-equilibrium leg is false, since an equilibrium from
that initial split would need simplex shares at date `0`. -/
theorem simplex_drop_NEGATIVE :
    ¬ VotedOwnership.Simplex
        ({ witnessEconomy with x0 := fun _ => (2 : ℝ) }.x0) ∧
      ¬ EndToEnd.UniqueEquilibrium
        { witnessEconomy with x0 := fun _ => (2 : ℝ) } := by
  refine ⟨by norm_num [VotedOwnership.Simplex], fun h => ?_⟩
  obtain ⟨K, L, w, r, γ, ℓ, x, hE, -, hx0⟩ := h.1
  have hsum := (hE.simplex 0).2
  rw [hx0] at hsum
  simp at hsum

/-- **Strict witness.** The headline at `witnessEconomy`. -/
theorem headline_witness :
    EndToEnd.UniqueEquilibrium witnessEconomy ∧
      EndToEnd.StationaryUnique witnessEconomy :=
  uniqueness_multiplicity_PARTIAL witnessEconomy
    witnessEconomy_valid (by norm_num [witnessEconomy])


end UniquenessMultiplicity

#print axioms UniquenessMultiplicity.uniqueness_multiplicity_PARTIAL
#print axioms UniquenessMultiplicity.institutional_multiplicity_NEGATIVE
#print axioms UniquenessMultiplicity.witness_concrete
#print axioms UniquenessMultiplicity.witnessEconomy
#print axioms UniquenessMultiplicity.witnessEconomy_valid
#print axioms UniquenessMultiplicity.simplex_drop_NEGATIVE
#print axioms UniquenessMultiplicity.headline_witness
