/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import OwnerSavingPath

/-!
# Original Stage 1028 instantiation (Stage 1710)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `original1028_instantiation_PARTIAL` restates Stage 1028 `productive_ownership` ten components. It is explicitly not unconditional: validity and `lam < 1` are supplied and `e.s/κ/m` inside validity are not derived, exactly the Stage 1618 audit residual.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Supplied constant share cannot be owner rule at two ratios (Stage 1117).

**Non-vacuity.** Stage 1028 uniqueness component form.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the concrete `witnessEconomy`. `simplex_drop_NEGATIVE` drops the validity simplex hypothesis on initial shares; the unique-equilibrium component fails. No hollow leg among the ten components; supplied `s`, `κ`, `m` fields are named as supplied.

**Status: PARTIAL (BRIDGE). Unconditional instantiation NOT achieved; supplied primitives remain as tabled.**
-/

namespace Original1028Instantiation

/-- **Headline (BRIDGE, PARTIAL).** Ten Stage 1028 components at
supplied validity and grant regime. -/
theorem original1028_instantiation_PARTIAL {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧
      EndToEnd.RepresentativePlanner e :=
  EndToEnd.productive_ownership V hl

theorem constant_share_not_owner_rule_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem witness_concrete {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid) :
    EndToEnd.UniqueEquilibrium e :=
  EndToEnd.uniqueEquilibrium V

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

/-- **Strict witness.** The headline ten components at
`witnessEconomy`. -/
theorem headline_witness :
    EndToEnd.OutputDerived witnessEconomy ∧
      EndToEnd.UniqueEquilibrium witnessEconomy ∧
      EndToEnd.IssuanceFinances witnessEconomy ∧
      EndToEnd.StationaryUnique witnessEconomy ∧
      EndToEnd.GlobalConvergence witnessEconomy ∧
      EndToEnd.ShareFloor witnessEconomy ∧
      EndToEnd.PatientRamsey witnessEconomy ∧
      EndToEnd.BalancedGrowth witnessEconomy ∧
      EndToEnd.StationaryPlanner witnessEconomy ∧
      EndToEnd.RepresentativePlanner witnessEconomy :=
  original1028_instantiation_PARTIAL witnessEconomy
    witnessEconomy_valid (by norm_num [witnessEconomy])


end Original1028Instantiation

#print axioms Original1028Instantiation.original1028_instantiation_PARTIAL
#print axioms Original1028Instantiation.constant_share_not_owner_rule_NEGATIVE
#print axioms Original1028Instantiation.witness_concrete
#print axioms Original1028Instantiation.witnessEconomy
#print axioms Original1028Instantiation.witnessEconomy_valid
#print axioms Original1028Instantiation.simplex_drop_NEGATIVE
#print axioms Original1028Instantiation.headline_witness
