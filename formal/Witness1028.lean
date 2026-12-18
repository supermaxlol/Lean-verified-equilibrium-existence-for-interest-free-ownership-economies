/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd

/-! Stage 1028 capstone witness + NEGATIVE (PARTIAL witness module; counts unchanged 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL; no label upgraded).

Headline: `EndToEnd.productive_ownership (V : e.Valid) (hl : e.lam < 1)`.
Witness: a concrete two-type economy (distinct saving fractions κ = ![1, 2],
one wage-only type, one type with non-labour income) satisfying *every* field
of `Valid` plus `lam < 1`, with the headline applied to it.  The existence
statement carries hypotheses and conclusion together, so non-vacuity is
machine-checked, not asserted.

NEGATIVE: same economy with `K0 = 0` — every `Valid` field except `hK0`
still holds and `lam < 1`, but the headline's `UniqueEquilibrium` component
is false: an equilibrium has `K t > 0` at every date (`InfEq.K_pos`), so no
equilibrium starts at `K 0 = 0`.  Hence `hK0` cannot be dropped. -/

open Finset

namespace CapstoneWitness1028

/-- The concrete two-type economy. -/
noncomputable def econ : ProductiveOwnershipEconomy (Fin 2) where
  μ := ![1, 1]
  φ := ![1, 2]
  m := ![0, 1]
  κ := ![1, 2]
  i0 := 0
  A := 2
  α := 1 / 2
  δ := 1 / 4
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := ![1 / 2, 1 / 2]

theorem econ_valid : econ.Valid where
  hμ := by intro i; fin_cases i <;> norm_num [econ]
  hm := by intro i; fin_cases i <;> norm_num [econ]
  hφ := by intro i; fin_cases i <;> norm_num [econ]
  hκ := by intro i; fin_cases i <;> norm_num [econ]
  hα := by norm_num [econ]
  hα1 := by norm_num [econ]
  hA := by norm_num [econ]
  hm0 := by norm_num [econ]
  hμ0 := by norm_num [econ]
  hδ := by norm_num [econ]
  hδ1 := by norm_num [econ]
  hs := by norm_num [econ]
  hs1 := by norm_num [econ]
  hl0 := by norm_num [econ]
  hl1 := by norm_num [econ]
  hg := by norm_num [econ]
  hdg := by norm_num [econ]
  hK0 := by norm_num [econ]
  hx0 := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [econ]
    · norm_num [econ, Fin.sum_univ_two]

/-- **Witness.** Hypotheses (`Valid`, `lam < 1`, non-degeneracy: distinct
saving fractions, positive non-labour income for type 1, positive technology)
and the full ten-component headline conclusion, for one concrete economy,
obtained by applying `EndToEnd.productive_ownership`. -/
theorem witness_productive_ownership :
    ∃ e : ProductiveOwnershipEconomy (Fin 2),
      e.Valid ∧ e.lam < 1 ∧ e.κ 0 < e.κ 1 ∧ 0 < e.m 1 ∧ e.m e.i0 = 0 ∧
      0 < e.A ∧ 0 < e.K0 ∧
      EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧ EndToEnd.RepresentativePlanner e :=
  ⟨econ, econ_valid, by norm_num [econ], by norm_num [econ], by norm_num [econ],
    by norm_num [econ], by norm_num [econ], by norm_num [econ],
    EndToEnd.productive_ownership econ_valid (by norm_num [econ])⟩

/-- **NEGATIVE (drops `hK0`).** The same economy with `K0 = 0`: every other
`Valid` field and `lam < 1` still hold, but `UniqueEquilibrium` — hence the
headline conjunction — is false. -/
theorem productive_ownership_NEGATIVE :
    ∃ e : ProductiveOwnershipEconomy (Fin 2),
      (∀ i, 0 ≤ e.μ i) ∧ (∀ i, 0 ≤ e.m i) ∧ (∀ i, 0 < e.φ i) ∧
      (∀ i, 0 < e.κ i) ∧ 0 < e.α ∧ e.α < 1 ∧ 0 < e.A ∧ e.m e.i0 = 0 ∧
      0 < e.μ e.i0 ∧ 0 < e.δ ∧ e.δ < 1 ∧ 0 < e.s ∧ e.s < 1 ∧
      0 ≤ e.lam ∧ e.lam ≤ 1 ∧ e.lam < 1 ∧ 0 < 1 + e.g ∧ 0 < e.δ + e.g ∧
      VotedOwnership.Simplex e.x0 ∧ e.K0 = 0 ∧
      ¬ EndToEnd.UniqueEquilibrium e := by
  refine ⟨{ econ with K0 := 0 }, econ_valid.hμ, econ_valid.hm, econ_valid.hφ,
    econ_valid.hκ, econ_valid.hα, econ_valid.hα1, econ_valid.hA, econ_valid.hm0,
    econ_valid.hμ0, econ_valid.hδ, econ_valid.hδ1, econ_valid.hs, econ_valid.hs1,
    econ_valid.hl0, econ_valid.hl1, by norm_num [econ], econ_valid.hg,
    econ_valid.hdg, econ_valid.hx0, rfl, ?_⟩
  rintro ⟨⟨K, _L, _w, _r, _γ, _ℓ, _x, hE, hK0, -⟩, -⟩
  have hpos := hE.K_pos 0
  rw [hK0] at hpos
  exact lt_irrefl 0 hpos

#print axioms CapstoneWitness1028.witness_productive_ownership
#print axioms CapstoneWitness1028.productive_ownership_NEGATIVE

end CapstoneWitness1028
