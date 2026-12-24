/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWorkers
import CompleteLoopJoins

/-!
# The milestone chain on one path of the complete production core

**Status: PROVED.**

The milestone runs Events, Evidence, Recognition, Contracts, Financing,
Production, Household income, Saving, Ownership, Governance, Settlement.
This file states every link on one path of the complete production core
(`CompleteLoopProduction`), under arbitrary disturbances that respect the
levy bound.

- **Events.** The date's disturbance strikes the institution, then the
  maintenance action responds (Stage 1862 `successorState`).
- **Evidence.** At every date the evidence is provenance-sound and
  admissible under the recognition rulebook (`KEvidence`, Stages
  1814/1815), and the maintenance action re-observes it.
- **Recognition.** The institution's recognition gate specification is
  the starting one at every date and is interoperable with the
  financing gate (`InteroperableUnder`, Stage 1850).
- **Contracts.** The levy is held in escrow in each owner's name by
  ownership share; the escrow claims add up to the levy. This restores
  the old core's link (`EndogenousLoopClosure`'s `escrow` field)
  consistently with levy funding: the escrow is paid from the wage levy,
  so owners' consumption is unchanged.
- **Financing.** The levy equals the maintenance funding, four times the
  administrative cost, as a share `u` of output.
- **Production to Settlement.** `CompleteLoopProduction.loop_closes_production`:
  output from the price leg, factor payments, owners' log-optimal saving,
  issuance at book value, ballot equal to shares, the institution in K_I
  and in the OWRV kernel, saving equal to investment.
- **Workers.** Workers may own claims; under the income-growth
  condition, holding none is optimal (`CompleteLoopWorkers`).

`chain_closes` (**PROVED**) states all of it on one path, with
`chain_witness` on the production witness under every disturbance path
without cost surges. `cost_surge_NEGATIVE`: with a cost surge every date
the funding doubles every date, and for every levy rate `u > 0` no path
has the production properties; workers' net wage turns negative.

Not on this path, with what blocks each:
- CRRA owners: equilibrium proved separately, at every horizon and in the
  infinite-horizon limit (`CompleteLoopCRRAInfinite`), without the
  institution and levy; joining them on this path is not built.
- Saving workers: proved on the AK core with constant funding
  (`CompleteLoopHouseholds`); varying funding and production are not built.
- Binding compute capacity: the production core's output uses compute
  demanded at unit cost (`CompleteLoopProduction.production_fails_without_demand_bound`);
  output at rationed compute, with rent paid to the institution (W4),
  is not built.
-/

namespace CompleteLoopChain

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopWorkers

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The production path with the levy escrowed by ownership share. -/
noncomputable def prodPathE (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : LoopState I κ J :=
  ⟨{ (prodPath P u x0 d t).econ with
      esc := fun i => (prodPath P u x0 d t).econ.x i * (prodPath P u x0 d t).econ.retained },
    (prodPath P u x0 d t).inst⟩

omit [Fintype I] [Fintype κ] [Fintype J] in
/-- The recognition specification never changes along the institution's path. -/
theorem spec_instPath (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) :
    (instPath x0 d t).spec = x0.spec := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (successorState (instPath x0 d t) (maintenanceAction (instPath x0 d t)) (d t)).spec = _
    rw [← ih]
    cases d t <;> rfl

variable [Nonempty I]

/-- **The milestone chain on one path (PROVED).** -/
theorem chain_closes (P : CanonicalPrimitives I κ J) (hP : Regular P) (hβ1 : ∀ i, P.β i < 1)
    {m M : ℝ} (hB : Band P m M) (hD : DemandAtBand P M) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    -- Production, income, saving, ownership, governance, settlement
    ProdProperties P u x0 d m M (prodPathE P u x0 d) ∧
    (∀ t,
      -- Events
      (prodPathE P u x0 d (t + 1)).inst = successorState (prodPathE P u x0 d t).inst
        (maintenanceAction (prodPathE P u x0 d t).inst) (d t) ∧
      -- Evidence
      (KEvidence (prodPathE P u x0 d t).inst ∧
        (maintenanceAction (prodPathE P u x0 d t).inst).renewEvidence = true) ∧
      -- Recognition
      ((prodPathE P u x0 d t).inst.spec = x0.spec ∧
        InteroperableUnder (prodPathE P u x0 d t).inst.standard (prodPathE P u x0 d t).inst.spec
          (prodPathE P u x0 d t).inst.financingSpec) ∧
      -- Contracts
      ((∀ i, (prodPathE P u x0 d t).econ.esc i
          = (prodPathE P u x0 d t).econ.x i * (prodPathE P u x0 d t).econ.retained) ∧
        ∑ i, (prodPathE P u x0 d t).econ.esc i = (prodPathE P u x0 d t).econ.retained) ∧
      -- Financing
      ((prodPathE P u x0 d t).econ.retained
          = u * outY P (prodPathE P u x0 d t).econ.K
            * ((4 * adminCost (prodPathE P u x0 d t).inst : ℕ) : ℝ))) ∧
    -- Workers may own claims; under income growth, holding none is optimal
    (∀ βw : ℝ, 0 < βw → (∀ t, 0 < workerNetY P (prodPathE P u x0 d t).econ) →
      (∀ t, βw * Rt P (t + 1) * workerNetY P (prodPathE P u x0 d t).econ
        ≤ workerNetY P (prodPathE P u x0 d (t + 1)).econ) →
      ∀ T (c F : ℕ → ℝ), Feasible (fun t => workerNetY P (prodPathE P u x0 d t).econ) (Rt P) c F T →
        util βw c T ≤ util βw (fun t => workerNetY P (prodPathE P u x0 d t).econ) T) := by
  have hprop : ProdProperties P u x0 d m M (prodPathE P u x0 d) := by
    obtain ⟨h1, h2, h3, hl, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
      loop_closes_production P hP hβ1 hB hD u x0 hx0 d hLevy
    exact ⟨h1, h2, h3, fun t => ⟨(hl t).income, (hl t).wage, (hl t).price, (hl t).capital,
      (hl t).ownership, (hl t).governance, (hl t).kappa, (hl t).levy, (hl t).institutions⟩,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have hxsum := (compX_spec P hP).2.1
  have hR : ∀ t, 0 < Rt P t := fun t =>
    div_pos (res_pos hP (prodK_pos P hP hB t)) (prodK_pos P hP hB t)
  refine ⟨hprop, fun t => ⟨rfl, ⟨(instPath_viable x0 hx0 d t).1, rfl⟩,
    ⟨spec_instPath x0 d t, (instPath_viable x0 hx0 d t).2.1.2.2.2.2.1⟩, ⟨fun i => rfl, ?_⟩, rfl⟩,
    fun βw hβw hpos hgrow T c F hF =>
      workers_choose_no_claims_production P u x0 d hβw hpos hR hgrow T hF⟩
  show ∑ i, compX P t i * (prodPath P u x0 d t).econ.retained = (prodPath P u x0 d t).econ.retained
  rw [← sum_mul, hxsum t, one_mul]

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] in
/-- Disturbances other than a cost surge leave administrative cost unchanged. -/
theorem adminCost_instPath_of_no_surge (x0 : InstitutionalState) {d : ℕ → Disturbance}
    (hd : ∀ t, d t ≠ Disturbance.costSurge) (t : ℕ) :
    adminCost (instPath x0 d t) = adminCost x0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    show adminCost (successorState (instPath x0 d t) (maintenanceAction (instPath x0 d t)) (d t))
      = _
    have := hd t
    cases h : d t <;> first | rfl | exact absurd h this

/-- **Witness.** The production witness, with any disturbance path that has
no cost surge, closes the whole chain at levy rate `1/2000`. -/
theorem chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    ProdProperties witY (1 / 2000) canonicalInstitutionalState d 1 64
      (prodPathE witY (1 / 2000) canonicalInstitutionalState d) := by
  refine (chain_closes witY witY_regular witY_beta_lt_one witY_band witY_demand (1 / 2000)
    canonicalInstitutionalState canonical_institutional_viability d fun t => ?_).1
  have h : ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ) = 400 := by
    show ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = 400
    rw [adminCost_instPath_of_no_surge _ hd]
    norm_num [adminCost, canonicalInstitutionalState]
  rw [h]; norm_num [witY]

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] in
theorem adminCost_surge (x0 : InstitutionalState) (t : ℕ) :
    adminCost (instPath x0 (fun _ => Disturbance.costSurge) t) = 2 ^ t * adminCost x0 := by
  induction t with
  | zero => show adminCost x0 = 2 ^ 0 * adminCost x0; simp
  | succ t ih =>
    show adminCost (successorState (instPath x0 _ t) (maintenanceAction (instPath x0 _ t))
      Disturbance.costSurge) = _
    have e : adminCost (successorState (instPath x0 (fun _ => Disturbance.costSurge) t)
        (maintenanceAction (instPath x0 (fun _ => Disturbance.costSurge) t))
        Disturbance.costSurge) = 2 * adminCost (instPath x0 (fun _ => Disturbance.costSurge) t) := by
      simp only [successorState, applyGovernanceAction, disturbedState, adminCost]
      ring
    rw [e, ih, pow_succ]
    ring

omit [Fintype J] [Nonempty I] in
/-- Along any path with the production links, the institution is the
institutional path. -/
theorem inst_eq_of_links {P : CanonicalPrimitives I κ J} {u : ℝ} {x0 : InstitutionalState}
    {d : ℕ → Disturbance} {path : ℕ → LoopState I κ J} (h0 : (path 0).inst = x0)
    (hl : ∀ t, ProdLinks P u (d t) (path t) (path (t + 1))) (t : ℕ) :
    (path t).inst = instPath x0 d t := by
  induction t with
  | zero => exact h0
  | succ t ih => rw [(hl t).institutions, ih]; rfl

/-- **NEGATIVE (a cost surge every date).** On the production witness the
funding doubles every date, so for every levy rate `u > 0` the levy bound
fails at some date and no path has the production properties: workers'
net wage would be negative. -/
theorem cost_surge_NEGATIVE {u : ℝ} (hu : 0 < u) :
    (∃ t, 1 - witY.α - witY.γ < u * ((maintenanceAction
      (instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)) ∧
    ¬ ∃ path, ProdProperties witY u canonicalInstitutionalState
      (fun _ => Disturbance.costSurge) 1 64 path := by
  have hf : ∀ t, ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.costSurge) t)).funding : ℝ) = 400 * 2 ^ t := by
    intro t
    show ((4 * adminCost (instPath canonicalInstitutionalState _ t) : ℕ) : ℝ) = _
    rw [adminCost_surge]
    norm_num [adminCost, canonicalInstitutionalState]
    ring
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (400 * u)) (by norm_num : (1 : ℝ) < 2)
  have hbig : 1 - witY.α - witY.γ < u * ((maintenanceAction
      (instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ) := by
    rw [hf]
    have : 1 < 400 * u * 2 ^ t := by
      rw [div_lt_iff₀ (by positivity)] at ht; linarith
    norm_num [witY]
    nlinarith
  refine ⟨⟨t, hbig⟩, ?_⟩
  rintro ⟨path, -, -, h0, hl, -, -, hband, -, -, hw, -⟩
  have hinst := inst_eq_of_links h0 hl t
  have hK : 0 < (path t).econ.K := lt_of_lt_of_le one_pos (hband t).1
  have hY := outY_pos witY_regular hK
  have hwt := hw t
  unfold workerNetY at hwt
  rw [(hl t).wage, (hl t).levy, hinst, div_mul_cancel₀ _ witY_regular.Lbar_pos.ne'] at hwt
  nlinarith

end CompleteLoopChain

#print axioms CompleteLoopChain.spec_instPath
#print axioms CompleteLoopChain.chain_closes
#print axioms CompleteLoopChain.adminCost_instPath_of_no_surge
#print axioms CompleteLoopChain.chain_witness
#print axioms CompleteLoopChain.adminCost_surge
#print axioms CompleteLoopChain.inst_eq_of_links
#print axioms CompleteLoopChain.cost_surge_NEGATIVE
