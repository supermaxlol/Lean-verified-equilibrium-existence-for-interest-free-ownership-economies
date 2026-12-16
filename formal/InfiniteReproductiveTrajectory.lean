/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InfiniteReproducingEconomy

/-!
# InfiniteReproductiveTrajectory (Stage 1592)

TEER roadmap 1517--1616, Stage 1592: `InfiniteReproductiveTrajectory`. Integrated stage. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `infinite_reproductive_trajectory` is wired directly to the audit-named existing
theorem `InfiniteReproducingEconomy.viability_criterion` (imported from `InfiniteReproducingEconomy`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: the imported witness economy with a zero-flow budget, unit compute stock and clearing at every date; the NEGATIVE keeps that economy and budget but drops clearing, so forever viability fails.

**Results.** `infinite_reproductive_trajectory`, `witness_concrete`, `clearing_dropped_NEGATIVE`.

**Supplied:** the hypotheses of `InfiniteReproducingEconomy.viability_criterion` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `InfiniteReproducingEconomy`: `InfiniteReproducingEconomy.viability_criterion`, applied in `infinite_reproductive_trajectory`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `InfiniteReproducingEconomy.viability_criterion`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace InfiniteReproductiveTrajectory

/-- Headline bridge/interface corollary: applies `InfiniteReproducingEconomy.viability_criterion` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem infinite_reproductive_trajectory {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (_E : @InfiniteReproducingEconomy I κ J P inst inst_1 inst_2 inst_3 inst_4) :
    (∀ (bud : ComputeFirmBudgetPath.Budget) (Kc I' δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (Bnd : ℝ), (∀ (t : ℕ), Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I' t) → (ViabilityForever.ViableForever bud Kc I' δw δr δo Clearing Bnd ↔ (∀ (t : ℕ), Clearing t) ∧ (∀ (t : ℕ), ∑ s ∈ Finset.range t, ComputeReplacementPolicy.shortfall Kc I' δw δr δo s ≤ Kc 0 - Bnd) ∧ (∀ (t : ℕ), 0 ≤ bud.cash0 + ∑ s ∈ Finset.range t, bud.net s) ∧ ∀ (t : ℕ), bud.reserve t ≤ bud.cash t)) :=
  (@InfiniteReproducingEconomy.viability_criterion I κ J P inst inst_1 inst_2 inst_3 inst_4 _E).1
theorem witness_concrete :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      ViabilityForever.ViableForever
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
            fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
            1, 0⟩
          (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 ∧
        E.A.st.sStar.K = 1 := by
  obtain ⟨E, -, hK, -⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  refine ⟨E, ?_, hK⟩
  rw [infinite_reproductive_trajectory E _ _ _ _ _ _ _ _ (fun t => by norm_num)]
  refine ⟨fun _ => trivial, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp [ComputeReplacementPolicy.shortfall,
      ComputeReplacementPolicy.required]
  · simp [ComputeFirmBudgetPath.Budget.net]
  · simp [ComputeFirmBudgetPath.Budget.reserve,
      ComputeFirmBudgetPath.Budget.cash,
      ComputeFirmBudgetPath.Budget.net]
/-- NEGATIVE: same witness economy and zero-flow budget as
`witness_concrete`, but clearing is dropped at every date, so
forever viability fails. -/
theorem clearing_dropped_NEGATIVE :
    ∃ _E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      ¬ ViabilityForever.ViableForever
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
            fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
            1, 0⟩
          (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => False) 0 := by
  obtain ⟨E, -⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  refine ⟨E, fun h => ?_⟩
  have hiff := infinite_reproductive_trajectory E
    ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      1, 0⟩
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => False) 0 (fun t => by norm_num)
  exact (hiff.mp h).1 0

end InfiniteReproductiveTrajectory

#print axioms InfiniteReproductiveTrajectory.infinite_reproductive_trajectory
#print axioms InfiniteReproductiveTrajectory.witness_concrete
#print axioms InfiniteReproductiveTrajectory.clearing_dropped_NEGATIVE
