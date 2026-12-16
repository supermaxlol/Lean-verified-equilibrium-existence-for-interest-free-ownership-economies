/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractFormation

/-!
# Autonomous contract formation (Stage 1454) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1454.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `ContractFormation.forms_enforceable`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `formed_but_underfunded_NEGATIVE (NEGATIVE)`: the same offer and acceptance with amount `0`: the
  positive-amount leg of `Enforceable` inside `Forms` fails, so the contract does not form and its
  terms are not enforceable.
* `headline_bridge_witness`: offer by party `0`, acceptance by party `1`, on terms payer `0`,
  payee `1`, amount `100`, satisfying `Forms` and applying `headline_bridge`.

**Supplied:** exactly the hypotheses of `ContractFormation.forms_enforceable`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, the NEGATIVE and the witness.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library in the integrated library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `ContractFormation.forms_enforceable`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace AutonomousContractFormation

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ContractFormation.forms_enforceable`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {P : Type*} {K : Type*} [DecidableEq P]
  {o : ContractFormation.Offer P K} {a : ContractFormation.Acceptance P K},
  ContractFormation.Forms o a → ContractFormation.Enforceable o.terms ∧ ContractFormation.Enforceable a.terms :=
  @ContractFormation.forms_enforceable
#print axioms AutonomousContractFormation.headline_bridge

/-- NEGATIVE (same model, hypothesis dropped): the witness offer and
acceptance with the amount set to `0` do not form a contract, because
the positive-amount leg of `Enforceable` inside `Forms` fails, and
the terms themselves are not enforceable. -/
theorem formed_but_underfunded_NEGATIVE :
    ¬ ContractFormation.Forms
        (⟨0, ⟨0, 1, 0, 0⟩⟩ :
          ContractFormation.Offer (Fin 2) (Fin 1))
        (⟨1, ⟨0, 1, 0, 0⟩⟩ :
          ContractFormation.Acceptance (Fin 2) (Fin 1)) ∧
      ¬ ContractFormation.Enforceable
          (⟨0, 1, 0, 0⟩ :
            EscPrimitives.Contract (Fin 2) (Fin 1)) :=
  ⟨fun h => Nat.lt_irrefl 0 h.2.2.2.2,
    fun h => Nat.lt_irrefl 0 h.2⟩
#print axioms AutonomousContractFormation.formed_but_underfunded_NEGATIVE

/-- Non-vacuity witness: party `0` offers and party `1` accepts terms
with payer `0`, payee `1` and amount `100`. The offer and acceptance
satisfy `Forms` (by `ContractFormation.forms_example`), and
`headline_bridge` gives enforceability of both copies of the terms. -/
theorem headline_bridge_witness :
    ContractFormation.Forms
        (⟨0, ⟨0, 1, 0, 100⟩⟩ :
          ContractFormation.Offer (Fin 2) (Fin 1))
        (⟨1, ⟨0, 1, 0, 100⟩⟩ :
          ContractFormation.Acceptance (Fin 2) (Fin 1)) ∧
      ContractFormation.Enforceable
          (⟨0, 1, 0, 100⟩ :
            EscPrimitives.Contract (Fin 2) (Fin 1)) ∧
        ContractFormation.Enforceable
            (⟨0, 1, 0, 100⟩ :
              EscPrimitives.Contract (Fin 2) (Fin 1)) := by
  have hforms : ContractFormation.Forms
      (⟨0, ⟨0, 1, 0, 100⟩⟩ :
        ContractFormation.Offer (Fin 2) (Fin 1))
      (⟨1, ⟨0, 1, 0, 100⟩⟩ :
        ContractFormation.Acceptance (Fin 2) (Fin 1)) :=
    ContractFormation.forms_example
      (⟨0, 1, 0, 100⟩ : EscPrimitives.Contract (Fin 2) (Fin 1))
      (by decide) (by norm_num)
  exact ⟨hforms, headline_bridge hforms⟩
#print axioms AutonomousContractFormation.headline_bridge_witness

end AutonomousContractFormation
