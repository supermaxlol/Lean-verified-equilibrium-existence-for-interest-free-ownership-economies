/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OpenEconomyProductiveEquilibrium

/-!
# Open economy / trade (Stage 1731)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Two-economy overall balances mirror exactly: home plus foreign overall balance equals home plus foreign trade balance, and under mirrored exports/imports the overall balances sum to zero (`overall_balances_mirror`, extracting `OpenEconomyProductiveEquilibrium.overall_balances_sum`). The system fields (exports, imports, prices, rate) are supplied in the base structure; deriving them from the joint tuple's production/ownership coordinates would need a new supplied identification, so that join is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Two-economy system fields: trade flows, income receipts/payments, prices, nominal rate | Supplied (base hypotheses/fields) |
| Balance mirroring and zero-sum overall balances under mirrored flows | Derived in-proof from the named base theorem |
| Derivation of trade flows/prices from joint tuple; terms-of-trade equilibrium selection | Not claimed; PARTIAL residual |

**NEGATIVE.** `surplus_is_counterpart_deficit_NEGATIVE`: under mirrored flows a positive home overall balance forces a negative foreign one (extracted from the same base theorem) -- both economies cannot run overall surpluses against each other.

**Non-vacuity.** `witness_concrete`: the base witness system has home overall balance `45` and foreign `-45`, summing to zero.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the witness system and evaluates the mirrored zero-sum leg. `mirror_drop_NEGATIVE` raises foreign exports to `36`, dropping mirroring; overall balances then sum to `1`, not zero. Hollow leg named: balance mirroring is accounting algebra from the balance definitions.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace OpenEconomyTrade

open OpenEconomyProductiveEquilibrium

/-- **Headline (BRIDGE).** Balance mirroring extracted from
`OpenEconomyProductiveEquilibrium.overall_balances_sum`. -/
theorem overall_balances_mirror (s : TwoEconomySystem) :
    (homeOverallBalanceForeign s + foreignOverallBalanceForeign s
      = homeTradeBalanceForeign s + foreignTradeBalanceForeign s) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign →
      homeOverallBalanceForeign s + foreignOverallBalanceForeign s
        = 0) :=
  ⟨(overall_balances_sum s).2.2.1, (overall_balances_sum s).2.2.2.1⟩

/-- **NEGATIVE.** Mirrored flows: home surplus forces foreign
deficit; joint overall surplus is impossible. -/
theorem surplus_is_counterpart_deficit_NEGATIVE
    (s : TwoEconomySystem)
    (h1 : s.foreignExportsForeign = s.homeImportsForeign)
    (h2 : s.foreignImportsForeign = s.homeExportsForeign)
    (hpos : 0 < homeOverallBalanceForeign s) :
    foreignOverallBalanceForeign s < 0 :=
  ((overall_balances_sum s).2.2.2.2.1 h1 h2).mp hpos

/-- **Non-vacuity witness.** Base witness balances `45 / -45`. -/
theorem witness_concrete :
    homeOverallBalanceForeign witnessSystem = 45 ∧
      foreignOverallBalanceForeign witnessSystem = -45 ∧
      homeOverallBalanceForeign witnessSystem +
        foreignOverallBalanceForeign witnessSystem = 0 := by
  norm_num [homeOverallBalanceForeign, foreignOverallBalanceForeign,
    homeTradeBalanceForeign, foreignTradeBalanceForeign,
    homeCapitalBalanceForeign, witnessSystem]

/-- **Strict witness.** The headline at the witness system,
with the mirrored zero-sum leg evaluated. -/
theorem headline_witness :
    (homeOverallBalanceForeign witnessSystem
        + foreignOverallBalanceForeign witnessSystem
      = homeTradeBalanceForeign witnessSystem
        + foreignTradeBalanceForeign witnessSystem) ∧
    (witnessSystem.foreignExportsForeign
        = witnessSystem.homeImportsForeign →
      witnessSystem.foreignImportsForeign
        = witnessSystem.homeExportsForeign →
      homeOverallBalanceForeign witnessSystem
        + foreignOverallBalanceForeign witnessSystem = 0) ∧
    homeOverallBalanceForeign witnessSystem
      + foreignOverallBalanceForeign witnessSystem = 0 := by
  have h := overall_balances_mirror witnessSystem
  exact ⟨h.1, h.2, h.2 (by norm_num [witnessSystem])
    (by norm_num [witnessSystem])⟩

/-- **Strict NEGATIVE.** Mirroring hypothesis dropped: foreign
exports raised from `35` to `36` in the witness system. The
overall balances then sum to `1`, so the zero-sum leg fails. -/
theorem mirror_drop_NEGATIVE :
    ({ witnessSystem with foreignExportsForeign := 36
        }.foreignExportsForeign
      ≠ { witnessSystem with foreignExportsForeign := 36
        }.homeImportsForeign) ∧
    homeOverallBalanceForeign
        { witnessSystem with foreignExportsForeign := 36 }
      + foreignOverallBalanceForeign
        { witnessSystem with foreignExportsForeign := 36 }
      ≠ 0 := by
  norm_num [homeOverallBalanceForeign, foreignOverallBalanceForeign,
    homeTradeBalanceForeign, foreignTradeBalanceForeign,
    homeCapitalBalanceForeign, witnessSystem]


end OpenEconomyTrade

#print axioms OpenEconomyTrade.overall_balances_mirror
#print axioms OpenEconomyTrade.surplus_is_counterpart_deficit_NEGATIVE
#print axioms OpenEconomyTrade.witness_concrete
#print axioms OpenEconomyTrade.headline_witness
#print axioms OpenEconomyTrade.mirror_drop_NEGATIVE
