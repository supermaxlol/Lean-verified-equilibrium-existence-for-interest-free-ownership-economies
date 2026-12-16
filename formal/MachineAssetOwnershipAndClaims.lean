/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims

/-!
# Machine asset ownership and claims (Stage 1453) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1453.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `FinancingClaims.senior_first`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `claims_exceed_output_NEGATIVE (NEGATIVE)`: pool `130` against senior claim `100` and later
  claims `[40, 30]`: the senior claim is paid in full, the hypothesis `min P c < c` fails, and the
  later claims receive `[30, 0]`, not all zero.
* `headline_bridge_witness`: pool `60`, senior claim `100`, later claims `[40, 30]`, satisfying
  `min 60 100 < 100` and applying `headline_bridge`; the full waterfall is `[60, 0, 0]`.

**Supplied:** exactly the hypotheses of `FinancingClaims.senior_first`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, the NEGATIVE and the witness.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library in the integrated library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `FinancingClaims.senior_first`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace MachineAssetOwnershipAndClaims

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `FinancingClaims.senior_first`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ (P c : ℕ) (cs : List ℕ),
  min P c < c → FinancingClaims.waterfall (P - min P c) cs = List.replicate cs.length 0 :=
  @FinancingClaims.senior_first
#print axioms MachineAssetOwnershipAndClaims.headline_bridge

/-- NEGATIVE (same model, hypothesis dropped): with pool `130` the
senior claim `100` is paid in full, so `min 130 100 < 100` fails and
the later claims `[40, 30]` are not all paid zero; they receive
`[30, 0]` from the remaining pool. -/
theorem claims_exceed_output_NEGATIVE :
    ¬ min 130 100 < 100 ∧
      FinancingClaims.waterfall (130 - min 130 100) [40, 30] ≠
        List.replicate [40, 30].length 0 := by
  decide
#print axioms MachineAssetOwnershipAndClaims.claims_exceed_output_NEGATIVE

/-- Non-vacuity witness: pool `60` against senior claim `100` and
later claims `[40, 30]` satisfies the headline hypothesis
`min 60 100 < 100`; `headline_bridge` gives the later claims all
zero, and the full waterfall on `[100, 40, 30]` is `[60, 0, 0]`. -/
theorem headline_bridge_witness :
    min 60 100 < 100 ∧
      FinancingClaims.waterfall (60 - min 60 100) [40, 30] =
        List.replicate [40, 30].length 0 ∧
      FinancingClaims.waterfall 60 [100, 40, 30] = [60, 0, 0] :=
  ⟨by norm_num, headline_bridge 60 100 [40, 30] (by norm_num),
    by decide⟩
#print axioms MachineAssetOwnershipAndClaims.headline_bridge_witness

end MachineAssetOwnershipAndClaims
