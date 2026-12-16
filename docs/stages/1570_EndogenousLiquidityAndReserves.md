# Stage 1570 - EndogenousLiquidityAndReserves

# EndogenousLiquidityAndReserves (Stage 1570)

TEER roadmap 1517--1616, Stage 1570: `EndogenousLiquidityAndReserves`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `EndogenousLiquidityDemand.optimal_balance` (imported from `EndogenousLiquidityDemand`): it is the optimal-balance bundle: quadratic cost decomposition, optimal cost, optimality and the first-order condition. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: witness economy at need `30`: optimal balance `29`, optimal cost `59`.

**NEGATIVE.** `zero_shortage_penalty_NEGATIVE` is a same-model hypothesis-drop counterexample: zero shortage penalty makes the first-order condition read `0 = 2`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `zero_shortage_penalty_NEGATIVE` above. Composition: the `headline` proof applies `EndogenousLiquidityDemand.optimal_balance`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `zero_shortage_penalty_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `LiquidityPosition`, `liquidityGap`; replaced `reserves_below_need_NEGATIVE` with `zero_shortage_penalty_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `EndogenousLiquidityDemand.optimal_balance` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `EndogenousLiquidityDemand`: `EndogenousLiquidityDemand.optimal_balance`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving liquidity parameters from the canonical economy; this remains a duplicate bridge.

**Not claimed.** No new proof of `EndogenousLiquidityDemand.optimal_balance`, no measured-economy claim, and no claim that the witness numbers are measurements.
