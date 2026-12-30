# Open-world mixed-regime trade, cutoff survival, and constitutional sovereignty

Module: `formal/CoreSovereignTrade.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

`CoreMixedRegime` establishes finite stockpile, reserve, and partner-deterrence equations without households or infinite-horizon equilibrium. This module couples those mixed-regime trade accounts directly to the infinite-horizon stochastic productive-ownership core (`VInf`), the recursive viability kernel (`CoreStartsThatLast`), dynamic constitutional persistence (`CoreLaterVotes`), and foreign-currency debt conversion (`CompleteLoopDebtOverhang`).

## Main results

- `sovereign_indefinite_cutoff_iff` and `sovereign_partner_deterrence_iff`: a domestic loop start `s ∈ LoopState I` survives inside the greatest viability kernel `Kern` alongside indefinite external cutoff (or strategic partner deterrence) if and only if `CanLast D u L e x0 s` holds and external stockpile and reserve drains are non-positive (`positive_external_drain_exits_NEGATIVE`).
- `sovereign_goods_account` and `sovereign_trade_loop`: for any non-negative domestic upkeep `lam_dom` and bounded external settlement cost `lam_ext` with `lam_dom n + lam_ext n ≤ lbar`, an infinite-horizon stochastic productive-ownership equilibrium exists across arbitrary external supply and cutoff shocks, with exact output and dues accounting at every node.
- `sovereign_charter_autonomy`: along every open-economy equilibrium path, domestic class-share ordering (`above_stays_withRules`) persists across all external trade and cutoff histories, keeping domestic headcount and claims-weighted charters immune to external capture.
- `foreign_currency_debt_overhang_NEGATIVE` and `equity_conversion_restores_sovereignty`: unbacked fixed foreign-currency obligations above the domestic productive floor eliminate all equilibria (`Clears`), whereas converting those claims into productive ownership shares restores an infinite-horizon sovereign equilibrium (`sovereign_trade_witness`).

## Scope boundaries

External trade settlement enters the single-final-good `VInf` core as a state-contingent output share `lam_ext n` alongside stockpile and reserve balances. Multi-commodity spot trade and chokepoint goods without functional-form assumptions are established in `GeneralOpenWorldSovereignty`.
