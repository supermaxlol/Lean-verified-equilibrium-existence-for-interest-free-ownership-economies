# Unified productive-ownership flagship economy: sectors, growth, families, and claim prices

Module: `formal/CoreUnifiedFlagship.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

`CoreOneEconomy` combined multi-sector input-output production, steady growth, and overlapping family generations under reversible one-for-one capital (`q = 1`). `CoreClaimsForever` and `CoreClaimsPrice` introduced irreversible capital and endogenous secondary-market equity prices on a stationary single-sector core. This module unites both branches in growing physical levels at one infinite-horizon equilibrium tuple.

## Main results

- `claimPriceL_eq` and `newCapL_eq_built`: under aggregate growth factor `G = Γ * H`, secondary-market equity price `claimPriceL E z v n = valOutL E v n / levZ E z n 0` is scale-invariant (`= price z v n`), and detrended construction `builtN` scales to exact physical gross investment `newCapL N E (levZ E z) n g ≥ 0` in every sector `g`.
- `unified_flagship_economy`: for any regular input-output network `N`, any `VoteBase D lbar` under an arbitrary continuous quota rule, steady growth `GrowOK`, and bounded institutional closure runs, one infinite-horizon equilibrium tuple `(cT, z, v, a)` satisfies `VoteEqF`, stochastic Euler equity pricing (`save_le`, `save_eq`), exponential growth bands for capital and equity capitalization, and `FlagshipNode` across all overlapping-generations populations (`PeopleOK Q`).
- `FlagshipNode`: at every shock history, physical capital is never disinvested in any sector, secondary claims trade at `0 < claimPriceL` even when primary financing is shut (with Tobin's-`q` complementarity `claimPriceL ≤ 1` when open), living individuals own 100% of every sector's market equity capitalization, no firm in any sector earns positive profit, and final output clears across living consumption, sectoral investment, compute, and institutional upkeep (`unified_flagship_witness`).
- `flagship_price_one_impossible_NEGATIVE` and `flagship_extinct_family_orphans_equity_NEGATIVE`: above an initial capital threshold no equilibrium can keep `claimPriceL = 1` everywhere, and an extinct family without heirs leaves unowned equity in every sector.

## Prior literature and scope boundaries

This theorem positions dynamic productive-ownership equilibrium beside Arrow and Debreu (1954), Metzler (1951), and Khan and Mirakhor (1988) by joining irreversible multi-sector capital, endogenous equity prices, overlapping generations, and collective institutional voting without primitive loan contracts. Sectoral age-depreciation rates remain common across sectors, and growth rates `Γ` and `H` are steady parameters.
