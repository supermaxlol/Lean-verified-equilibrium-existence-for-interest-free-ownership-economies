# Partner cutoffs, stockpile cover, and reserve-backed default in a mixed regime

Module: `formal/CoreMixedRegime.lean`. Label: **PARTIAL**. Author: Shehzad Ahmed.

This module analyses a domestic productive-ownership economy that trades an essential input with an outside partner and services foreign-currency debt out of reserves. When the partner cuts off supply and lending, domestic substitution, an input stockpile, third-market exports, and foreign-exchange reserves determine how long the domestic output floor survives.

## Main results

- `cover_iff` and `max_survived`: holding the output floor for `L` dates requires both `L * drainH ≤ H0` and `L * drainR ≤ R0`, which caps survival at `min ⌊H0 / drainH⌋₊ ⌊R0 / drainR⌋₊` when drains are positive.
- `indefinite_iff`: survival across every cutoff length holds if and only if both net drains are non-positive.
- `input_account`, `fx_account`, and `drainR_eq_neg_nfxDebt`: every unit of domestic input demand and foreign outflow is accounted to named domestic substitution suppliers, third-market buyers, foreign creditors, stockpile draws, and reserve draws.
- `default_iff_reserve_below` and `cover_and_no_default_iff`: under a reserve-backed exchange rate, cover alone does not prevent foreign-currency default (`cover_does_not_prevent_default_NEGATIVE`); avoiding default through date `L` requires an extra reserve buffer equal to the critical reserve level.
- `supplyEq_iff_price`, `deterrence_window_indefinite`, and `deterrence_finite_iff`: when the partner chooses between supplying at offered price `p` and taking an outside option `alt`, supply is an equilibrium best response above `k + alt / q`, defining exact finite and indefinite deterrence windows.

## Scope boundaries

All stockpile, reserve, and partner-choice primitives in this module are finite-horizon accounting projections rather than infinite-horizon household equilibrium laws. `CoreSovereignTrade` couples these boundaries directly to the infinite-horizon `VInf` productive-ownership core and recursive viability kernel.
