# Complete core

Author: Shehzad Ahmed.

This section describes `9349d15`.

## PROVED

The notes label the core results PROVED. `loop_closes_complete` gives one path with clearing price, new saving equal to investment, goods balance, nonnegative net consumption for workers, log optimal owners, issuance at book value and concentration on a uniquely most patient type. `joint_fixed_point` gives exactly one fixed point for the joint map on that core. Dated compute prices are also proved when capacity binds, with positive rent.

`one_chain_closes` is PROVED under the capital range below. CRRA owners and saving workers share one capital path at any depreciation rate in `[0, 1]`. Claims clear, budgets hold, goods balance, human wealth is the value of future net wages, each saved fraction is the CRRA one step optimum, and each household plan beats rival plans with the same starting claims, the same budget and no borrowing, up to a tail that tends to zero. `no_borrowing` is PROVED when households share one curvature, labour sits with the most patient households and starting claims meet the stated floor. `one_chain_milestone` adds events, evidence, recognition, levy escrow and financing, compute clearing and rent, positive net wages and the viable institution on the same path. A two household witness is proved.

## Assumed

The one chain capital range is assumed. `OHyp.top`, `OHyp.bot` and the `RHyp` fields say capital starting in `[m, M]` stays there, with the lower saving factor and discounted factor bounds. The levy share path is allowed only up to `lbar`, with `α + γ + lbar < 1`. The milestone uses rationed output and the institution levy path. The core price result assumes `PriceCapacity`, a viable institutional start, regular primitives with patience below one and the levy bound.

- `OHyp.shi_ge` and `OHyp.shi_lt` keep every saved fraction below capital's share of income. This leaves out ordinary patience.
- Labour is fixed. Households don't choose hours.
- The whole path of disturbances is given in advance.
- Curvature is never exactly one. The log case is separate.
- The witness needs a path with no cost surge.

## Not built

Deriving the capital range from technology and patience is not built. Reading each date claim market as an instance of the two date existence results is OPEN. The mixed constrained household case is not built. A CRRA instance of borrowing by an impatient household with labour is not built. An instance where the capacity bound binds in the one chain witness is not built. Votes that change this chain, shocks nobody can foresee and repair that can fail are not built.
