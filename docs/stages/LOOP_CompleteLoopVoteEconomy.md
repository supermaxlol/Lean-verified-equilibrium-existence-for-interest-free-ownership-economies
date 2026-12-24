# The economy in which compute rent funds capacity and the levy is split

Module: `CompleteLoopVoteEconomy.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- Capacity is a state of the economy. Each date's compute market clears on
  that date's capacity; its rent is partly invested in capacity and partly
  paid out by claims. The upkeep levy is split: the share `τ_t` falls on
  capital income and the rest on wages. A path is `Consistent` when the
  capital income share is the one the economy produces and investment is the
  voted share of the most useful investment.
- `rentC_eq`, `outC_eq`: the reduced forms are the rent and output of the
  cleared compute market at that capacity.
- `slack_no_investment`: when capacity does not bind, the rent is zero, so
  nothing is invested and capacity shrinks at the loss rate.
- On every consistent path: `claims_clear`, `household_optimal` (optimal
  among plans with no borrowing), `goods` (goods balance), `capacity_law`,
  budgets hold, both sides can pay their part of the levy and the two parts
  add to the upkeep.

## What is assumed

- `VHyp`, extending `VBase`: regular primitives, full capital depreciation
  (`δ = 1`), labour shares summing to one, nonnegative upkeep shares, a split
  menu within `[0, 1]`, share and patience bounds, `PatientLabour`, starting
  claims, a quota of at least one half, and `share_hi` keeping something for
  wages. The path itself is assumed `Consistent`.

## What fails

No NEGATIVE in this file.

## Where it stops

- This file defines the economy and what a consistent path delivers; that a
  vote equilibrium exists is `CompleteLoopVoteExistence`.
- The header names the consistent-path results collectively as
  `consistent_props`; there is no declaration of that name in the file — the
  results are the separate theorems listed above.
