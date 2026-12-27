# Which starts let the loop go on for ever

Module: `CoreStartsThatLast.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The start is what a date hands on: each household's claims, the compute capacity, and the institution with its
money and its yearly cost. The page answers two questions and keeps them apart.

- **What is possible.** Somebody picks everybody's decisions, inside the limits of the core, and shocks from a
  given list do their worst. From which starts can the loop go on for ever? This is a viability kernel of
  the pinned library `OpenWorldRecursiveViabilityLib`.
- **What happens.** People choose for themselves and vote.

## Results

- `lasts_iff` (**PROVED**): for some floor above zero the start is in the kernel **if and only if** all of these hold
  (`CanLast`).
  1. The limits were kept so far, the charter is the given one, and no claim is negative.
  2. Capital and capacity are above zero.
  3. Every household has work or claims.
  4. A shock that doubles the institution's costs is on the list only if there are no costs.
  5. If a shock can take the institution's money, the cap on the levy covers two years of its costs. If not, the cap is above
     one year of costs, or equal to it with one year of costs in stock.

  How large the first capital, claims or capacity are does not matter, and nor does patience.
- `no_rescue` (**PROVED**): outside this set nobody can rescue the start. Every strategy fails by some date, also one that
  remembers every shock.
- `loop_runs_in_kernel` (**PROVED**): from every start in the set there is a vote equilibrium with no last date. Its first state
  is the start, and all its states are in the kernel at one floor. It needs more than `lasts_iff`: a household that never
  works must be impatient enough, every shock on the list has a chance above zero, and a levy rule under the
  cap is given whose failures in a row have a bound. `rule_of_repairable` gives such a rule.
- `starts_witness` (**PROVED**): yearly numbers.

## NEGATIVE

- `short_levy_NEGATIVE`: the cap is equal to the cost, and one year of costs is in stock. One first levy below the cost can't be
  made good later.
- `starts_NEGATIVE`: at yearly numbers, starts that can't last. One unit of money is missing at a cap equal to the cost. The money
  can be taken and the cap is one unit below two years of costs. There is no capital.
- `no_means_NEGATIVE`: a household with neither work nor claims.

## Limits

- For ever means on every history. The floor is one number for all histories, and it depends on the start.
- A shock on the list can come again and again, and one that doubles the costs does so for good. With a bound on the
  number of such shocks more starts last (`CompleteLoopRepairLasting`). That case is not covered.
- An institution with another charter fails by definition. A change of charter before the first date repairs that
  (`CompleteLoopOutOfOrder.refound_first`).
- Shocks hit the institution only. Labour and the ballot are the same at all dates. There is one good.
- The kernel of one given floor is **OPEN**. Only the union over all floors above zero is described.
