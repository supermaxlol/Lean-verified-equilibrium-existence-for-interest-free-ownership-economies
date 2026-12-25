# The exact size of the levy on the ballot

Module: `CompleteLoopAmendSize.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `size_ballot`: under votes by claims, the levy in force at a node stands against a menu of sizes
  exactly when no size on the menu is smaller.
- `tight_least`: the tight levy is the least that keeps financing open after a quiet date.
- `levy_size_equilibrium`: from primitives, a vote equilibrium with no last date in which the
  tight levy also stands on this ballot; at each node a number of units beats it exactly when it
  would leave financing shut after a quiet date.
- `size_witness`: yearly numbers; at the first date the sizes that win against 100 units are those
  below 100.

## What is assumed

- The size of the levy is on the ballot at every node, next to who pays and how much is invested,
  and voters look at their own dues.
- Votes go by claims with a simple majority; sizes are whole units of administration, and one unit
  costs the given share `u` of output.
- Every household has some labour, every shock has a positive chance, no shock is a cost surge,
  and the starting budget is at most one administration.

## What fails

- `zero_on_menu_NEGATIVE`: put zero on the menu and zero wins, at every node, so this ballot does
  not guard its own lower end. `CompleteLoopAmendForever` does, for voters who compare whole
  economies.

## Where it stops

- The menu holds the sizes that keep financing open after a quiet date;
  `CompleteLoopAmendSizeExact` defines it by that outcome and derives its lower end.
- Voters take the gates, output, returns and the split as given; a levy above the tight one could
  also cover a cut, and these voters do not count that in its favour.
- Shocks to the running costs of the institution are left out.
