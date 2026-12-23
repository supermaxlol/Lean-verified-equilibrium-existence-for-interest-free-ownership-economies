# The voted accounts at a node, on any tree

Module: `CompleteLoopVoteNode.lean`. Label: **PROVED** for the accounts, with the gaps named below.
Author: Shehzad Ahmed.

The accounts of the voting economy at one node do not need sums over the tree. They are proved here from
the conditions on the plans alone, so they hold on a tree with no last date. The plans keep their
limits, consumption is positive, claims add up to capital, capacity is what investment builds, and the
split and the share are on the ballot.

| Result | Content |
| --- | --- |
| `node_links` | Ownership, dues, compute's rent, income, saving, capacity and settlement at every node of any tree. Capital and capacity above zero are asked, and a floor of capacity that the rent can keep. |
| `band_links` | A band for capital gives those three conditions. |
| `voteAt_iff` | On a finite tree these links and the two unbeaten ballots are exactly the voted chain's links. |
| `node_chain` | The milestone chain less the ballots, and settlement with every use of the levy named. |
| `infinite_accounts` | The tight levy with no last date. The stock never exceeds one administration. |
| `infinite_hours` | The same with chosen hours. |
| `wear_kept`, `wear_witness` | Plans on the infinite tree that keep the accounts, at yearly numbers. In the second a cut closes financing. |

**NEGATIVE.** `unowned_NEGATIVE`: drop the condition that claims add up, and goods do not balance
wherever it fails.

**Remaining gaps.**

- This is not an equilibrium with no last date. Best plans and unbeaten ballots are not proved here, and
  the witness has neither.
- A surge in costs is left out. The levy's size is a rule, not a vote.
