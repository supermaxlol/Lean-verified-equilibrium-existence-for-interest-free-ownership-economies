# The milestone chain with CRRA owners

Module: `CompleteLoopChainCRRA.lean`. Label: **PROVED** with slack compute capacity and
disturbances that respect the levy bound. Author: Shehzad Ahmed.

`crra_chain_closes`: one path with CRRA owners facing the production core's changing return
forever (`CompleteLoopCRRAInfinite`) and, at every date, Events, Evidence, Recognition, Contracts
(escrow by share summing to the levy), Financing, Production (factor payments, compute at unit
cost), Household income (wages less levy, nonnegative), Saving (infinite-horizon CRRA optimum),
Ownership, Governance (K_I, OWRV kernel), Settlement (capital law, goods balance).

- `crra_chain_witness`: capacity-64 witness, curvature 2, any disturbance path without cost surges.
- `crra_chain_cost_surge_NEGATIVE`: a cost surge every date breaks the levy bound for every `u > 0`;
  workers' net wage turns negative.
