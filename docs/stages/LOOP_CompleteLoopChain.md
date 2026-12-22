# The milestone chain on one path of the complete production core

Module: `CompleteLoopChain.lean`. Label: **PROVED** for the chain on the production core with
log owners, slack compute capacity and disturbances that respect the levy bound. Author: Shehzad Ahmed.

| Link | Where it holds on the path |
| --- | --- |
| Events | The date's disturbance strikes the institution, then the maintenance action responds (Stage 1862). |
| Evidence | `KEvidence` every date: provenance sound (1814), admissible under the recognition rulebook (1815); evidence renewed each date. |
| Recognition | The recognition gate specification is the starting one at every date (`spec_instPath`) and interoperable with the financing gate (1850). |
| Contracts | The levy is escrowed in each owner's name by ownership share; escrow claims sum to the levy (`prodPathE`). Paid from wages, so owners' consumption is unchanged. |
| Financing | Levy = share `u` of output times the maintenance funding, `4 × adminCost`. |
| Production to Settlement | `loop_closes_production`: output from the price leg, factor payments, log-optimal owners, issuance at book value, ballot = shares, institution in K_I and the OWRV kernel, saving = investment. |
| Workers | Workers may own claims; under income growth holding none is optimal. |

- `chain_closes` (PROVED): all of the above on one path.
- `chain_witness`: `witY` at `u = 1/2000` under every disturbance path with no cost surge.
- `cost_surge_NEGATIVE`: a cost surge every date doubles funding every date; for every `u > 0`
  the levy bound fails and no path has the production properties.

The Lean docstring lists three pieces as not on this path. Each now has its own chain:
CRRA owners in `CompleteLoopChainCRRA` (`crra_chain_closes`), binding compute capacity in
`CompleteLoopRationed` (`rationed_chain_closes`), and saving workers on rationed output with a
changing return and varying funding in `CompleteLoopSavingWorkers` (`saving_chain_closes`, full
depreciation). The three are separate chains: one path with CRRA owners and saving workers together
is not built.
