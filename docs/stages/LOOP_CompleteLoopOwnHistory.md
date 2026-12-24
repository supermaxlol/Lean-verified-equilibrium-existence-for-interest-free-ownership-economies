# Own history: a true record is enough to prove a claim

Module: `CompleteLoopOwnHistory.lean`. Label: **PROVED**, with NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `own_history` | Two economies that agree on a household's record up to a node (first claims; each date's consumption, labour, public return, wage and levy rates per claim and per unit of labour) give it the same claims brought in, claims carried out, dues and income at that node. |
| `own_history_witness` | The same on `risk_witness`: household 0's record after a first cut is unchanged when household 1 carries one more claim out of the root in a second allocation that obeys the accounting (not claimed an equilibrium). |
| `own_history_drop_NEGATIVE` | Leave the root date's consumption out, and two different claims brought in at the next node fit what remains. |

Built on `CompleteLoopVoteTreeChain.owes`, `CompleteLoopVoteTreeHouse.cN` and the infinite tree of `CompleteLoopVoteTreeCut`; witness economy from `CompleteLoopVoteTreeJoin.risk_witness`.

Limits. The record is assumed true. This shows a true record is enough to prove a claim; it does not show that a record is true. No measurement, attestation or equilibrium is claimed in `own_history`.
