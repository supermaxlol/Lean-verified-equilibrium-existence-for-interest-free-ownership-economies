# Surges in the cost of administration that last

Module: `CompleteLoopRepairSurge.lean`. Label: **PROVED** for surges bounded in number, with the gaps
named below. Author: Shehzad Ahmed.

A surge doubles what administration costs, and the cost does not come back down. The tight levy reads
the first cost, so it is too low after a surge. The levy here reads the cost in force and refills the
stock.

| Result | Content |
| --- | --- |
| `cost_surges` | After `k` surges administration costs `2 ^ k` times what it did, under any levy. |
| `refill_stock`, `refill_zero` | After any shocks the stock is at most one administration at the cost in force and the reserve. Administration is paid in full. |
| `refill_tight` | Without surges and without a reserve it is the tight levy. |
| `refill_row` | Failures in a row are at most the surges on the history and one more. |
| `votes_surge` | Existence with votes on every finite tree with at most `N` surges on any history, with every use of output named. |
| `surge_witness` | Yearly numbers. A cut and then a surge close financing twice in a row, and the next quiet date opens it at the doubled cost. |

**NEGATIVE.** `endless_surge_NEGATIVE` and `all_output_NEGATIVE`: if surges never stop, no levy rule keeps
financing open, even one that may take all of output.

**Remaining gaps.**

- The bound on surges cannot hold on the tree with no last date. Surges that pass are the case for that
  tree. They are in `CompleteLoopRepairReserve`.
- Without a reserve a surge always closes financing for one date.
- The levy's size and the reserve are a rule, not a vote.
