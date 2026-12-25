# The complete loop from an institution that is out of order

Module: `CompleteLoopOutOfOrder.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopVoteTreeJoin.complete_no_last_date` starts with an institution in order. Here
the institution starts out of order: `y` in place of `x0`, where `x0` is an institution in
order that the repairs lead back to. The repair is paid from a levy on output with a cap.
Until the institution is in order nobody can add to claims.

## PROVED

- `in_order_iff`: when `y` has the charter of `x0`, the institution is in order after a date
  exactly when that date's levy covers the cost. It does not matter how far out of order `y` is.
- `survives_iff`: with shocks that take no money and raise no cost, **which starts survive.** Let the
  cap on the levy be `L` and the cost of administration `A`. Some levy rule under
  the cap brings the institution in order from some date on for good if and only if `A < L`,
  or `L = A` and the stock at the start is at least `A`. Nothing else about the start counts.
- `capped_in_order`: how long it takes. With `A < L` the rule that levies what is missing, up to the
  cap, has the institution in order after `T + 1` dates when
  `2 A ≤ stock + L + T (L - A)`.
- `start_out_of_order`: the complete loop with no last date from such a start. There is a vote
  equilibrium in a band above zero, with every use of the levy named at every node. No
  household adds to its claims while the institution is out of order. After `T + 1` dates it
  is in order for good.
- `refound_first`: an institution whose powers are captured. Its charter is changed
  before the first date (`refound`): the charter comes from `x0`, and the money, the costs and the disorder stay
  as they are. Then the loop runs as above.
- `voters_refound`: the households see to that themselves. Compare the economy after the change
  with any economy that keeps the captured charter, where financing stays shut. If the
  households that fail the condition on patience are not decisive, keeping the charter does
  not carry. If the others are decisive, the change carries.
- `out_of_order_witness`: yearly numbers. One office holds every power, no money, no facility and
  the evidence is spoiled. The levy may take 1.5% of output. The institution is in order
  from the third date on, and all households want the change.

## NEGATIVE

- `low_cap_NEGATIVE`: with the cap at or below the cost, and less than two administrations
  within reach, no levy rule under the cap ever brings the institution in order, whatever
  the shocks.
- `captured_NEGATIVE`: when one office holds every power, no run of actions and shocks of any
  length brings the institution in order. So the change of charter has to come first.

## Limits

- `start_out_of_order` leaves out shocks that take the stock or raise the cost, because under a cap
  below two administrations such shocks can come again and again. `repair_first` allows any
  shocks, for a levy rule whose failures come at most `k` in a row.
- The change of charter is one act before the first date and costs nothing. Who may
  carry it out is a question about law. Here it is voted on.
- That financing is shut while a charter is captured is an assumption of the model: new
  claims wait until the institution is in order.
- The comparison of `voters_refound` is with any allocation under the captured charter that
  exists. That one exists with no last date is not claimed.
- The limits of `complete_no_last_date` and `shut_never_carries` hold here.
