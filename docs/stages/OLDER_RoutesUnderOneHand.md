# Routes, required gates and joint control in any access network

Module: `RoutesUnderOneHand.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1830 to 1836 and 2010 to 2012 study one drawn network, take the list of
required gates as given, and remove one gate at a time. This file states the same
things for every network, of any size, and for gates that fail together because one
institution stands behind them.

It uses the network, routes, cut sets and eligibility of Stages 1829, 1833 and 2012,
and the governance of Stage 1839. Only sets of gates and their controller are new.

## Results

- `cut_iff_blocks` (**PROVED**): a set of gates is a cut exactly when no route is
  eligible once all of them withhold approval.
- `required_iff` (**PROVED**): the required gates are not a list one must supply.
  They are exactly the gates that separate the start from the goal.
- `controller_blocks_iff` (**PROVED**): an institution can shut access exactly when
  the gates it is behind form a cut.
- `apart_not_cut` (**PROVED**): when two routes share no gate under the same
  controller, no single controller can shut access.
- `edges_say_nothing` (**PROVED**): for every number `n` there is a network where a
  gate with `n` ways out is not critical and a gate with one way out is.

## Witness and NEGATIVE

- `two_verifiers_witness`: two verifiers with separate controllers, no controller can
  shut access.
- `one_parent_NEGATIVE`: the same network under one parent. The parent can.
- `one_operator_NEGATIVE`: in the network of Stage 1829 no verifier is critical, but
  one institution runs all three, and it can shut access alone. So the removal of
  one gate, as in Stage 1835, does not show that access survives a refusal.

## Limits

- Who controls whom is given here. `AuthorityFromTies` derives it.
- The converse of `apart_not_cut` for single gates is Menger's theorem and is not
  proved.
- A network is a map of rules. That a real network looks like it is a matter of
  evidence.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1830: the list of required gates.
- 1831: the independence of alternative routes.
- 1834 to 1836, 1866, 1972 and 2010 to 2012: any network in place of one, sets of gates, and failure under common control.

The older statements and their labels are unchanged. This result stands beside them.
