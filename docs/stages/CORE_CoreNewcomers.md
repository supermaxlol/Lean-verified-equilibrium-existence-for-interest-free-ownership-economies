# People who join the economy with nothing

Module: `CoreNewcomers.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core everybody is there from the first date. `CoreFamilies` lets people be born
into families that are already there. Here somebody joins who has no family in the
economy and brings no claims. Before that this person earns, uses, holds and owes nothing, and
has no vote. From then on the person works, saves, owns and votes like everybody else.
A newcomer lives on the net wages of the node where it joins, and can save from them.

`A j n` says that person `j` is there at node `n`, so who joins, and when, may depend on
what has happened. `Joins` holds the conditions on `A` and on labour.

## Results

- `births_loop` (**PROVED**): the complete loop with no last date when people join. Every
  link of the core holds at every node, and those who have not joined have no part in any
  of them (`JoinBooks.away`). No coalition of people who are there gains from another
  split or another investment.
- `joins_equilibrium` (**PROVED**): the vote equilibrium alone, for any shocks and levies in
  the core's limits. A person's plan is judged from the node where the person joins.
- `join_limit` (**PROVED**): the step behind it. On the way to the limit everybody works a
  little before joining. That part goes to zero, and what was saved from it goes with it.
- `births_witness` (**PROVED**): one person starts alone and owns everything. If the first
  shock is no cut, a second joins with nothing. From then on each does half of the work,
  both earn the same from it, and neither carries a ballot alone.

## NEGATIVE

- `born_with_nothing_NEGATIVE`: somebody who joins at a node with no claims and no labour
  there can't live. It needs three things: the person is there at the node, has no labour
  at that node, and was not there just before (or owns nothing, at the first node). Then
  no plans, claims and capacity keep the conditions, whatever labour comes later. So a
  newcomer needs work from its first date, or a gift, and gifts to newcomers are not in
  this file.

## Limits

- Finitely many people ever join, on the whole tree. Endlessly many newcomers stay
  **OPEN**. The band for capital and the voters' weights use a finite list of people.
- Nobody joins, and nobody's labour rises, at a node right after one with financing closed
  (`Joins.shut`). Only the proof stands behind this. No counterexample is known. At a
  closed node no capital can be added beyond what is left of the old, and the proof's
  floor for capital uses that nobody expects more work next.
- Labour adds up to one at every node. A newcomer takes over a part of the work, and the
  total does not grow. Steady growth is in `CoreGrowth` and is not joined to this file.
- Whoever has joined stays for ever and keeps at least a fixed amount of labour, or is an
  owner who is there from the start, never works and is not too patient. Death is
  in `CoreFamilies`, inside a family.
- Who joins, when, and how much each works are data. Nobody chooses them. Nobody votes or
  plans for those who have not joined.
- Arrivals are known in advance in one sense. After every history everybody knows who
  joins, and what each history's chance is. So an arrival is a surprise only as far as the
  shocks are. An arrival that nobody thought possible is not here.
- The voting rule at a node must give no weight to somebody who is not there and owns
  nothing (`Joins.no_vote`). Votes by claims do so. Votes by heads have to count only the
  heads that are there.
- `D.ℓ`, the first amounts of labour in the core's conditions, is used in the proof only.
  It has to be positive for each newcomer. The economy with the newcomers does not contain
  it.
