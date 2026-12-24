# One outcome or many, when people differ and when compute is short

Module: `CompleteLoopOutcomes.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopOneOutcome` has a continuum of outcomes and a case with exactly one. Both
are about households whose claims are in proportion to their labour, and the case
with one needs plenty of compute. Here people differ, and compute may be short.

## Many, when people differ

- PROVED `split_kept`: when neither those who hold less of the claims than of the labour,
  nor those who hold more, carry the vote at any node, the split of the levy in force
  stays, and it could be any split on the ballot.
- PROVED `unanimity_many`: when everybody has to agree, there is an outcome for every split
  on the ballot, however people differ in labour, claims, patience and curvature.
- PROVED `even_vote_many`: the same when neither those who work nor the owners who never
  work carry the vote on their own. Those who work are of one kind and of any sizes,
  and the owners may differ in any way.
- PROVED `even_witness`: two workers who start with nothing and two owners who never work,
  one vote each, more than half to carry a change. Yearly numbers, real shocks,
  closures. For every part of the levy from none to all there is an outcome in which
  the owners pay that part at every node.

So the economy does not settle who pays. When the two sides are even in votes, each of
these splits lasts once it is there.

## NEGATIVE

- `split_moves_NEGATIVE`: at a node with a levy, if a decisive group would owe less under
  another split on the ballot, the split in force is not an outcome. So the choice is
  open only while no side carries the vote.

## One, when compute is short

- PROVED `same_compute_same_outcome`: households are in proportion, of any sizes, shocks
  are real and financing is open. Compute may be short, may wear out and may be
  built. Two outcomes in a band with the same split and the same path of compute have
  the same claims, capital and consumption at every node. So with the split fixed
  two outcomes can differ only through how much compute is voted for.
- PROVED `short_witness`: yearly numbers, two households of different sizes, a levy that is
  1% or 2% of output by chance, and compute that is short at the start.
- `CompleteLoopOneOutcome.many_witness` shows why the split has to be the same: with the
  same compute and other splits the claims differ.

## The steps for short compute, each PROVED

- `return_falls`: the rent of short compute is paid to claims, so the return is more than
  output at the margin. It still falls when capital rises, by a named amount, when
  `(α + γ - t) e > γ`. `fixedL_falls` gives `e = 1 - α / (1 - γ)` for the core's technology.
- `euler_tree`: what a unit of saving is worth on the tree, with real risk.
- `even_floor`: one floor on consumption for all nodes, however unlikely a node is.
- `never_apart`: two paths that part once keep parting, by a fixed factor, along some
  history. The floor and the top of consumption forbid it.

## Limits

- Whether the vote on new compute can have two answers, with the split fixed and compute
  short, is **OPEN**. A voter on investment counts the next dates' incomes and not
  the compute left after them, so the outcome is not the best plan of one owner.
- Whether there is one outcome when people differ, the split is fixed and nobody can
  move it, is **OPEN**.
- `same_compute_same_outcome` needs financing open at every node. After a failed repair a
  household may want to save more than it can, and this proof does not cover that.
- It is about outcomes whose capital and capacity stay in a band above zero. The existence
  theorem gives one.
- In `even_vote_many` those who work are of one patience and one curvature, with first
  claims in proportion to their labour.
- The floor on capacity may differ from split to split.
