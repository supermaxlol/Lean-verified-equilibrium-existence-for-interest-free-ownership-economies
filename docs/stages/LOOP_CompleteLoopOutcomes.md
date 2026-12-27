# One outcome or many, when people differ and when compute is short

Module: `CompleteLoopOutcomes.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopOneOutcome` has a continuum of outcomes and a case with exactly one. Both
are about households whose claims are in proportion to their labour, and the case
with one needs plenty of compute. Here people differ, and compute may be short.

## Many, when people differ

- PROVED `split_kept`: take an outcome with the split of the levy held at `τ`. When neither
  those who hold less of the claims than of the labour, nor those who hold more, carry
  the vote at any node, the same plans are an outcome when every split on the ballot may
  be proposed.
- PROVED `held_outcomes`: one band for capital and one floor on compute serve every split
  held on the ballot. So the splits below are outcomes of one economy.
- PROVED `unanimity_many`: when no group short of everybody can carry a change, one economy
  has an outcome for every split on the ballot. Households may differ in labour, claims,
  patience and curvature, within `VoteBase` and the condition `hj` below.
- PROVED `even_vote_many`: the same when neither those who work nor the owners who never
  work carry the vote on their own. Those who work are of one kind and of any sizes,
  and the owners may differ, within the same conditions.
- PROVED `even_witness`: two workers who start with nothing and two owners who never work,
  one vote each, more than half to carry a change. Yearly numbers, real shocks,
  closures. For every part of the levy from none to all there is an outcome in which
  that part falls on claims, and the rest on wages, at every node.

A split shares the levy between claims and wages, not between persons. Workers who save
hold claims later and bear part of what falls on claims. In these economies nothing
settles the split: each one on the ballot lasts once it is there.

## NEGATIVE

- `split_moves_NEGATIVE`: at a node with a levy, if every member of some decisive group
  would owe less under another split on the ballot, the plans are not an outcome. So
  `split_kept` fails when a side that is decisive has something to gain. It does not say
  where the split goes, and it says nothing when the split is already where the
  decisive side wants it.

## One, when compute is short

- PROVED `same_compute_same_outcome`: households are in proportion, of any sizes, and
  financing is open at every node. Compute may be short, may wear out and may be
  built, and shocks may be real. Take two outcomes with the same floor on compute, in the
  same band, that keep the accounts of the loop at every node (`Banded`). Let them have the
  same split and the same compute at every node. Then they have the same claims, capital
  and consumption at every node.
  Technology has to meet two conditions. Output for each unit of capital falls by at
  least a part `e` of the rise in capital (`Falls`), and `(α + γ - t) e > γ` for the
  largest part `t` of output that the levy can take from claims. The core's technology has
  `e = 1 - α / (1 - γ)`.
  The voted share of investment is not claimed to be the same. Two shares can build the
  same compute when there is nothing to choose between.
- PROVED `short_witness`: yearly numbers, two households of different sizes, a levy that is
  1% or 2% of output by chance, the split fixed at one half, financing always open, and
  compute that is short at the start.
- `CompleteLoopOneOutcome.many_witness` shows that the split has to be the same. Its compute is
  plentiful: with the same compute and other splits the claims differ.

## The steps for short compute, each PROVED

- `return_falls`: the rent of short compute is paid to claims, so the return is more than
  output at the margin. At the same compute, levy, split and investment it still falls
  when capital rises, by a named amount, when `(α + γ - t) e > γ`.
- `euler_tree`: what a unit of saving is worth on the tree, for a household that carries
  claims while financing is open.
- `even_floor`: one floor on consumption for all nodes, however unlikely a node is. It is for
  a household whose pay has a floor above zero at every node, so not for an owner who
  never works.
- `never_apart`: two paths that part once keep parting, by a fixed factor, along some
  history. A top on one path's consumption and a floor on the other's forbid it.

## Conditions

- All of it is for economies that meet `VoteBase`, on a tree that meets `InfOK`. `hj` asks a
  household that never works to be impatient enough: `β (1 - δ) ^ (1 - σ) < 1`. It must start
  with some claims.
- The two theorems on many outcomes ask that no side carries the vote. A rule under which
  not even everybody can carry a change meets that too, and then says little. In
  `even_witness` three votes of four carry a change.

## Limits

- The vote on new compute can have two answers, with the split fixed and compute short: on two dates (`CoreTwoAnswers`), and with no last date when
  compute is dear (`CoreTwoAnswersForever`). When it has only one is **OPEN**. A voter on investment counts the next dates' incomes and not
  the compute left after them, so the outcome is not the best plan of one owner.
- Whether there is one outcome when people differ, the split is fixed and nobody can
  move it, is **OPEN**.
- `same_compute_same_outcome` needs financing open at every node. After a failed repair a
  household may want to save more than it can, and this proof does not cover that.
  `CoreForgetsStart.one_outcome_with_closures` does, with the same split, the same path of
  compute and people in proportion. `CoreShortAndShut` has an example with short compute.
- It compares outcomes inside one band. The existence theorem gives an outcome in a band. It
  does not say that every outcome is in one.
- In `even_vote_many` those who work are of one patience and one curvature, with first
  claims in proportion to their labour.
