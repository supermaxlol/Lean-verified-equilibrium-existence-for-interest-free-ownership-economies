# One outcome or many, when people differ and when compute is short

Module: `CompleteLoopOutcomes.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopOneOutcome` has a continuum of outcomes and a case with exactly one. Both
are about households whose claims are in proportion to their labour, and the case
with one needs plenty of compute. Here people differ, and compute may be short.

## Many, when people differ

- PROVED `split_kept`: under `VoteBase` and `InfOK`, take an outcome with the split held
  at `τ` in `[tlo, thi]`, with capital and capacity above zero at every node. When neither
  those who hold less of the claims than of the labour, nor those who hold more, are
  decisive at that outcome's weights at any node, the same plans are an outcome when
  every split in `[tlo, thi]` may be proposed.
- PROVED `held_outcomes`: under `VoteBase`, `InfOK` and `hj`, one band for capital and
  one floor on compute serve every split held in `[tlo, thi]`, with capital and capacity
  above zero. These are held-split outcomes. `split_kept` is what removes the holding,
  under its non-decisive conditions.
- PROVED `unanimity_many`: when no group short of everybody is decisive at any weights,
  one economy has an outcome for every split in `[tlo, thi]`. Households may differ in
  labour, claims, patience and curvature, within `VoteBase`, `InfOK` and `hj` below.
- PROVED `even_vote_many`: the same when neither those who work nor the owners who never
  work are decisive at any weights. Those who work have one patience and one curvature,
  with first claims in proportion to labour, and may be of any sizes. The owners may
  differ, within the same conditions.
- PROVED `even_witness`: two workers who start with nothing and two owners who never work
  and differ in patience, one vote each, more than half to carry a change. Yearly
  numbers, real shocks, closures. For every part of the levy from none to all there is
  an outcome in which that part falls on claims, and the rest on wages, at every node.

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
  same band, that keep the accounts of the loop at every node (`Banded`, with
  `NodeLinks` at every node: capital owned, dues, income, saving, carrying and the
  capacity law). Let them have the
  same split and the same compute at every node. Then they have the same claims, capital
  and consumption at every node.
  Technology has to meet two conditions, with `e` not below zero. Output for each unit
  of capital falls by at least a part `e` of the rise in capital (`Falls`), and
  `(α + γ - thi * lbar) e > γ`. For the core's technology `fixedL`, under `Regular` and
  `α + γ < 1`, `e = 1 - α / (1 - γ)` (`fixedL_falls`).
  The voted share of investment is not claimed to be the same. Two shares can build the
  same compute when there is nothing to choose between.
- PROVED `short_witness`: yearly numbers, two households of different sizes, a levy of
  1% of output at the first node and then 1% or 2% by the last shock, the split fixed
  at one half, and financing always open. Compute earns a rent at the first node. The
  outcome is in a band (`Banded`), and the same claims, capital and consumption hold
  against another `Banded` outcome with the same compute at every node.
- `CompleteLoopOneOutcome.many_witness` shows that the split has to be the same. Its
  compute is plentiful and does not wear out, the levy is 1% at every date, and one
  floor serves every split from none to all. With the same capacity and other splits
  the claims differ. Each split is held at every date. No movement of the split over
  time is shown.

## The steps for short compute, each PROVED

- `return_falls`: for a market meeting `MktReg` and `Falls`, with compute and capital
  above zero, capital not falling, `t` at most `α`, and investment at most the rent,
  the return falls when capital rises, by a named amount, when `(α + γ - t) e > γ`.
- `euler_tree`: what a unit of saving is worth on the tree, for a household that carries
  claims while financing is open.
- `even_floor`: under `VoteBase` and `InfOK`, in a vote equilibrium with returns not
  below zero, one floor on consumption for all nodes, however unlikely a node is. It
  is for a household whose pay has a floor above zero at every node, so not for an
  owner who never works.
- `never_apart`: an abstract step. Two Euler paths with positive chances, a positive
  floor on one consumption path, a top on the other, a transfer bound between their
  capital paths, and a return gap by a fixed factor when capital parts, cannot part.
- `subsum_sharp`: an exact discounted-chance sum, under `IChance` and patience below
  one. It is a step in the floor argument, not an outcome result.

## Conditions

- The headline results use `VoteBase` and `InfOK`, but not every step uses both.
  `VoteBase` includes `Regular`, the market conditions, patience below one, curvature
  above one, labour shares adding to one, a ballot inside `[0, 1]`, `cap_ok` and
  `wage_ok`, first claims adding to one with labour or claims for each household, the
  work and building conditions, a quota of at least one half, and continuous weights.
  `InfOK` bounds levies by `lbar`, has financing open or closed with at most `k`
  closures in a row, and positive chances that add up. `hj` is the alternative for a
  household with no labour: `β (1 - δ) ^ (1 - σ) < 1`. With `VoteBase` it then starts
  with some claims. `split_kept` and `same_compute_same_outcome` do not use `hj`.
- The two theorems on many outcomes ask that no side is decisive at any weights. A rule
  under which not even everybody can carry a change meets that too, and then says
  little. In `even_witness` three votes of four carry a change.

## Limits

- Whether the vote on new compute can have two answers, with the split fixed and compute
  short, is **OPEN**. A voter on investment counts the next dates' incomes and not
  the compute left after them, so the outcome is not the best plan of one owner.
- Whether there is one outcome when people differ, the split is fixed in `[tlo, thi]`
  and nobody can move it, is **OPEN**. The many-outcome results do not settle it.
- `same_compute_same_outcome` needs financing open at every node. After a failed repair a
  household may want to save more than it can, and this proof does not cover that.
- It compares outcomes inside one band. The existence theorem gives an outcome in a band. It
  does not say that every outcome is in one.
- In `even_vote_many` those who work are of one patience and one curvature, with first
  claims in proportion to their labour.
