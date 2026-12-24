# Votes on a levy that changes hours, with no last date

Module: `CompleteLoopHoursVoteCut.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`idle_votes`: from the conditions of `SplitCore`, all on primitives, there is a vote equilibrium on the tree of all histories
in which the split of the levy moves hours, output and compute rent. No condition says how fast compute wears out or that it is
scarce. Firms use at most the compute they would want under the heaviest levy on wages. The rest stands idle and earns nothing.

`split_votes`: when compute is scarce at the start and wears out fast enough (`SplitBase`), none is ever idle, and the
equilibrium is one of the economy with no such rule on use.

One band for capital and one for capacity serve every set of shocks, every levy up to the bound, every pattern of at most `k`
closures in a row, and all chances.

Proof: vote equilibria on every cut of the tree with one band, their limit node by node, plans that catch up with every rival,
slopes that pass to the limit, and the gain bound of `CompleteLoopTreeGain`.

Limits: at least one household can work. One that never works starts with some claims and has `β (1 - δ) ^ (1 - σ) < 1`. The cap on use is a rule. Without it, and with idle compute, existence is **OPEN**.

The loop on top of it, with its witnesses, accounts and NEGATIVE, is `CompleteLoopHoursVoteJoin`.
