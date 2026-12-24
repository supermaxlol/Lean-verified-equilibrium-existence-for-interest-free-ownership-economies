# Votes on the tree at yearly numbers

Module: `CompleteLoopVoteTreeWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `votes_tree_witness`: the yearly economy with scarce compute. Hours are fixed, one
  of the two households starts with no claims, votes go by claims with a simple
  majority, and a levy that reacts follows a budget cut with chance `1/4` a year.
- One floor of capital and one of capacity serve trees of every length, and compute
  earns a rent at the start.
- `capacity_falls`: capacity really differs between dates — in every such
  equilibrium it falls from the first date to the next, since the rent cannot pay
  for its upkeep.
- `raise_row`: a levy that covers any shock after a failure gives at most one
  closure in a row.

## What is assumed
- The yearly numbers of this example, with the reacting levy rule and the budget-cut
  law at chance `1/4` a year.
- For `raise_row`, the institution starts viable and the repair cost after a failure
  is within what the raised levy covers.

## What fails
- No NEGATIVE in this file.

## Where it stops
- The numbers are an example and are not fitted to data.
- Nothing is claimed about which way each vote goes here, and the trees are finite,
  of every length.
