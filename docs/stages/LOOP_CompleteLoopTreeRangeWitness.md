# Production on the event tree: yearly witness and NEGATIVEs

Module: `CompleteLoopTreeRangeWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `yearly_tree_witness` (non-vacuity): capital share `0.33`, compute share
  `0.05`, depreciation `0.08`, curvature two, patience `0.96` and `0.94`, both
  households working, each with labour share `1/2`. A budget cut comes with
  chance `1/4`. The levy of 150 units, `0.75` per cent of output, covers a
  quiet date and not a cut, so the node after a cut is closed. Compute is
  scarce at the starting capital, so there is a rent there. `tree_from_plain`
  applies, with one capital range for every length of the tree.

## What is assumed

- The yearly numbers above; the chances, the levy and the switch are those of
  `CompleteLoopRepairRisk`.
- The conditions of `tree_from_plain` for this economy, as checked in the file.

## What fails

- `old_conditions_NEGATIVE`: on that economy no constants meet
  `CompleteLoopTree.THyp`, because income is zero at zero capital.
- `uniform_floor_NEGATIVE`: with financing closed at every node, no positive
  floor holds on trees of every length. Drops the closures from the floor.
- `full_depreciation_floor_NEGATIVE`: with `δ = 1` a closed root leaves
  nothing to its children. Drops `δ < 1`.

## Where it stops

- The numbers are an example and are not fitted to data.
- Rent is shown to be positive at the root only.
- This is the finite-tree witness; the infinite tree is in
  `CompleteLoopTreeRangeInfiniteWitness`.
