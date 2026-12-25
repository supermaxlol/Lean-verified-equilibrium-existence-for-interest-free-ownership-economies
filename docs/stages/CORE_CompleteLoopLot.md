# The equilibrium by lot under a vote on the levy's split

Module: `CompleteLoopLot.lean`. Label: **PROVED and PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

The split of the levy between claims and wages is settled by a finite lot.
The lot is a finite set of splits, each on the ballot, fixed before any plan
is chosen. Read the draw as made once, before the first date. After the draw
is known, the economy runs with that split at every node.

- PROVED `lot_split`: under the conditions of
  `CompleteLoopOutcomes.unanimity_many`, namely `VoteBase`, `InfOK`, the
  condition `hj` on households that never work, and no group short of
  everybody decisive at any weights, there are bounds `m0`, `M`, `c` and
  `ch`, with `0 < m0` and `0 < c`, chosen before the draw is named in the
  statement, such that after every draw from the lot there is a vote
  equilibrium with that split at every node, capital carried out in
  `[m0, M]` at every node, and compute carried out in `[c, ch]` at every
  node. The same four bounds serve every draw. The plans may depend on the
  draw, because the plan existentials sit inside the statement for each
  draw.
- PROVED `lot_endpoints_witness`: the same for the lot made of the two ends
  of the ballot. This lot is not empty. It is a witness under the same
  conditions, not a new concrete economy.
- PROVED `lot_outside_NEGATIVE`: a split off the ballot is not the split of
  any vote equilibrium at every node. So the condition that every member of
  the lot lies in `[W.tlo, W.thi]` cannot simply be dropped.

## Limits

- The lot is drawn once, before the first date, and before the plans in the
  statement are chosen. Nothing here covers a lot drawn again at a later
  date, or a split redrawn after some histories and not others. That is
  **OPEN**.
- Nobody insures the draw. There is no plan chosen before the draw, no
  payment across draws, and no claim that consumption, claims or welfare
  are the same, close, or ordered across draws. Only the split, the vote
  equilibrium property, and the four bounds are claimed for each draw.
- No chance is put on the draws. The lot is a finite set, with no weights,
  no expectation, and no claim about which draw is likely.
- The voting condition is the unanimity condition of `unanimity_many`: no
  group short of everybody is decisive, at any weights. A rule under which
  not even everybody can carry a change meets that condition too.
- Households may differ in labour, claims, patience and curvature, within
  `VoteBase`, `InfOK` and `hj`. Those conditions are carried in full in
  `lot_split`. No label from `CompleteLoopOutcomes` is raised here.
