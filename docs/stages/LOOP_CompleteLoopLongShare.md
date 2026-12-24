# The smallest owner's share in the long run

Module: `CompleteLoopLongShare.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopAmendShare` tells when a share of claims grows from one date to the
next, with an economy of two dates. Here there is no last date.

## PROVED

- `share_test`: the exact test at every node. A household's share grows exactly when
  what it earns from work beyond its share is more than what it consumes beyond
  its share.
- `idle_ratio`: two owners who never work, with the same patience and the same
  curvature. At every node of every vote equilibrium their claims stay in the ratio
  they started with. No vote, levy, closure or shock moves it. So for owners who
  live from claims, being small is neither made worse nor made good.
- `scaled_ratio`: the same for two households that work. One with `t` times the labour and
  `t` times the first claims of another holds `t` times its claims at every node.
- `euler_line`, `euler_ge`: what a unit of saving is worth, in a certain future with open
  financing. It is worth what it gives when the household carries claims, and never
  more than it costs.
- `less_patient_vanishes`: a certain future with financing always open, and two owners
  who never work with the same curvature. The claims of the less patient one, as a
  share of all claims, fall below any level: they are at most `q0 * θ ^ t` of the
  other's, with `θ = (β i / β j) ^ (1 / σ) < 1`.
- `long_share_witness`: a yearly economy with one worker and three owners who never
  work. Two of them are alike and one is less patient.

These are answers to the question whether the smallest share grows. Among owners who
never work it does not: it stays in proportion, or it goes to zero.

## NEGATIVE

- `no_vote_helps_NEGATIVE`: there is no vote equilibrium in which the smaller of two
  such owners who are alike ever closes the gap.

## Limits

- `idle_ratio` is about the ratio of one owner's claims to another's. Their share of all
  claims can still move with what workers save.
- `idle_ratio` and `less_patient_vanishes` are about owners who never work and have
  the same curvature. For a household that works the test at each node is exact, and
  where its share goes in the long run is in `CompleteLoopLongShareWorkers`.
- `less_patient_vanishes` needs a certain future and open financing.
