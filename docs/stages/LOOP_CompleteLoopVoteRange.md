# The votes' capital range, derived for small capacity floors

File: `formal/CompleteLoopVoteRange.lean`. Builds on `CompleteLoopVoteCRRAChain`
and `CompleteLoopVoteHours`.

## What stops being assumed

`CompleteLoopVoteCRRA` assumed a capital range (`top`, `bot`), a range of
returns (`ret_lo`, `ret_hi`) and bounds on discounted factors (`hk`, `hρ`,
`hr`). Here they are derived from technology, patience and the levy.

- `range_for_small_floors` (**PROVED**): there is a level `cl0 > 0` such that
  every capacity floor in `(0, cl0]` has bounds that meet all the conditions
  of the votes.
- `votes_from_primitives` (**PROVED**): for every such floor a vote
  equilibrium exists and the milestone chain closes at every date.
- `hours_votes_from_primitives` (**PROVED**): the same with chosen hours.
- `floors_witness` (**PROVED**, non-vacuity): the two-ballot economy at every
  small floor. Net wages at date 0 are 45 under votes by claims and 60 under
  one household one vote. `hours_floors_witness` does the same with chosen
  hours.

## Why the floor must be small

Upkeep of the floor is the first call on the rent, and the rent falls with
capital. One fixed floor cannot be paid at every low level of capital. For
each floor the least capital is the level where the floor is one fixed part
of demand for compute.

`high_floor_NEGATIVE` (**NEGATIVE**): put the floor at the starting capacity
and make capacity dearer. Every condition on technology, patience and the
levy still holds. The rent of date 0 cannot pay the upkeep, and no bounds
meet the conditions.

## Gaps

- **Patience (OPEN).** The proof asks `β_j (1-δ)^(1-σ_j) < 1` with curvature
  above one. At depreciation 0.08 and curvature 2 that is patience below
  0.92. `CompleteLoopCapitalRange` covers every patience below one, but its
  economy has one output function for all dates. Here output moves with
  voted capacity, so it does not apply as it stands.
- One curvature, labour with the most patient, and starting claims of at
  least `ℓ_j (1 - alo (1 - r))` are still asked.
- `cl0` is proved to exist and is not computed.
