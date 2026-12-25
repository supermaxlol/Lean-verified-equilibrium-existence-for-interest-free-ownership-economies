# The core with steady growth and no last date

Module: `CoreGrowth.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Skill grows by the factor `Γ` a date and every family by the factor `H`, so labour in
units of skill grows by `G = Γ H`. The core is stationary. This file shows that the
growing economy is the core in other units, and reads the core's equilibrium back.

Stocks of date `t` are divided by `G ^ t` and flows too. Wear becomes
`1 - (1 - δ) / G`, compute's wear likewise, and patience becomes `β w Γ ^ (1 - σ)`,
where `w` is the weight on the number of members.

## PROVED

- `out_unit`, `demand_unit`, `rent_unit`: output, compute demand and rent scale.
- `det_base`: the economy without growth meets the core's conditions.
- `idle_owner_cond`: the condition on owners who never work. Growth in skill leaves it
  as it is. Growth of families makes it harder.
- `grow_of_core`: a vote equilibrium of the core with no last date is an equilibrium of
  the growing economy, `GrowEq`, written in levels with the economy's own patience,
  wear and technology: best plans, clearing, building, both votes and the goods
  balance at every node.
- `growing_loop`: the complete loop with growth and no last date. It rests on
  `CompleteLoopVoteTreeJoin.complete_no_last_date`.
- `capital_passes`: with growth, capital passes every bound on every history.
- `growing_witness`: skill grows 2% and families 1% a year, with real cuts that close
  financing.

## NEGATIVE

- `too_fast_NEGATIVE`: drop the condition on patience. Then the value of every plan
  that keeps to the economy's size falls below any number.

## Limits

- Growth is given. Nobody chooses it and no research makes it.
- Growth is steady and the same for all. Labour shares stay fixed, and no new
  family is born.
- Members share the family's claims equally. New members have their part from the date
  they come.
- The levy is a part of output, so the institution's cost in goods grows with the
  economy. The same holds for the least capacity.
- Hours are fixed (`work = 0`). Chosen hours, as in the core's `HEcon`, are not covered.
- The price of compute in goods and the cost of building it stay fixed.
- `too_fast_NEGATIVE` is about values, not about the absence of an equilibrium.
