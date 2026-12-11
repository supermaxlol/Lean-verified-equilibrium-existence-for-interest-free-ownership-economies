# Stage 891 — ShareWeightedVoting (one share, one vote: the voted rule still never changes)

File: [`formal/ShareWeightedVoting.lean`](../../formal/ShareWeightedVoting.lean) (4 audited declarations; imports Mathlib, `VotedOwnership`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 890 fixed the voting weights. Here each household votes with its current share, so the
weights move with the shares. This is Stage 882's `votedPath` with `wt s = s`.

* `above_shrinks`, `below_grows`: under any issuance rule in `[0,1]`, the share weight above the
  equal share does not rise and the weight below does not fall. Issuance moves shares toward
  `1/n` and nobody crosses it.
* `step_frozen`: one step of the share-weighted voted path keeps the vote. If the vote was `1`,
  nothing moves (pro-rata issuance leaves shares unchanged). If it was `lo`, the side that won
  grows and the side that lost shrinks.
* `share_rule_frozen`: along the whole share-weighted voted path, the vote at every date is the
  date-0 vote.

So under share-weighted voting too, today's vote cannot steer later votes.

## Not claimed

Other share-dependent weights, for example concave or capped votes.
