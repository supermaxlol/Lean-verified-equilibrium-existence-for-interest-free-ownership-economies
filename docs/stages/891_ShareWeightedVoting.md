# Stage 891 — ShareWeightedVoting (one share, one vote: the voted rule still never changes)

Status: PROVED

File: [`formal/ShareWeightedVoting.lean`](../../formal/ShareWeightedVoting.lean) (6 audited declarations; imports Mathlib, `VotedOwnership`). This backfill edit was not compiled and no CI verdict for it is in evidence.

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

Update (Stage 1127): inside the Stage 1024 economy with equal patience, the date-0 share-weighted vote stays the rule in force at every date (`GovernedEconomy.governed_vote_constant`). With unequal patience, saving can flip the vote (NEGATIVE).

## Witness and NEGATIVE

- `share_rule_frozen_witness` applies `share_rule_frozen` by name at `γ = 1`, `lo = 0`, shares `2 / 5` and `3 / 10`, date `t = 2`: the share-weighted vote at date `2` is the date-`0` vote.
- `share_rule_frozen_NEGATIVE` drops the single named hypothesis `hlo1` (`lo ≤ 1`): the same model with `lo = 9`. Both households start below the equal share so the date-`0` vote is `9`, but one step at rule `9` sends the shares to `0` and `-1 / 2` and the vote flips to `1` at date `1`.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED. The label is not upgraded.
