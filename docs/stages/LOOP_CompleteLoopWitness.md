# The Witness: payouts from a measured output

Module: `CompleteLoopWitness.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the complete loop with no last date, output at a node was known to whoever
hands out the goods. Here it is not. The payer sees readings of output, one for
each reader, and hands out goods from the readings alone.

## The rule

- A reading is `Near` when it is within `ε` of the truth, relative to the truth.
- Readings are `Calm` when no two of them differ by more than two near readings
  can. The payer can check this without the truth (`calm_scale`).
- When they are calm, the lowest reading over `1 + ε` is confirmed.
- When they are not, payments of that date wait for a recount. The recount
  costs a share `w` of output, charged with the levy, and it takes the place of
  the readings.
- The payer hands out at most the confirmed output and the capital that is left.

## Results

- PROVED `confirmed_safe`, `confirmed_low`: one near reader is enough, and the
  payer need not know which. What is confirmed never exceeds true output, and
  falls short of it by at most the factor `((1 - ε) / (1 + ε)) ^ 2`.
- PROVED `best_safe_rule`: with a near reader, readings that are not negative and no
  recount, no safe rule pays more than the lowest reading over `1 + ε`.
- PROVED `served_iff`: every order at a node is met exactly when the output that
  is not confirmed is at most the capital carried out.
- PROVED `witness_no_last_date`: the headline. One bound `ε0 > 0` and one band
  serve every `ε` up to `ε0` and every pattern of readings that has a near reader at
  each node and a near recount wherever there is a pause, any levy rule
  within the limits, and any run of pauses. For each there is a vote equilibrium
  with no last date in which, at every node: what is confirmed is at most what
  was produced; every order is met from what is confirmed and the old capital;
  every unit of output has a named use, the recount included; the output that is
  not confirmed is part of the capital carried out, held as part of the claims
  of those who save; claims add up to capital; and the institution's chain and
  settlement hold.
- PROVED `witness_economy`: the yearly economy with chosen hours, real risk, and
  two readers. One of them reads zero after every history that starts with a
  cut, so payments pause at every date for ever along such a history.

## NEGATIVE

- `unbounded_error_NEGATIVE`: with no bound on the error, a safe rule pays
  nothing.
- `no_pause_NEGATIVE`: with no recount, one reader who reads zero stops every
  payment from output, at a node where the other reader is exact.
- `agree_wrong_NEGATIVE`: when all readings are wrong together they agree, no
  pause comes, and more is confirmed than was made. `no_rule_sees_it`: whatever
  a rule pays on agreed readings, some true output is below it.
  `loss_on_claims`: what is overpaid is exactly what claims exceed capital by.
  A count of the capital that is left finds it, one date later.
- `last_date_NEGATIVE`: at a last date nothing is carried out, so any output
  that is not confirmed leaves an order unmet. The Witness needs a next date.

## Limits

- **The main one.** A household's income is its share of true output, not of the
  reading. Households know the economy, and only the payer works from readings. The reading decides what is
  handed out now and what stays in the store as part of claims, and a
  disagreement costs a recount.
- What each reader will read after each history is given before the equilibrium. So
  households know after which histories a pause comes.
- A pause is a recount at the same date, with a cost. Payment is not moved to a later
  date.
- The recount is assumed near. Nothing here makes a reader honest, and who
  reads is not chosen.
- `ε0` comes from the band of the core, which is not computed here.
- The cost of a recount is given, and nobody votes on `ε`.
