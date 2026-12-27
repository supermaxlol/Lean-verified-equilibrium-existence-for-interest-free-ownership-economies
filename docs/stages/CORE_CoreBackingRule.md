# A rule on what counts as good backing, revised by what it brings

Module: `CoreBackingRule.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Nobody borrows in the core, so nothing is pledged. **Backing** here is capital that the rule in force recognises as a thing
new claims may be issued against. Where the rule recognises nothing, nobody can add to claims.

The circle: the rule names a kind of capital, that kind is financed, it shows a loss that is taken out of output, the rule reads the
loss, and it is revised. A kind that was not financed shows nothing. **The circle is closed along histories, not through people's
choices**: how much a kind loses is data. A rule that reads how much is made, which people do choose, is in `low_standard` here and in
`CORE_CoreSharpRule.md`.

## Results

- `backing_loop` (**PROVED**): there is room for the levy and the loss of every kind the rule may name, and nothing is recognised at most `k`
  dates in a row. Then there is a vote equilibrium with no last date and capital in a band above zero. At every node, what goes into
  mending and what the next rule reads are named (`BackNode`).
- `backing_iff` (**PROVED**): with room, there is an equilibrium with capital in a band above zero **if and only if** the dates in a row with nothing
  recognised have one bound for all histories.
- `low_standard` (**PROVED**): let the rule also ask for a least output. One level above zero serves every rule: a standard up to there never
  binds, and the loop lasts.
- `lock_out` (**PROVED**): what a rule stops financing it never sees again. After one bad reading a kind is out for good, whatever it would have
  lost later.
- `in_turn` (**PROVED**): a rule that names each kind in turn reads all of them again and again, and never shuts. It needs room for the loss of the
  worst kind.
- `backing_witness` (**PROVED**): yearly numbers. After one bad date the rule keeps the kind that loses 0.5% of output a year for ever, in place of
  the one that would lose nothing.

## NEGATIVE

- `one_strike_NEGATIVE`: a rule strikes a kind off for good after one bad loss, and any kind can show one at any date. On some history all kinds
  are out, and there is no equilibrium with capital in a band above zero. `strike_witness` has an economy at yearly numbers that meets
  all of its conditions.

## Limits

- The kinds are one good. They differ only by what they lose.
- The rule and how it is revised are given. They are not voted on.
- "In a band above zero" is for one band on every history. An equilibrium in which capital falls towards zero is not ruled out.
- A gate that reads people's choices smoothly, or by chance, is **OPEN**. The core takes the gate and the chances as functions of the history,
  so its fixed point would have to carry them.
