# An equilibrium with loans on every finite tree

Module: `CompleteLoopBorrowTree.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

The economy of `CompleteLoopVoteTree`, with one change: a household may owe claims, up to a limit
`s j n` at each node. Claims less debts add up to capital. Who owes has no votes from claims.

A plan is counted from the limit: `p = a + s`. Then `p` is never below zero, and it is a plan of the
core's household with another income (`CompleteLoopBorrowFloor.lift`). So everything that is proved
about the core's household is used as it stands.

## PROVED

- `zero_is_core`: with the limit zero the equilibrium is the core's, `CompleteLoopVoteTree.VoteEq`.
- `heldL_exists`: an equilibrium when capital is read in a band.
- `votesL_range`: capital never leaves the band, by `CompleteLoopBorrowFloor.loan_range`.
- `loans_on_every_tree`: for every economy of the core, one band for capital and then one `ε > 0`
  serve every finite tree with at most `k` closures in a row and all limits up to `ε` times a
  household's least labour. On each there is a vote equilibrium.

## NEGATIVE

- `last_date_NEGATIVE`: drop only that nobody owes out of a last date. Then everybody owes there as
  much as it may, and capital carried out is below zero.

## Limits

- The tree is finite. With no last date: `CompleteLoopBorrowForever`.
- While financing is shut a limit wears down as capital does. This is assumed (`Lims.shut`).
- `ε` exists and is not computed. Uniqueness is not claimed.
