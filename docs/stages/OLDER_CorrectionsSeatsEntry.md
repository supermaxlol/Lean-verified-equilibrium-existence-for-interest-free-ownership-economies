# Who may correct, how votes become seats, and what it takes to enter

Module: `CorrectionsSeatsEntry.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Three gaps that share no cause with others. Stage 1838 corrects one figure and leaves open
who may do so and what of the other entries. Stage 1873 takes the weights of its members as
given. Stage 2026 counts providers and has no costs of entry or of switching.

## Results

- `any_entry` (**PROVED**): replace the entries of a record by those of a second reading from
  the same origin. The gate then decides as it would on the second reading.
- `both_must_err` (**PROVED**): when two correctors have to agree, a wrong figure enters only if
  both give that same wrong figure.
- `seats_close` (**PROVED**): members' weights as whole seats in proportion to votes miss the
  exact proportion by less than one seat, and never exceed the seats there are.
- `districts_least` (**PROVED**): with `2 a + 1` districts of `2 b + 1` votes, whoever wins most
  districts has at least `(a + 1) (b + 1)` votes. That is little over a quarter, and
  `quarter_wins` shows that it can be enough.
- `holds_iff`, `enters_iff` (**PROVED**): a provider keeps customers for `T` dates at a price
  above a rival's exactly when the gap over those dates is within the cost of switching. A
  rival enters exactly when what it earns in that time covers the cost of entry.
- `open_market` (**PROVED**): with neither cost, no price above the rival's cost lasts.

## NEGATIVE

- `alone_NEGATIVE`: one corrector alone. A claim for 20 where the world has 12 is approved after
  one false correction.
- `count_NEGATIVE`: Stage 2026's test asks for two providers and one route between them. It
  passes while a price ten above cost lasts, because switching costs more.

## Limits

- Whether a second reading is true of the world, and whether two correctors are independent,
  are facts and are not decided here.
- Which way of turning votes into seats is fair is a judgement.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1838: who may correct, and other entries.
- 1873: members' weights from votes.
- 2026: costs of entry and of switching.

The older statements and their labels are unchanged. This result stands beside them.
