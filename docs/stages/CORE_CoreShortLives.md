# What short lives do to ownership

Module: `CoreShortLives.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In the core a claim has a holder for ever: a household, or a line in which each
holder cares for the next one as for itself. Here people are born at each date, live
`L` dates and leave nothing to anybody. The rule after a failed repair is the
core's: nobody may take up new claims, so nobody carries out more than what wear
leaves of the claims they brought in.

## Results

- `nobody_holds` (**PROVED**): after `L - 1` closures in a row nobody carries out any
  claim. Whoever still held one was born before the first of them, and has died.
- `short_lives_NEGATIVE` (**PROVED**): so no capital is carried out of that node in any such
  economy, whatever people want and earn. Later nodes are not covered. With lives of two dates one closure is
  enough. The core's equilibrium with no last date, whose capital stays above a
  floor, does not carry over to lives without heirs.
- `three_dates_witness` (**PROVED**): the count is exact. With lives of three dates and
  one closure, claims can be carried through.

## What it says about the plan

The old want to sell and the young want to buy, but after a failed repair the rule
has no trade in old claims. So lives without heirs need either a named heir, or
claims that change hands at a price while financing is closed.

## Limits

- Nothing is said about lives longer than the closures. That an equilibrium exists
  there is open. The missing step is a floor on the claims of those who live on.
- People are counted by date of birth. Prices and best plans are not needed for the
  result and are not here.

## Label

**PROVED** as a NEGATIVE for lives without heirs.
