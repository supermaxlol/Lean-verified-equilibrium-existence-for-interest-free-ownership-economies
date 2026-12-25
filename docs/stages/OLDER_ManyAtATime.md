# Many items, gates, versions, people and holders at once

Module: `ManyAtATime.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1818 to 1856, 1881, 1882, 1926 and 2014 prove their points for one item of evidence,
two gates, two rule versions, one person, one token or three holders. Here each is proved
for any number, with the stages' own functions.

## Results

- `many_items` (**PROVED**): a gate with a list of evidence approves exactly when some item
  alone would be approved. More evidence never loses an approval, and one item gives back
  Stage 1818.
- `owed_act_clears` (**PROVED**): after each outcome that is not final, one named party owes
  one act. Once it is done that outcome does not come back.
- `series_iff`, `parallel_iff` (**PROVED**): any number of gates in a row, or side by side.
- `versions_nested` (**PROVED**): any number of rule versions. A stricter version accepts a
  part of whom a laxer one accepts.
- `all_interoperable` (**PROVED**): any number of institutions with one standard.
- `everybody_coherent`, `change_splits` (**PROVED**): a population of any size. The change in
  how many are accepted is the part due to people plus the part due to the rule.
- `compound_checked` (**PROVED**): claims made of others with "and" and "or" are true when
  the accepted parts that prove them are.
- `convert_back` (**PROVED**): units convert and convert back without loss as fractions.
- `chain_binds` (**PROVED**): a running commitment to a list of tokens fixes every token and
  the order, at every length.
- `incomparable_iff` (**PROVED**): any number of domains. Neither of two holders leads in all
  exactly when some weights rank one first and other weights rank the other first.

## NEGATIVE

- `order_matters_NEGATIVE`: the two parts of `change_splits` depend on which is counted
  first. So no split of a change into people and rule is the only right one.
- `not_from_silence_NEGATIVE`: "not" is left out of `compound_checked` for a reason. A claim
  that nobody proved can be true.
- `whole_units_NEGATIVE`: conversion in whole numbers loses what does not divide.
- `transcript_NEGATIVE`: Stage 1926 packs a transcript into one number by a fixed base. Two
  different transcripts get the same number, so that packing does not bind at any length.
  `chain_binds` does.

## Limits

- `chain_binds` commits in the open, with no secrecy. That a short digest binds is an
  assumption about a hash and is not made here.
- Who may adopt a version, set a standard or give the weights is a judgement.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1818, 1820, 1821, 1822: any number of items of evidence, and what is owed after each outcome.
- 1825, 1828, 1850: any number of versions, gates and institutions.
- 1853, 1856: a population.
- 1881, 1882: compound claims and conversion of units.
- 1926: transcripts of any length.
- 2014: any number of domains.

The older statements and their labels are unchanged. This result stands beside them.
