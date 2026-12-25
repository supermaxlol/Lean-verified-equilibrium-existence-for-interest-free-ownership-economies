# Weights of sources, rounding, and drawing a token

Module: `WeighingAndRounding.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1935 counts how many sources support a claim. It has no weights. Stages 1924 and 1941
round one number down and draw by a remainder. They leave open what rounding does to a
result and what the draw's chances are.

## Results

- `weights_are_right` (**PROVED**): sources that err independently, each right with a known
  chance. The odds that a claim is true, given what all of them say, are the odds before
  times one factor for each source. So the right weight of a source is the logarithm of
  its odds of being right, and adding weights is all there is to it.
- `sure_enough` (**PROVED**): concluding only above a chance `q` is a threshold on the sum of
  weights.
- `rounded_sum` (**PROVED**): rounding every product of a sum, each by at most `ε`, moves the
  sum by at most `ε` times the number of terms.
- `same_choice` (**PROVED**): a choice of the highest score is the same after rounding when
  it leads by more than twice the error.
- `draw_chance` (**PROVED**): draw one of `N` equally likely seeds, and give token `i` the
  seeds in its own block of `m i`. Its chance is `m i / N` exactly. Blocks made by rounding
  chances down miss each by less than one part in `N`.

## NEGATIVE

- `heads_NEGATIVE`: one source is right 99 times in 100, two others 6 times in 10. The two
  say no and the one says yes. Counting heads says no. The right odds are 44 to 1 for yes.
- `copies_NEGATIVE`: a source that is copied counts twice, and the odds come out wrong. So
  independence cannot be dropped.
- `remainder_NEGATIVE`: Stage 1941's remainder on seeds that are no multiple. Ten seeds and
  three outcomes: the first has four chances and the others three.
- `rounding_flips_NEGATIVE`: without the lead that `same_choice` asks for, rounding changes
  the choice.
- `order_of_sums_NEGATIVE`: rounding after each step makes a sum depend on its order. So a
  proof of a run has to fix the order too.

## Limits

- How often a source is right is data. So is whether two sources are independent.
- The steps of a real model are longer sums and products of the kind bounded here. No named
  model or number format is checked.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1935: weights of sources.
- 1924: rounding of sums and of choices.
- 1941: the chances of a draw.

The older statements and their labels are unchanged. This result stands beside them.
