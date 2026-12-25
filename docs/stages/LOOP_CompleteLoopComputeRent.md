# Compute rent as capital income

Module: `CompleteLoopComputeRent.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `rent_eq_max`: the rent (`CompleteLoopJoins.rent`) is
  `max 0 (γ Y_cap - c C)`, with `Y_cap` output at full capacity, `C` capacity
  and `c` the unit cost.
- `rent_cont`, `rent_mono` and `rent_le`: the rent moves continuously with
  capital, never falls as capital grows, and is at most compute's share.
- `income_mono` and `income_ratio_anti`: capital's share of output plus the
  rent grows with capital, and falls per unit of capital, across the level of
  capital where capacity starts to bind.
- `rent_witness` (non-vacuity): in the base's witness economy the rent is zero
  at capital `1` and positive at capital `256`.

## What is assumed

- The primitives are regular (`Regular P`), capital is positive, and
  `P.α + P.γ < 1` for the headline rent and income results.
- Labour is fixed here.

## What fails

- `share_alone_NEGATIVE`: dropping capital's own share, the rent alone does not
  fall per unit of capital.

## Where it stops

- The header states no further limits beyond fixed labour. The file collects
  what a model needs in order to pay the rent to claims as part of capital
  income; in the single chain (`CompleteLoopOneChain`) the whole compute share
  of output is counted as used up, so there the rent is paid to nobody.
