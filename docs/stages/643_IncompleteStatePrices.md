# Stage 643 — IncompleteStatePrices

Status: PROVED

File: [`formal/IncompleteStatePrices.lean`](../../formal/IncompleteStatePrices.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 3 linter warnings, not errors).

## What it corrects

Stage 551 derived share prices of the form `q = p R` with `p > 0` by inverting `R`, which needs as many firms as states. It then said the incomplete case "fails in general".

That is right about uniqueness of `p` but wrong about existence. Stage 371 (`MultiAssetGEI.state_prices`, accepted) already derives positive state prices at any optimum with any payoffs, for CRRA utility.

## What 643 adds

- **General utility:** any differentiable `u` with `u' > 0`, not only CRRA.
- **Local optimality:** optimality is needed only among portfolios in a neighbourhood of the optimum. This covers a short-sale ban when every holding is positive.
- **Budget condition:** a positive budget replaces stage 371's condition of a positively priced, nonnegative asset.
- **Notation:** stated in 544/551's `pay`, so it plugs into stage 544 (i)–(ii) directly.

## Proof

- **First-order condition** (`foc_dir`): the derivative is zero along every budget-neutral direction.
- **Proportionality** (`m_prop`): this makes marginal values proportional to prices, `m = λq`.
- **Positive multiplier** (`mv_pos`): `λ > 0`, because `m·v⋆ = E[u'(c)c] > 0` and `m·v⋆ = λw`.
- **State prices** (`state_prices`): `p_s = π_s u'(c_s)/λ`.

## Not claimed

- Uniqueness of `p`.
- Spanning: stage 544 (iii) still needs it, which is the inherent limit of incomplete markets.
