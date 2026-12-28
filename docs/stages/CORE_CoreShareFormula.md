# How a part of all claims moves

Module: `CoreShareFormula.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

A certain future with financing open. Everybody has one patience and one curvature, and holds some claims at every date. Let `h(t)` be what all wages from date `t` on are worth,
divided by what all claims are worth at `t`.

## PROVED

- `share_formula`: `x_j(t) - l_j = (x_j(0) - l_j) (1 + h(t)) / (1 + h(0))` for every household `j`, where `x_j` is its part of all claims and `l_j` its part of all work. So
  one common factor moves everybody away from, or back to, their part of the work.
- `meals_fixed`: everybody eats a fixed part of all meals at every date.
- `small_falls_iff`: the part of a household that starts below its part of the work falls between two dates exactly when `h` rises between them.

The levy, its split and the votes may be anything. They enter through `h` alone.

## NEGATIVE

- `share_still_NEGATIVE`: a rule held for ever by the larger owner doesn't by itself shrink the smaller owner's part. Yearly numbers, votes by claims, a levy that falls on work at every date for
  ever, and an owner who alone is decisive at every date. The smaller owner's part never moves.

So a lock on the rule is not a law of rising concentration. What the lock does is to keep the levy off claims.

## Limits

- Everybody holds claims at every date **by hypothesis**. When somebody runs out of claims the formula does not apply.
- The setting is `Givens`: nothing from claims' earnings goes to compute (`topUp` is zero), the return falls fast enough with capital (`falls`, `fast`), and capital starts and stays in a band.
- No risk, no closures, one patience and one curvature. When patience differs, claims go to the most patient (`CompleteLoopLongShare`), whatever the rule.
- `h` comes out of the outcome. How a rule moves `h` is **OPEN** here. `CompleteLoopAmendShare.vote_decides_share` has an example on two dates.
