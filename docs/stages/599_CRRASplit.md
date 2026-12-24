# Stage 599: CRRASplit

Status: PARTIAL. Different γ across households and different beliefs with incomplete markets remain OPEN.

File: [`formal/CRRASplit.lean`](../../formal/CRRASplit.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Stage 598 with households of any wealth (same γ, same beliefs). Final wealth scales (596 `scale`) and
(λx)^e/e = λ^e·x^e/e with λ^e > 0, so expected utility of household w at holding b equals λ^e times the representative
utility at b/λ; the representative optimum (598 `optimal`) gives that the wealth share w/W of every project is optimal.
Shares sum to one (596 `split_clears`): all markets clear at the 598 prices.

Still OPEN: different γ across households; different beliefs with incomplete markets.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 602: pricing part.
- Whatever the list does not cover stays OPEN.

## Witness and NEGATIVE

Witness: `split_optimal_witness`.
Two states, probabilities `![1/4, 3/4]`, one project paying `![0, 3]`,
`W = 28/19`, `e = -1`, cash `m = 1` (checked root of the stage-598
clearing equation), household wealth `w = 14/19`, alternative
holding `0`. Every hypothesis of `split_optimal` is checked and the
headline is applied by name.

NEGATIVE: `split_optimal_he1_drop_NEGATIVE`.
Same probabilities, payoff `![0, 4]`, `W = w = 19/4`, `m = 1`,
dropping the named hypothesis `he1 : e < 1` by taking `e = 2`; the
other hypotheses, including the clearing root, are retained.
Price `15/4`: holding nothing gives utility `361/32`, the wealth
share gives `19/2`, so optimality fails at convex utility.

Limits: one project, two states, one household wealth in each.
Label unchanged: PROVED for the stated result, PARTIAL as programme
scope, different γ and different beliefs remain OPEN as above.
