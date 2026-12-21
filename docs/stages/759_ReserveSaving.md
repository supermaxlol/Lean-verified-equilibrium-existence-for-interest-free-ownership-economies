# Stage 759: 751's savings rule derived from an intertemporal log problem (`ReserveSaving`)

Status: PROVED

File: [`formal/ReserveSaving.lean`](../../formal/ReserveSaving.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

## What is proved
- (i) `expected_value`: the expected 258 log-saver value under random gross returns `R_s > 0` (probabilities `p`
  summing to 1) equals the value at the certainty-equivalent return `exp(E_p log R)`.
- (ii) `random_bellman_le` and `random_bellman_eq`: `V(X) = A + log X/(1−β)` satisfies the Bellman equation
  `V(X) = max_c log c + β E_p V(R_s(X − c))`, with the maximum at `c = (1−β)X`. So a log household saves exactly the
  fraction `β` of its resources, whatever the return distribution.
- (iii) Consequence for 751. The rule `S_{t+1,h} = β(Σ_j R_{σ_t j} u_hj + y_h)` is the optimal log rule when next
  resources are proportional to savings. That holds when the reserve income is paid in proportion to what the household
  saves (a reserve dividend), so it is part of the return on savings. The positivity that 751 uses (savings stay
  positive even when every project pays zero) carries over: the gross return including the reserve dividend is positive.
- (iv) `lumpsum_not_euler` (NEGATIVE): if `y > 0` arrives every period whatever was saved (lump sum), the β-rule gives
  consumption growth `βR + y/X_t`. That is above the `βR` the log Euler equation requires, so the β-rule is not optimal.
  In that reading 751's rule is a behavioural rule.

## Not claimed / OPEN
- The optimal rule with lump-sum income. It consumes out of the present value of future income, and there is no closed
  form with risky returns.
- Transversality. As in 258, the candidate value is verified through the Bellman equation only.
- Reading 751's `y_h` as proportional to savings changes the interpretation of the reserve, not 751's existence
  proof: 751 holds for any positive `y_h`.

## Witness / NEGATIVE backfill (check-first, this round)
A NEGATIVE (`lumpsum_not_euler`, lump-sum income) was already present, but no
concrete witness applying the headline `random_bellman_le` by name; added
`ReserveSaving.random_bellman_le_witness` (one state, probability `1`,
return `R = 2`, `β = 1 / 2`, `c = 1`, `X = 2`) and
`ReserveSaving.random_bellman_le_without_discount_bound_NEGATIVE` (same model
with `β = 2`, dropping the named hypothesis `hβ1 : β < 1`; the Bellman
inequality reduces to `6 * log 2 ≤ 3 * log 2`, which fails), each with a
qualified `#print axioms`. Note label PROVED aligns with the module header
(Status: PROVED); no mismatch.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
