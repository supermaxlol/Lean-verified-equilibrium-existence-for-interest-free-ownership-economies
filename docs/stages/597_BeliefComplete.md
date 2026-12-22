# Stage 597: BeliefComplete

Status: PARTIAL. Different beliefs with incomplete markets (fewer projects than states) and CRRA remain OPEN.

File: [`formal/BeliefComplete.lean`](../../formal/BeliefComplete.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx; 4 linter warnings, not errors).

Households with different beliefs π_i, endowment shares θ_i, log utility, one claim per state (complete markets),
aggregate output Y_s > 0. Log demand x*_s = w π_s / q_s is optimal (log x ≤ x − 1) and spends w. At state prices
q_s = π̄_s / Y_s, π̄ = ∑ θ_i π_i (wealth-weighted average belief), demands sum to Y_s in every state, total output is
worth one (so wealth = endowment value), and π̄ is a probability vector. The prices equal those of one log household
with belief π̄: stages 595–596 apply with π̄, so correlated projects are priced as there under the average belief.

Still OPEN: different beliefs with incomplete markets (fewer projects than states), CRRA.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 599, 602: pricing part.
- Whatever the list does not cover stays OPEN.

## Witness and NEGATIVE

Witness: `witness_clears` (already present; checked, not added in
this round).
Two households with equal wealth shares `![1 / 2, 1 / 2]` and equal
beliefs `![1 / 2, 1 / 2]`, endowment `![2, 2]`; `clears` is applied
by name and aggregate demand in state `0` equals the endowment `2`.

NEGATIVE: `pibar_sum_NEGATIVE` (already present; checked, not added
in this round).
The same beliefs with shares `![1, 1]`, dropping the named
hypothesis `hθ1` (wealth shares sum to one) of `pibar_sum`: the
average belief sums to `2`, not `1`.

Limits: the witness uses equal shares and equal beliefs, so it does
not probe genuinely different beliefs, and it checks clearing in
one state only; the NEGATIVE drops `hθ1` for `pibar_sum`, not for
the clearing or representative-household conclusions. The OPEN
extensions above (different beliefs with incomplete markets, CRRA)
remain OPEN except as the update records. The audit count above is
corrected from 6 to the actual 8 `#print axioms` declarations, all
eight recorded clean in `evidence/axioms/BeliefComplete.txt`.
