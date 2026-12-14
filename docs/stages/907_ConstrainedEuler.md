# Stage 907: ConstrainedEuler (saving under the no-borrowing limit)

Status: PROVED

File: [`formal/ConstrainedEuler.lean`](../../formal/ConstrainedEuler.lean) (6 audited declarations; imports Mathlib). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A household chooses savings `a_t ≥ 0` (no borrowing). Consumption is `c_0 = W_0 - a_0` and
`c_{t+1} = R a_t + g_{t+1} - a_{t+1}`, with log utility and discount `β`.

* `telescope`: the gap in lifetime utility between two plans telescopes.
* `kkt_bound`: if a plan `b` meets the Euler inequality `β R / c_{t+1} ≤ 1 / c_t` at every date,
  with equality whenever it saves, then it beats every no-borrowing plan up to the end term
  `β^T b_T / c_T`.
* `kkt_optimal`: if that end term tends to zero, `b` is optimal over the infinite horizon.
* `hand_to_mouth_optimal`: if grants grow at least at rate `β R` (and start wealth is not too
  large), saving nothing is optimal at every horizon.
* `constant_grant_hand_to_mouth`: with a constant grant and `β R ≤ 1`, consuming the grant is
  optimal.

Saving is now derived from the household's problem with the borrowing limit imposed.

## Not claimed

Existence of an optimum in general; the case `β R > 1` with growing wealth.
