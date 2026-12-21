# Stage 907: ConstrainedEuler (saving under the no-borrowing limit)

Status: PROVED

File: [`formal/ConstrainedEuler.lean`](../../formal/ConstrainedEuler.lean) (8 audited declarations; imports Mathlib). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PROVED** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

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

## Backfill witness and NEGATIVE

`constant_grant_hand_to_mouth_witness` applies `constant_grant_hand_to_mouth` by name at `β = 1 / 2`, `R = 1`, constant grant `y = 1`, horizon `T = 1`, against saving `1 / 2` at date `0` and nothing after. `constant_grant_hand_to_mouth_NEGATIVE` drops the single named hypothesis `hβR` (`β * R ≤ 1`) in the same model with `β = 2`, where that saving plan beats hand-to-mouth with utility `log (9 / 8) > 0` to date `1`. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
