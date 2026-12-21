# Stage 946: TransitionEuler (the transition path satisfies the household's conditions)

Status: PROVED

File: [`formal/TransitionEuler.lean`](../../formal/TransitionEuler.lean) (7 audited declarations; imports Mathlib, `TransitionPath`, `ModifiedGoldenRule`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Along the path of Stage 945, consumption is `c_t = (1 - α β) A K_t^α`, with `α β < 1`.

* `resources`: `c_t + K_{t+1} = A K_t^α` at every date. With `δ = 1` nothing is left of the old
  stock, so output splits into consumption and next-date capital.
* `cons_pos`: consumption is positive at every date.
* `euler`: `c_{t+1} = β · α A K_{t+1}^(α-1) · c_t` at every date. This is the log-utility Euler
  equation with gross return equal to the marginal product.
* `transversality`: `β^t K_{t+1} / c_t = β^t · α β / (1 - α β)`, which goes to zero.
* `cons_limit`: consumption converges to its stationary value `(1 - α β) A (K*)^α`.

So the path clears goods at every date, meets the Euler equation and transversality, and settles
at the stationary state from any start.

## Not claimed

That these conditions make the path optimal among all feasible paths (sufficiency) is not proved in this stage. Several households, depreciation below one, and wages are not covered.

## Backfill witness and NEGATIVE

- Check-first: no witness/NEGATIVE was in file. Added `transversality_witness`, applying `transversality` by name at `α = 1/4`, `A = 2`, `β = 1/2`, `K0 = 2`.
- Added `transversality_NEGATIVE`, dropping the single named hypothesis `hβ1` (`β < 1`) in the same model with `β = 2` (`hab` still holds, `α * β = 1/2 < 1`); the transversality term is then `2^t`, which does not tend to zero.
- Audited count 5 → 7, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
