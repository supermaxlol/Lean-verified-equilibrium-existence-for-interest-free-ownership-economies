# Stage 422: concentration, exclusion and convergence of ownership

Status: PROVED

File: [`formal/CycleOwnershipDynamics.lean`](../../formal/CycleOwnershipDynamics.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 18 declarations with qualified `#print axioms` lines (16 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Results
- `proportional_returns_preserve_shares`: equal per-unit returns leave ownership shares unchanged.
- `differential_share`, `differential_gap`: with returns 2 and 1 from equal starts, the first
  household's share is 2^t/(2^t+1), within 1/2^t of full ownership. Equal treatment per unit
  does not prevent concentration when realised returns differ.
- Turnover rule x' = (1 − l)x + l·e (a fraction l reissued or turned over by profile e):
  `mix_sum`, `path_sum`, `path_nonneg` (shares stay a distribution); `path_gap`
  (x_t − e = (1 − l)^t (x_0 − e)); `path_tendsto` (convergence to e from any start).
- `hhi_mix_le`, `hhi_path_le`: the Herfindahl index after t cycles is at most
  (1 − l)^t H(x_0) + (1 − (1 − l)^t) H(e).
- `access_floor`: after one cycle every household holds at least l·e_i.
- `excluded_stays`: zero start and zero contribution mean zero ownership at every date.
- `whole_lot_excluded`, `fraction_included`: whole lots exclude wealth below the lot price;
  fractional units do not.
- Example: start (1, 0, 0), profile (1/3, 1/3, 1/3), l = 1/2: one cycle gives (2/3, 1/6, 1/6)
  and the Herfindahl index falls from 1 to 1/2.

## Not claimed
- That any real economy follows the turnover rule, or what the profile e is.
- A welfare ranking beyond these bounds; convergence with random returns.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_path_tendsto` applies `path_tendsto` and `access_floor` to `l = 1/2`, `e3`, `x0`: convergence to equal shares, one-cycle shares `2/3, 1/6, 1/6`, Herfindahl `1/2`, and the access floor at every cycle.
* NEGATIVE: `path_tendsto_NEGATIVE` drops `hl0 : 0 < l` in the same model with `l = 0`: household `0`'s share stays `1` (by `path_gap`) and does not converge to `1/3`.
* Composition: The witness composes convergence, the exact one-cycle example and the access floor within the stage; connection to the cycle stages is interpretive, so formal cross-stage composition is OPEN.
* Hollow test: Convergence and the floor are derived from the turnover recursion. Label unchanged: PROVED.
