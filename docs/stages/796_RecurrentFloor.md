# Stage 796: RecurrentFloor (the reserve floor without output in every state; least formation contribution)

Status: PARTIAL. Gap: recurrence of executed productive dates is assumed.

File: [`formal/RecurrentFloor.lean`](../../formal/RecurrentFloor.lean) (7). Status: **compiled** (fresh build of the release in CI: 0 errors, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

792 derived the fund floor from primitives but assumed every issue yields at least `r₀ > 0` in EVERY state. 788's
`dividend_zero_of_fail` proves this cannot be dropped state by state: joint failure gives a zero dividend. 796
replaces the per-state assumption with recurrence along the path, and closes the choice of `τ₀` under an explicit
criterion.

## Proved

- **(i) `seq_floor`.** A nonnegative sequence that keeps at least the share `c ∈ [0, 1]` every date and reaches `d`
  at least once in every `k` dates stays at or above `c^(k−1) · min(B₀, d)` forever.
- **(ii) `recurrent_floor`.** The yield floor may depend on the state, `r₀(s) ≥ 0`, and may be zero (joint failure).
  Call a state productive if `r₀(s) ≥ r̄ > 0`. If a productive date is executed at least once in every `k` dates,
  the fund never falls below `c^(k−1) · min(B₀, d)`, where:
  - `c = (1 − ρ)(1 − κ)`;
  - `d = g₀ r̄ min(k₀, m/Q̄)`.

  Joint-failure dates are allowed in any pattern in between.
- **(iii) `recurrent_income_floor`.** Every household's reserve income then stays at least
  `ω_h ρ c^(k−1) min(B₀, d) > 0` at every date. It does not decay with time.
- **(iv) `seed_fund_mono`, `seed_savings_anti`.** At formation (791) the contribution `τ₀` moves resources one for
  one from buyers' date-1 savings to the fund: the seed fund rises and total savings fall, strictly.
- **(v) `least_seed`, `least_seed_floor`.** For any target `T`, the seed fund reaches `T` exactly when
  `τ₀ ≥ τ₀* = (T − max(B − L, 0)) / Σ res`.
  - The target can be `d` from (ii), or 788's `d/(1 − c)`.
  - The guaranteed floor `min(B₀, T)` reaches its maximum `T` exactly from `τ₀*` on, and is strictly lower before.
  - So `τ₀*` is the least contribution that maximises the guaranteed reserve floor. A higher `τ₀` only lowers
    buyers' savings.

## Not claimed / open

- Recurrence of executed productive dates is assumed, as a property of the realised path or of the shock law. It is
  not derived. With no executed productive date after some point, only 787's geometric floor remains.
- A fixed window `k` does NOT hold almost surely under i.i.d. shocks when joint failure has positive probability:
  `k` consecutive failures eventually occur with probability one. So 796 covers shock paths with bounded failure
  runs (e.g. managed or seasonal risk), not i.i.d. shocks. A floor for i.i.d. shocks would hold in expectation or
  with high probability over a finite horizon; that is not proved here.
- `τ₀*` is optimal under the stated criterion: least burden on buyers subject to the largest guaranteed floor. It is
  not welfare-optimal. A welfare criterion is not in the model.
- `L` in 791 is the realised operating loss, an outcome and not a policy, so there is no optimal `L(s)` to choose.
  The order in which losses are absorbed was compared earlier (432, welfare of distribution rules).

## Backfill witness and NEGATIVE

- `witness_796`: headline `seq_floor` by name at keep-share `1/2`, `d = 1`, window `k = 2`,
  date `3`, sequence `2 * (1/2)^n + 1`; and `least_seed_floor` by name on a concrete plan
  (capacity `10`, cost/buffer/outside `1`) and one-buyer, one-state economy (income/output
  `1`), holdings `1`, loss `2`, contribution `1/2`, target `1`.
- `negative_796_drop_recurrence`: same keep-share/`d`/window/date, sequence `2 * (1/2)^n`
  without the recurrent `+1`, dropping `seq_floor`'s named hypothesis `hhit`; claimed floor
  `1/2` exceeds the date-`3` value `1/4`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged**, this note says PARTIAL, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
