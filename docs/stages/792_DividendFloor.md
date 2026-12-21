# Stage 792 — DividendFloor (a dividend floor from primitives)

Status: PROVED

File: [`formal/DividendFloor.lean`](../../formal/DividendFloor.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**What it closes.** Stage 788 bounds the fund from below by `min(B₀, d / (1 − (1 − ρ)(1 − κ)))` whenever every
date's dividend is at least `d`, but takes `d` as an input. Here `d` is derived from the model's primitives.

**Proved.**
- `volume_lower`: at any date-equilibrium, total issued volume is at least `min(k₀, ΣS / Q̄)`. Here every capacity
  is at least `k₀ > 0`, and every issue's top-of-ramp price `c_j + K_j/θ_j` is at most `Q̄`. Either some issue is at
  capacity, or every issue is on its ramp below `Q̄`, and then the savings budget forces volume ≥ `ΣS / Q̄`.
- `dividend_lower`, `dividend_primitive`: if every issue yields at least `r₀ ≥ 0` in the realised state and the
  tranche rate is at least `g₀ ≥ 0`, the dividend is at least `g₀ r₀ min(k₀, ΣS / Q̄)`.
- `nS_lower`, `savings_lower`: along the gated path every household's savings stay at least `m`, if they start
  there and `m ≤ λ₀ (1 − τ) ι` (income floor `ι`, saving-rule floor `λ₀`).
- `primitive_floor`: the fund never falls below `min(B₀, d / (1 − (1 − ρ)(1 − κ)))` with
  `d = g₀ r₀ min(k₀, m / Q̄)`.
- `primitive_d_pos`: `d > 0` when `k₀, Q̄, g₀, r₀, m > 0`. `m_exists`: such an `m` exists when `ι, λ₀ > 0` and the
  start is admissible.

**Assumed, not derived.**
- `r₀ > 0` in every state for every issue. This is sharp in one direction: 788's `dividend_zero_of_fail` shows the
  dividend is zero when every project fails. The floor needs every issue to pay, because the equilibrium may put
  all volume on the issue that fails.
- A positive income floor `ι`, which strengthens 754b's `Inc ≥ 0`.

**Not claimed.** A matching reserve-income floor is not stated as a separate theorem.

## Backfill witness and NEGATIVE

- `witness_792`: `k₀ = Q̄ = m = 2`, `g₀ = r₀ = 1`, applying `primitive_d_pos` by name; and a
  one-issue tranche with rate, payoff and volume `1`, applying `dividend_lower` by name.
- `negative_792_drop_yield_pos`: same primitive numbers with `r₀ = 0`, dropping
  `primitive_d_pos`'s named hypothesis `hr0 : 0 < r0`; the derived floor is `0`, not positive.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
