# Stage 808 — RiskTransfer (ownership moves revenue risk to the investor; it does not remove it)

Status: PROVED

File: [`formal/RiskTransfer.lean`](../../formal/RiskTransfer.lean) (7 theorems; imports `ShockIncidence`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

This stage is the counterweight to 807. Debt with face `D ≥ 0` pays the investor `min D r`. Ownership with share
`α ∈ (0, 1]` pays `α r`. Write `t = D / α`.

## Proved

- **(i) `low_states`.** In every state with `0 ≤ r ≤ t`, debt pays the investor at least as much as ownership.
- **(ii) `high_states`.** In every state with `r ≥ t`, ownership pays at least as much. So the difference
  `min D r − α r` crosses zero exactly once, from above, at `t`.
- **(iii) `low_strict`.** If `0 < r < D` and `α < 1`, ownership pays the investor strictly less than debt. In that state
  debt takes all of the revenue.
- **(iv) `owner_low`, `owner_floor`.** In states with `r ≤ D` the owner is never worse off under ownership. Under ownership
  the owner keeps a positive amount whenever `r > 0` and `α < 1`. Under debt the owner keeps nothing whenever `r ≤ D`.
- **(v) `investor_total`, `zero_state`.** Both contracts divide `r` exactly. When `r = 0` both pay nothing, so the loss in
  the worst state falls on whoever holds the claim.

Together with 807 (iii): at equal expected value, debt protects the investor in bad states and ownership protects the
owner. Under debt the shortfall falls on the owner, the creditor or the public. Under ownership the loss is shared in
proportion.

## Not claimed

- The investor's attitude to risk is not modelled. Investors may require a higher expected share to accept ownership.
