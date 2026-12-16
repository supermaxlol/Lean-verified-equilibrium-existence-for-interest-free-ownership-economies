# Stage 823 — ProductiveConstitution (one productive-finance constitution derived from stated primitives)

Status: PROVED

File: [`formal/ProductiveConstitution.lean`](../../formal/ProductiveConstitution.lean) (2 theorems; imports LossReserve, TrancheFromProduction, WelfareObjective). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 2 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

The primitives are: households' endowments and patiences; the technology `A > c` and tranche share `g`; the seller's
and fund's patiences `0 ≤ δ_s < δ_f < 1`; production reliability `π_p` and the loss `w_f` on a false accept; the
evidence technology `a, b`; the claim benefit `B` and the claimant's stake `k`; and a finite loss law `(π, L)`.

## Proved

- **`consistent_E`.** The mean of the accepted-claims law `(1 − β(σ*)) L` equals `E(σ*)` of 821: the same `E` is used
  by the loss reserve (818), the evidence test (821) and the constitution (806).
- **`constitution_from_primitives`.** In one theorem: members' contributions are optimal and receive `R* τ*_h`; joining
  beats storage; `D > 0`, `v_s < v_f` and the price lies in `[v_s, min v_f S*]` and maximises the Nash product; false
  claims do not pay at `σ*`; `σ*` maximises welfare; `E` is consistent; the constitution with capacity `C` and reserve
  `T ≥ T*` has fund `I + T`, payout `I − C`, pays every state and has the Chebyshev tail bound; and the 804 expected
  floor holds with numerator `n(σ*)` for every production process with those rates.

This answers the v2.11 review point that 806 did not import 804: one statement now connects 804's reliability and
dividend, 805's verification and penalty, and 806's `E` and `T`.

## Not claimed

- `C` and `T` are derived as a set (`T ≥ T*`, `mean' < C < I`), not as one point. Under fair shares they do not change
  steady receipts, so the choice within the set is about tail risk (818 (iv)).
- Steady state and one shock; a linear test family; one fund patience `δ_f` (Stages 824–826 relax these separately,
  not inside this theorem); price-taking log-utility households.
- This is not a dynamic general equilibrium.
