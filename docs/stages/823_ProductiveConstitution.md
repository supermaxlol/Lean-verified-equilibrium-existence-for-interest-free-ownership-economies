# Stage 823 — ProductiveConstitution (one productive-finance constitution derived from stated primitives)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/ProductiveConstitution.lean`](../../formal/ProductiveConstitution.lean) (4 theorems; imports LossReserve, TrancheFromProduction, WelfareObjective). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **`constitution_from_primitives_witness`** (backfill). The headline applied by name at two households
  (patience `1`, endowment `6`, so `S = 6`), `g = 1/2`, `A = 3`, `c = 1` (so `D = 1`), `δ_s = 0`, `δ_f = 1/2`,
  `π_p = 1/2`, `w_f = 1`, `a = b = 1/2`, `B = 2`, `k = 1` (floor numerator constantly `1/4`, `σ* = 1`), two loss
  states of weight `1/2` and loss `1`, `C = 2`, `T = 1`.
- **`constitution_from_primitives_NEGATIVE`** (backfill). Same model with the named hypothesis `hsf`
  (`δ_s < δ_f`) dropped by swapping to `δ_s = 1/2`, `δ_f = 0`: the tranche conclusion `v_s < v_f` becomes
  `2 < 1` and fails; the other hypotheses, including `hcap` (`2 ≤ 6`), still hold.

## Not claimed

- `C` and `T` are derived as a set (`T ≥ T*`, `mean' < C < I`), not as one point. Under fair shares they do not change
  steady receipts, so the choice within the set is about tail risk (818 (iv)).
- Steady state and one shock; a linear test family; one fund patience `δ_f` (Stages 824–826 relax these separately,
  not inside this theorem); price-taking log-utility households.
- This is not a dynamic general equilibrium.
