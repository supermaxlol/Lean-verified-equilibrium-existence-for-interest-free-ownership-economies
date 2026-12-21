# Stage 981: RamseyStationary (staying at the patient stationary stock is optimal, with partial depreciation)

Status: PROVED

File: [`formal/RamseyStationary.lean`](../../formal/RamseyStationary.lean) (7 audited declarations; imports Mathlib, `RamseySufficient`, `WageGrant`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 980. Let `k* = K*_δ` (Stage 937) and `c* = A k*^α - δ k*`.

* `cstar_pos`: `c* > 0`.
* `stay_euler`: the constant path `k_t = k*` satisfies the Euler equation.
* `stay_tvc`: it satisfies transversality, `β^T k* / c* → 0`.
* `stay_value`: its discounted utility is `log c* / (1 - β)`.
* `stay_optimal`: starting from `K_0 = k*`, no feasible path with positive capital and
  consumption and a convergent utility sum does better than staying at `k*`.

So with any depreciation rate `0 ≤ δ ≤ 1`, the patient stationary state is not only a rest point
of the Euler equation but the optimum from that start.

## Not claimed

The optimal path from `K_0 ≠ k*` when `δ < 1` (no closed form is known to us, and existence is not proved here).

## Backfill audit

Witness: `stay_optimal_witness` applies `stay_optimal` by name at
`α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0`, where the patient
stationary stock is `1`, with comparison path constantly `1` and
utility sum `log 2 / (1 - β)`, the staying value. NEGATIVE:
`stay_optimal_NEGATIVE` drops the single named hypothesis `hkk0`
(starting at the patient stationary stock) in the same model; the
constant path `4` has positive capital and consumption and utility
sum `log 4 / (1 - β)`, above the staying value, so the conclusion
fails without `hkk0`.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
