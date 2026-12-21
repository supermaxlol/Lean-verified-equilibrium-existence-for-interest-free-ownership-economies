# Stage 977: JointUnique (the stationary state with chosen labour is unique)

Status: PROVED

Scope check: The note says no second stationary state with chosen labour, but the Lean uses the interior hours formula, not the true corner choice. The claims below are limited to what the Lean states.


File: [`formal/JointUnique.lean`](../../formal/JointUnique.lean) (3 audited declarations; imports Mathlib, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence.

Stage 966 built one joint stationary state: capital per unit of labour `k* = K*_δ`, and total
labour `L*` from Stage 965 at the wage and capital income that `k*` implies.

* `unique`: suppose `k > 0` satisfies the patient holder's Euler condition `β R(k) = 1`, and `L`
  satisfies the labour fixed point `L = L_w + ℓ*(w(k), ρ(k) L, φ)` with `ρ(k) = (R(k) - 1) k`.
  Then `k = k*` and `L = L*`.

So given the parameters, the stationary capital intensity, the wage, the return, total labour and
the holder's hours are all pinned down. There is no second stationary state with chosen labour.

## Not claimed

That the economy reaches this state from any start (the transition with chosen labour is open).

## Backfill audit

Witness: `unique_witness` applies `unique` by name at `α = 1 / 2`,
`A = 2`, `β = 1 / 2`, `δ = 0`, `φ = 1`, `Lw = 1`, `k = 1`, `L = 1`,
which satisfy the Euler condition and the labour fixed point, so the
pair is the stationary pair. NEGATIVE: `unique_NEGATIVE` drops the
named hypothesis `hR` (`β * rgross α A δ k = 1`) at the same
parameters with `k = 2` and total labour at its labour fixed point
(the retained premise, by `HolderFixedPoint.fixed`); it is not the
stationary pair since `kstar_d (1 / 2) 2 (1 / 2) 0 = 1 ≠ 2`.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
