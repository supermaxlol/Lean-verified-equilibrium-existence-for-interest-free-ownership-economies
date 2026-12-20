# Stage 969: ManySaverUnique (many savers: the stationary split is unique)

Status: PROVED

File: [`formal/ManySaverUnique.lean`](../../formal/ManySaverUnique.lean) (5 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 967.

* `F_anti`: where every `den_i(M)` is positive, `F` strictly falls as the saving mass rises.
* `F_one`: at a stationary split `s` with mass `M = ∑ κ_j s_j`, `F(M) = 1`.
* `unique`: two stationary splits on the simplex are equal.

With Stage 968 this gives exactly one stationary ownership split for any number of savers with
any positive saving fractions.

## Not claimed

That paths converge to it from every start (proved only for two savers, Stage 964).

## Backfill audit

Witness: `unique_witness` applies `unique` by name at two savers with
saving fractions `![5 / 8, 1 / 4]`, `γ = 1`, `λ = 0`, exhibiting the
stationary split `![2 / 3, 1 / 3]` on the simplex and concluding every
stationary split on the simplex equals it. NEGATIVE: `unique_NEGATIVE`
drops the named hypothesis `hl1` (`λ < 1`) at the same saving fractions
and issuance growth with `λ = 1`; both `![1, 0]` and `![0, 1]` are then
stationary on the simplex, so uniqueness fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
