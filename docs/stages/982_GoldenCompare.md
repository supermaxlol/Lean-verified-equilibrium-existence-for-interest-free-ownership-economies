# Stage 982: GoldenCompare (the patient stock lies below the golden-rule stock)

Status: PROVED

File: [`formal/GoldenCompare.lean`](../../formal/GoldenCompare.lean) (7 audited declarations; imports Mathlib, `DepreciationGolden`, `TransitionOptimal`). Not compiled in this backfill round; no CI verdict in evidence.

With depreciation `0 < δ`, the golden-rule stock `k_g = (αA/δ)^(1/(1-α))` is where the marginal
product equals depreciation.

* `kgold_pos`, `mpk_kgold`: `k_g > 0` and `α A k_g^(α-1) = δ`.
* `golden_max`: `k_g` maximises stationary consumption `A k^α - δ k` over all `k > 0`.
* `below_golden`: the patient stationary stock `K*_δ` (Stage 937) is strictly below `k_g`.
* `cons_below_golden`: so stationary consumption at `K*_δ` is at most that at `k_g`.

So a patient but discounting holder (`β < 1`) never over-accumulates: it stops short of the stock
that would maximise steady consumption, because waiting has a cost.

## Not claimed

Anything about paths away from the stationary state.

## Backfill audit

Witness: `below_golden_witness` applies `below_golden` by name at
`α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 1`. NEGATIVE:
`below_golden_NEGATIVE` drops the single named hypothesis `hβ1`
(`β < 1`) in the same model with `β = 2`; there the patient stock is
`4` while the golden-rule stock is `1`, so the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
