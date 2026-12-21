# Stage 718 — NegRhoMulti

Status: PARTIAL

File: [`formal/NegRhoMulti.lean`](../../formal/NegRhoMulti.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

C4: saving uniqueness for ρ < 0 with return elasticity below −1 (706's open item).

## Results
1. `two_fix`: one household, `ρ = −1`, `W = 2`, an explicit decreasing return `m(S)`: saving levels S = 1 and S = 3/2 are BOTH fixed points. NEGATIVE: uniqueness fails.
2. `least_saving`, `greatest_saving`: the aggregate saving map is monotone, so least and greatest saving fixed points exist (714's Tarski lemma); a canonical selection.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said NEGATIVE; mismatch flagged, no label upgrade — `two_fix` remains the NEGATIVE uniqueness counterexample inside a PARTIAL stage).
`least_greatest_witness` applies `least_saving` and `greatest_saving` by name to the `two_fix` example (`ρ = -1`, one household, `γ = 1`, `W = 2`, return `mE`).
`agg_not_mono_without_falling_return_NEGATIVE` drops the named hypothesis `hanti` (return falls with saving) in `agg_mono`, same model with rising return `m S = ((3 - S) ^ (2 : ℝ))⁻¹`: aggregate saving falls from `3 / 2` at `S = 0` to `1` at `S = 2`.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
