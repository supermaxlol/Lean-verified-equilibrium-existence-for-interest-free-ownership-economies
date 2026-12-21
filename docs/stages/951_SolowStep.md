# Stage 951: SolowStep (partial depreciation: the one-step map)

Status: PROVED

File: [`formal/SolowStep.lean`](../../formal/SolowStep.lean) (9 audited declarations; imports Mathlib). Not compiled in this backfill round; no CI verdict in evidence.

Stages 945 to 948 needed full depreciation. Here `0 < δ ≤ 1`. Reinvest a fixed share `s` of
output:

  `F(K) = s A K^α + (1 - δ) K`.

* `kss_pos`, `kss_pow`: the rest stock `K_s = (s A / δ)^(1/(1-α))` is positive and
  `K_s^(1-α) = s A / δ`.
* `fixed`: `F(K_s) = K_s`.
* `mono`: `F` is increasing.
* `grow`: below `K_s` the stock rises, `K < F(K)`.
* `shrink`: above `K_s` it falls, `F(K) < K`.

## Not claimed

The saving share `s` is fixed, not chosen. Convergence is Stage 952.

## Batch H audit

Witness: `solow_step_witness` gives rest stock four at the stated
parameters, with growth below it and shrinkage above it. NEGATIVE:
`grow_NEGATIVE` drops `0 < s` and growth fails. Composition:
`fixed_grow_shrink_composition` joins the fixed point, growth and
shrinkage results at the same parameters. External composition with later
convergence stages is downstream and remains with Stage 952. Hollow test:
the headline map is proved in the file, with saving share supplied. Label
unchanged: PROVED for the supplied saving share. The formal header
carries no explicit status label, so the note label is flagged as
unmatched in the header, not upgraded. Witness and NEGATIVE were already
in file in this backfill round; not compiled in this round and no CI
verdict in evidence.
