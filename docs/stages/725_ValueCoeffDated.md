# Stage 725 — ValueCoeffDated

Status: PARTIAL

File: [`formal/ValueCoeffDated.lean`](../../formal/ValueCoeffDated.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Covers the deterministic part of 719's open item.
- `AseqT_closed`: A_n = B_n^{1−ρ}, where B_{n+1} = 1 + a_n·B_n and a_n = (β m_n^ρ)^{1/(1−ρ)}. This is a linear recursion.
- `c0T_closed`: consumption = y / B_{n+1}.
- `Bseq_mono`: comparison with the constant case.
- `Bseq_const`: the constant case reproduces 719.

## OPEN
- Markov or random reaction: the continuation is a nonlinear certainty equivalent over next states, so B is not linear. No closed form.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 733, 741, 743: Markov reaction: limit theorem (no closed form expected).
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`Bseq_mono_witness` applies `Bseq_mono` by name to constant paths `a = 1 / 2`, `a' = 1` at `n = 2`: `Bseq a 2 = 7 / 4 ≤ 3 = Bseq a' 2`.
`Bseq_mono_without_nonneg_NEGATIVE` drops the named hypothesis `ha` (nonnegativity of `a`) with `a = -2`, `a' = -1`, retaining `haa`; then `Bseq a 2 = 3` is not at most `Bseq a' 2 = 1`.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
