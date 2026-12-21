# Stage 732 — LogMarkov

Status: PARTIAL

File: [`formal/LogMarkov.lean`](../../formal/LogMarkov.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

- `aeff_log`: at ρ=0 the effective discount factor is β.
- `Am_closed`: the log wealth coefficient under Markov reaction is 1+β+…+βⁿ in every state.

So under log utility the consumption share closed form survives any reaction. The step 'log value = A_n(e) log W +
h_n(e)' is on paper from 695.

## OPEN
- ρ ≠ 0 with random reaction.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 741, 743: persistent Markov ρ≠0.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`Am_closed_witness` applies `Am_closed` by name with two states, `β = 1 / 2`, uniform transitions `P e e' = 1 / 2` at `n = 2`, giving `Am (1 / 2) P 2 0 = 7 / 4`, and `aeff_log` by name at `β = 1 / 2`, `m = 3`.
`Am_closed_without_row_sum_NEGATIVE` drops the named hypothesis `hP` (transition rows sum to `1`) in the same two-state model with `P e e' = 1` (rows sum to `2`); then `Am (1 / 2) P 1 0 = 2 ≠ 3 / 2`, so the closed form fails.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
