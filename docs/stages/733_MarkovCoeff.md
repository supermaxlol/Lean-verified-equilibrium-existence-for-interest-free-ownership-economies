# 733 MarkovCoeff (D2: 719 for ρ ≠ 0 under random reaction)

Status: PARTIAL

File: [`formal/MarkovCoeff.lean`](../../formal/MarkovCoeff.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Root recursion `B_0 = 1`, `B_{n+1}(e) = 1 + M_e[B_n]`, where `M_e` is the certainty-equivalent operator of the
environment state `e` (any monotone mean scaled by `a(e)`).
- `Bm_bounds`: if `alo·c ≤ M_e(c) ≤ ahi·c` for constants `c ≥ 0` and `M` is monotone, then
  `Σ_{k≤n} alo^k ≤ B_n(e) ≤ Σ_{k≤n} ahi^k` for every `n` and `e`. The value coefficient is squeezed between the two
  deterministic closed forms of 719.
- `Bm_exact`: when the operator is linear on constants (`M_e(c) = a·c`, e.g. i.i.d. reaction), the exact closed form
  `Σ_{k≤n} a^k` of 719 holds.

OPEN: an exact closed form for persistent Markov reaction with ρ ≠ 0 (the CE operator is nonlinear in the
continuation; only the bounds are proved). Log case: exact for any reaction (732).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 741, 743: closed form replaced by limit theorem (closed form: none expected).
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note already said PARTIAL; no mismatch, no label upgrade).
`Bm_bounds_witness` applies `Bm_bounds` by name with two states, `M e f = (1 / 2) * ((f 0 + f 1) / 2)`, `alo = 1 / 4`, `ahi = 3 / 4` at `n = 2`, and `Bm_exact` by name with `a = 1 / 2`: `Bm M 2 0 = 7 / 4`, between `21 / 16` and `37 / 16`.
`Bm_bounds_without_upper_NEGATIVE` drops the named hypothesis `hhi` (upper bound on constants) in the same model with `ahi = 1 / 4` (monotonicity and the lower bound with `alo = 0` retained; `M e (fun _ => 1) = 1 / 2 > 1 / 4`); the upper geometric bound fails, `7 / 4 > 21 / 16`.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
