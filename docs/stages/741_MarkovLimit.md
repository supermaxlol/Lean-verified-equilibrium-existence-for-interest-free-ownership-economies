# 741 MarkovLimit — persistent-Markov value coefficient for ρ ≠ 0 (733's open item)

Status: PARTIAL

File: [`formal/MarkovLimit.lean`](../../formal/MarkovLimit.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

Reused: 733 `Bm`, `Bm_bounds`; 264/265 `BellmanContraction.blackwell_fixed_point` (finite state space).

- `Bm_iterate`: B_n = Tⁿ 1 with T B (e) = 1 + M_e(B).
- `coeff_limit`: if the certainty equivalent M is monotone and satisfies Blackwell discounting
  M_e(B + c) ≤ M_e(B) + ahi·c with ahi < 1, the infinite-horizon coefficient B* is the UNIQUE solution of
  B*(e) = 1 + M_e(B*) (one equation per environment state), and B_n → B*.
- `coeff_limit_bounds`: 1/(1 − alo) ≤ B*(e) ≤ 1/(1 − ahi).

Blackwell discounting holds for a power-mean certainty equivalent with exponent ≥ 1 (Minkowski), on paper.
Still OPEN: a closed form for persistent reaction (none expected: B* solves a nonlinear finite system); the
exponent < 1 case (Thompson-metric contraction would be the route).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 743: Blackwell-failure case.
- Nothing in this note stays OPEN.

## Update 2026-12-02
No closed form is expected for the value coefficient under general or persistent reaction. It solves a nonlinear
finite fixed-point system. The answer is the characterisation already proved: the exact `Σ_{k≤n} a^k` when reaction
is linear on constants (719/733 `Bm_exact`), the bounds `Σ alo^k ≤ B_n ≤ Σ ahi^k` (733), and the limit as the unique
fixed point (741). Labelled "no closed form expected", not OPEN.

## Witness / NEGATIVE backfill (check-first)

Label: PARTIAL, as in this note (the file header defers to the note for the label; no mismatch, no label change).
`coeff_limit_witness` applies `coeff_limit` by name to two states (`Fin 2`) with `M e f = (1/2) * ((f 0 + f 1) / 2)`, monotone with Blackwell discounting at `ahi = 1/2`: a unique coefficient `Bs` solves `Bs e = 1 + M e Bs` in every state, `Bm M n → Bs`, and `Bs 0 = 2`.
`coeff_limit_without_discount_NEGATIVE` drops the named hypothesis `h1 : ahi < 1` (`ahi = 1`) in the same two-state model with the undiscounted `M e f = (f 0 + f 1) / 2` (monotonicity, Blackwell discounting at `ahi = 1` and `0 ≤ ahi` retained); no coefficient solves `Bs e = 1 + M e Bs` in every state.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
