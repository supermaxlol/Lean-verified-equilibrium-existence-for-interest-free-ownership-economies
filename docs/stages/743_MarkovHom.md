# 743 MarkovHom (persistent-Markov coefficient without Blackwell discounting)

Status: PROVED

File: [`formal/MarkovHom.lean`](../../formal/MarkovHom.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 3 linter warnings, not errors).

Closes the open case of 741 (certainty equivalents where Blackwell discounting fails, e.g. power mean with
exponent below 1). Assumes only that `M_e` is monotone and positively homogeneous of degree 1 (true of every power
mean at any exponent and of the Epstein–Zin certainty equivalent; cf. 677 `Mt_hom`), plus 733's bound
`M_e(c) ≤ ahi·c` with `ahi < 1`.
- `fixed_unique`: at most one nonnegative solution of `B(e) = 1 + M_e(B)` (max-ratio argument, as 394/608).
- `Bm_mono`: the root coefficients `B_n` of 733 increase.
- `coeff_limit_hom`: `B_n → B*`, `B*` solves the system, and it is the unique nonnegative solution. Bounds of
  741 `coeff_limit_bounds` apply unchanged (they use only monotonicity and 733's constant bounds).

Not claimed: a Lean proof that power means of exponent < 1 are homogeneous (standard; stated as a hypothesis).
Still OPEN: a closed form for persistent reaction.

## Witness / NEGATIVE backfill (check-first)

Label: PROVED, as in this note and the file header (no mismatch, no label change).
`coeff_limit_hom_witness` applies `coeff_limit_hom` by name to two states (`Fin 2`) with `M e f = (1/2) * ((f 0 + f 1) / 2)`, monotone and positively homogeneous with constant bound at `ahi = 1/2`: a nonnegative coefficient `Bs` solves `Bs e = 1 + M e Bs` in every state, unique among nonnegative solutions, `Bm M n → Bs`, and `Bs 0 = 2`.
`coeff_limit_hom_without_discount_NEGATIVE` drops the named hypothesis `h1 : ahi < 1` (`ahi = 1`) in the same two-state model with the undiscounted `M e f = (f 0 + f 1) / 2` (monotonicity, positive homogeneity, the constant bound at `ahi = 1` and `0 ≤ ahi` retained); no nonnegative coefficient solves `Bs e = 1 + M e Bs` in every state.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
