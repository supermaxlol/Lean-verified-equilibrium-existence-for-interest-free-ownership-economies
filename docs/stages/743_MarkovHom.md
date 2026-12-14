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
