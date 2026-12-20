# Stage 312: Mantel with endowments

Status: PROVED

Lean 4.35 + Mathlib. 16 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

`mantel_endow`: let `Z` be continuous on a compact `P ⊆ S_ε` and satisfy Walras' law. Then there are `A` and an explicit `M = 2(B_Z + |A|) ≥ 0` such that for every endowment profile with all `e_k,i ≥ M` and every `p ∈ P`:
- consumption `c_k(p) = e_k + x_k(p)` aggregates to excess demand: `Σ_k (c_k − e_k) = Z(p)`;
- consumption is nonnegative;
- the budget binds: `p·c_k = p·e_k`;
- `c_k(p)` is the unique maximizer of `U_k(c) = u_k(c − e_k)` (monotone, quasiconcave) on `{c | p·c ≤ p·e_k}`.

`xd_abs`: trades are bounded by `2(B_Z + |A|)`, which gives the positivity condition.

Honest limits:
- Endowments must be large enough (≥ M), not arbitrary.
- Continuity of utility is not proved.
- Preferences depend on the price domain P (constructed, as in Mantel).

## Witness, NEGATIVE, composition (fix brief four tests)

- Witness `mantel_endow_witness`: two goods, compact singleton price set `{![3/5, 4/5]}`
  (unit sphere, coordinates `≥ ε = 1/2`), constant excess demand `![4, -3]`, continuous, Walras
  `3/5·4 + 4/5·(-3) = 0`; every hypothesis is discharged concretely and `mantel_endow` is
  applied by name.
- NEGATIVE `mantel_endow_NEGATIVE`: same model with excess demand `![4, 0]`, dropping the named
  Walras hypothesis `hW` (value at the price `12/5 ≠ 0`); compactness, continuity, sphere and
  positivity still hold, but with endowments `e k i = M` the net trades aggregate to
  `64/25 ≠ 4` in good 0 for every `A, M` (the `A` and `M` terms cancel), so no `A, M` make the
  headline conclusion true.
- Composition: OPEN. The module imports only Mathlib and re-derives stages 306/307 internally;
  it does not import them, so no earlier-stage theorem is used. Hollow test: the headline
  conclusion is not a supplied hypothesis or field projection. New declarations pending CI
  verdict.
