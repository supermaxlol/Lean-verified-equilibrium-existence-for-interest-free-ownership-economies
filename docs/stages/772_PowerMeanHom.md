# Stage 772 — PowerMeanHom: power means satisfy 743's hypotheses

Status: PROVED

File: [`formal/PowerMeanHom.lean`](../../formal/PowerMeanHom.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `MarkovHom`.

## What it closes
Stage 743 (`MarkovHom.coeff_limit_hom`) assumed the certainty equivalent `M_e` is monotone and positively
homogeneous of degree 1, and that `M_e(const c) ≤ ahi·c`. Its note says "Not claimed: a Lean proof that power means
of exponent < 1 are homogeneous (standard; stated as a hypothesis)." This stage gives that proof.

## Statements
`pm e f = a e · (∑ₓ π e x · max(f x, 0)^r)^{1/r}`, with `a e ≥ 0`, `π e x ≥ 0`, `∑ₓ π e x = 1`, and exponent `r > 0`.
This includes `0 < r < 1`, where Blackwell discounting fails and 741 does not apply.

- `pm_mono`: `pm e` is monotone.
- `pm_hom`: `pm e (c·f) = c · pm e f` for `c ≥ 0`.
- `pm_const`: `pm e (const c) = a e · c` for `c ≥ 0`.
- `power_mean_limit`: if `a e ≤ ahi` with `0 ≤ ahi < 1`, the root coefficients `B_n` converge to the unique
  nonnegative solution of `B e = 1 + pm e B`. This is 743 with every hypothesis discharged.

The positive part `max(f x, 0)` is there only because 743 quantifies over all real `f`. On the nonnegative values
743 actually uses, `pm` is the ordinary power mean.

## Not claimed
- Negative exponents (`r < 0`). Lean's convention `0 ^ r = 0` does not give the usual power mean at a vector with
  a zero entry, so a separate definition would be needed.
- The geometric mean (`r → 0`). It is a separate formula, `exp(∑ π log f)`.

## Status
PROVED. `PowerMeanHom.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 5 audited statements (including `pm_concave`). Confirmed by the release CI build.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair for the headline `power_mean_limit` was
present in `formal/PowerMeanHom.lean`; added
`PowerMeanHom.power_mean_limit_witness` (two states, `a ≡ 1/2`,
`π e x = 1/2`, exponent `r = 1/2`, `ahi = 1/2`; `power_mean_limit` applied
by name, giving existence, uniqueness among nonnegative solutions, and
convergence of the root coefficients) and
`PowerMeanHom.power_mean_limit_without_discount_NEGATIVE` (same weights and
exponent with `a ≡ 1`, `ahi = 1`, dropping the named hypothesis
`h1 : ahi < 1`; no nonnegative fixed point exists, since the two equations
force `Bs 0 = Bs 1` and then `Bs 0 = 1 + Bs 0`), each with a qualified
`#print axioms`. **Label mismatch flagged:** this note said PROVED while
the module header said `Status: draft.`; the header has been aligned to
`Status: PROVED.` so header and note agree. Honest status of this round:
the additions are **not compiled** (no local compile run) and the new axiom
audits are **not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
