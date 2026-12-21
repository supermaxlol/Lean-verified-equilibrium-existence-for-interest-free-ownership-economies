# Stage 256 — Debreu decomposition of excess demand

Status: PARTIAL

Lean 4.35 / Mathlib, 7 declarations, all `[propext, Classical.choice, Quot.sound]`. Mathlib-only.

Setting: a price `p` and a vector `z` with `p · z = 0`. `proj p i` is the projection of the
unit vector of good `i` onto the hyperplane `p · x = 0`.

- `nsq_pos` — the squared norm of a strictly positive price is positive.
- `proj_walras` — each projected direction has zero value at `p`.
- `decomposition` — `z = ∑ i, (z i + lam * p i) • proj p i` for every `lam`.
- `exists_positive_coeff` — at a strictly positive price the coefficients can be made
  strictly positive.
- `positive_decomposition` — any Walrasian vector splits into one summand per good, each
  a positive multiple of that good's budget-feasible direction and each obeying Walras'
  law on its own.

Limits: this is the decomposition step of Sonnenschein–Mantel–Debreu only. That each
summand is the demand of a fixed preference relation is not proved; Mantel surjectivity
remains open.

Four tests (fix brief section 1). Witness: `witness_positive_decomposition`
at `p = ![1, 2]`, `z = ![2, -1]`, both hypotheses checked and the headline
applied. NEGATIVE: `positive_decomposition_NEGATIVE` drops the named
hypothesis `hwal` at the same price with `z = ![1, 0]`; pricing any
decomposition into individually Walrasian summands would give `p · z = 0`,
contradicting `p · z = 1`. Composition: the headline is proved inside the
file from `decomposition`, `exists_positive_coeff` and `proj_walras`; the
file is Mathlib-only, so no cross-stage import is claimed. Hollow: the
positive coefficients and the splitting are constructed, not supplied.
