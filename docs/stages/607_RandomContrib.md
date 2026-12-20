# Stage 607: ownership shares under random returns with new contributions

Status: PARTIAL

File: [`formal/RandomContrib.lean`](../../formal/RandomContrib.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 7 linter warnings, not errors).

It imports stage 605 `RandomShares`.

Model (stage 531): `x' h = (x h · g h + e h) / ∑_k (x k · g k + e k)`, with returns `g` drawn i.i.d. from a finite law `q`.

* `floor`: if shares sum to one, a household with `e h > 0` gets a next-period share of at least
  `e h / (∑ g + ∑ e)`. This holds on every path, so contributors are never squeezed out.
* `ratio_le`: a household with `e k = 0` satisfies `x' k / x' h ≤ (x k / x h)(g k / g h)` against any `h`.
* `ratio_zero_ae`: suppose `k` never contributes and `E_q log g h > E_q log g k`. Then `x k / x h → 0` almost surely,
  whatever `h` and the others contribute. The proof compares with the no-contribution path and squeezes, using
  stage 605 (iii).

Closes the item stage 605 left out ("new contributions `e > 0` are not covered") for these two questions: whether a
contributor survives (it does) and whether a non-contributor is driven out (it is).
Still OPEN: the long-run distribution of shares among contributors. This is a Markov chain on the simplex, and
neither the existence nor the uniqueness of a stationary law is shown.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 608, 640: long-run law of shares.
- Nothing in this note stays OPEN.

## Witness and NEGATIVE

Witness: `floor_witness` (added in this round; none was present).
Shares `x = ![1 / 2, 1 / 2]`, return factors `g = ![1, 1]`,
contributions `e = ![1, 0]`; `floor` is applied by name and
household `0`'s next share is at least `1 / 3` (in fact `3 / 4`).

NEGATIVE: `floor_hg_drop_NEGATIVE` (added in this round). The
same shares and contributions with `g = ![1, -10]`, dropping the
named hypothesis `hg` (nonnegative return factors); `hx`, `hx1`,
`he` and `heh` are retained. The conclusion fails: the bound is
`-(1 / 8)` but the next share is `-(3 / 7)`, below it, because
the raw total is negative.

Limits: the witness instantiates the deterministic `floor`, not
the almost-sure `ratio_zero_ae` or `ratio_le`, and the NEGATIVE
drops `hg` for `floor` only. Status remains PARTIAL as in the
file header; the stationary-law OPEN item and its later closure
above are unchanged. The audit count above is the actual 5
`#print axioms` declarations (3 before this round, plus the two
added here).
