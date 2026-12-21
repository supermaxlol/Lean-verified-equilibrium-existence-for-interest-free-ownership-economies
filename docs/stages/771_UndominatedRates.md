# Stage 771 — UndominatedRates: Shocks up to R ≥ 2 by removing dominated rates

Status: PARTIAL

File: [`formal/UndominatedRates.lean`](../../formal/UndominatedRates.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `UndominatedRates` (imports `LogInfinite`). Partly closes "the 746 theorem for R ≥ 2".

## Statement

In 708's price-impact model, with `z = (1 − κ)W`, next wealth is `ρ z(2 − z)` and the reward `log κ`.
Stage 762 showed that for `R ≥ 2` some admissible rates give zero next wealth.

* `dominated`: if `z > 1` then `W > 1`, the rate `κ' = 1 − 1/W` is admissible, `log κ' > log κ`, and
  `g(W, κ') = 1 ≥ g(W, κ)`. Every rate with `z > 1` is beaten on both reward and next wealth.
* `undominated_nonempty`: the undominated rates contain `(max(0, 1 − 1/W), 1)`.
* `invariant`: on undominated rates, for every `R ≥ 1`, `(0, R]` is invariant and next wealth is
  positive.
* `factor_bounds`: on undominated rates `log(2 − z) ∈ [0, log 2]` for every `R`.

## Meaning

The breakdown in 762 comes only from dominated rates. On undominated rates the two facts that drive
746 hold for every shock bound.

## Still OPEN

The 746 optimality theorem itself for `R ≥ 2`. It needs 739 with a state-dependent action set
(`κ ≥ 1 − 1/W`), and the dominance step needs the value to be nondecreasing in wealth.

## Status

PARTIAL (proved partial closure). `UndominatedRates.lean` compiles clean on 2026-12-03: 0 errors, 2 linter warnings, standard axioms only, no `sorryAx`. The 746 optimality theorem for `R ≥ 2` stays OPEN (state-dependent action sets; monotone value).

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair for a headline theorem was present in
`formal/UndominatedRates.lean`; added `UndominatedRates.invariant_witness`
(`R = W = ρ = 4`, undominated rate `κ = 3/4`; `invariant` applied by name,
giving `0 < g 4 (3/4)` and `4 * g 4 (3/4) ∈ Ioc 0 4`) and
`UndominatedRates.invariant_without_undominated_NEGATIVE` (same
`R = W = ρ = 4` with dominated rate `κ = 1/4`, dropping the named hypothesis
`hz : (1 - κ) * W ≤ 1`; then `g 4 (1/4) = -3`, so positivity of next wealth
and hence the conclusion fail), each with a qualified `#print axioms`.
**Label mismatch flagged:** this note said PARTIAL at the top and
"PROVED (partial closure)" at the bottom while the module header said
`Status: draft.`; the header and the note's closing label have been aligned
to PARTIAL (proved partial closure; the 746 optimality theorem for `R ≥ 2`
stays OPEN), so header and note agree. Honest status of this round: the
additions are **not compiled** (no local compile run) and the new axiom
audits are **not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
