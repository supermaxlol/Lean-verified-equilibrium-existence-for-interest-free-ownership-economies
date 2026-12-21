# Stage 767 — KernelSplit: Incomplete markets: no common pricing kernel (NEGATIVE)

Status: NEGATIVE

File: [`formal/KernelSplit.lean`](../../formal/KernelSplit.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `KernelSplit`. This addresses the part of "incomplete markets with different beliefs and different risk
aversion under correlated failure" that Stage 602 left unclaimed ("a common kernel across households").

## Counterexample
There are two dates, two states with probability `1/2` each, and log utility. The only asset is a safe bond in zero
net supply at price `q`.
- Household 1 has endowments `1; (1, 2)`: its project fails in state 1.
- Household 2 has endowments `1; (2, 1)`: its project fails in state 2.

- `equilibrium`: at `q = 3/4` holding no bond is optimal for both, so the bond market clears. Proof:
  `log t ≤ t − 1` and `1/e₁ + 1/e₂ = 3/2`.
- `kernels_differ`: the state prices `π_s c₀/c_s` are `(1/2, 1/4)` and `(1/4, 1/2)`. Both price the bond at `3/4`,
  but no single state-price vector supports both households.
- `overweight_differ`: the risk-neutral weights are `(2/3, 1/3)` and `(1/3, 2/3)`. Each household overweights the
  state where its own project fails.

## Meaning
With incomplete markets and correlated, household-specific failure, pricing is household by household. This is what
602 proves, and in general nothing more holds: there is no common kernel and no common overweighting. Equal beliefs and
equal risk aversion are special cases, so the negative result covers different beliefs and risk aversion too.

## Status
PROVED (NEGATIVE result). `KernelSplit.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 4 audited statements. Confirmed by the release CI build.

## Witness / NEGATIVE backfill (check-first, this round)
The module itself is the NEGATIVE counterexample, but no concrete
witness/NEGATIVE pair for its headlines was present in
`formal/KernelSplit.lean`; added
`KernelSplit.equilibrium_kernels_witness` (`equilibrium` and
`kernels_differ` applied by name: no trade optimal for both
households at `q = 3/4`, state prices differ, no common `ψ`) and
`KernelSplit.opt_without_reciprocal_sum_NEGATIVE` (same one-bond
model with `e1 = e2 = 1`, `b = 1/4`, dropping the named hypothesis
`hs : 1/e1 + 1/e2 = 3/2` of `opt`, positivity hypotheses retained;
`V (3/4) 1 1 (1/4) = log (65/64) > 0 = V (3/4) 1 1 0`), each with a
qualified `#print axioms`. **Label mismatch flagged:** this note said
NEGATIVE / PROVED (NEGATIVE result) while the module header said
`Status: draft.`; the header has been aligned to
`Status: PROVED (NEGATIVE result).` so header and note agree (the
note's compiled/audit evidence above is for the pre-existing
declarations). Honest status of this round: the additions are **not
compiled** (no local compile run) and the new axiom audits are **not
in evidence** until a compile/CI verdict covers them.
