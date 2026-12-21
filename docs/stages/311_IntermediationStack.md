# Stage 311: The interest-free intermediation stack (capstone)

Status: PARTIAL

Lean 4.35 + Mathlib. 12 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Setting
A lender advances `I` per member at zero markup. The pooled per-member shortfall after collateral is `X`. The buffer is
`B = κ − c·a + k + (1−h)·C`:
takaful contribution, minus verification cost (301/308), plus reserve capital (304/310), plus haircut-LOLR liquidity (305). The lender receives `I − max(X − B, 0)`.

## Results
- `receipts_le`, `receipts_full`: the lender never receives more than principal, and is paid in full whenever `X ≤ B`.
- `fail_le`: P(not paid in full) ≤ Var X / (B − E X)² (Chebyshev, proved in the file).
- `shortfall_le`: the lender's expected loss is ≤ Var X / (B − E X).
- `buffer_ps`: profit sharing audits with probability `a ≤ θ` (308), so sizing at `θ` is conservative.
- `stack`: if the θ-sized buffer exceeds the mean loss and the pool has variance `ρv + (1−ρ)v/N`, all four hold. The failure probability is ≤ `(ρv + (1−ρ)v/N)/(B_θ − μ)²` and the expected loss is ≤ `(ρv + (1−ρ)v/N)/(B_θ − μ)`.
- `stack_limit`: as N → ∞ the bounds fall to the correlated floor `ρv/d`.
- `stack_sizing`: failure ≤ α once Var ≤ α(B − E X)².

## Reading
A zero-markup lender is made whole in expectation, up to an explicit and shrinking bound, by non-interest components alone: contributions, verification, reserves, and haircut central-bank liquidity.

## Honest limits
- Chebyshev bounds only.
- Buffer components are given numbers, not financed inside the model.
- The shortfall `X` is exogenous.
- The stack composes the earlier stages at the level of their conclusions (as parameters); it does not re-derive them inside one model.

## Witness, NEGATIVE, composition (fix brief four tests)

- Witness `stack_witness`: two states, probabilities `![1/4, 3/4]`, pooled loss `![0, 4]`
  (`Ex = 3`, `Var = 3 = ρv + (1-ρ)v/N` at `ρ = 1/2`, `v = 4`, `N = 2`), `I = 10`, buffer
  components `κ = 5`, `c = 1`, `a = 1/2 ≤ θ = 1`, `k = 1`, `h = 1/2`, `C = 2` (θ-sized buffer
  `6 > Ex`); every hypothesis is discharged concretely and `stack` is applied by name.
- NEGATIVE `stack_NEGATIVE`: same pool and components but audit probability `a = 10`, dropping
  the named hypothesis `ha : a ≤ θ`; every other hypothesis still holds, but verification cost
  eats the buffer to `-3`, failure probability is `1`, and the headline bound is `1/3`, so the
  conclusion fails.
- Composition: OPEN. The module imports only Mathlib; stages 301/304/305/308/310 enter only as
  parameters, no earlier-stage theorem is used. Hollow test: the headline bounds are derived
  (Chebyshev in-file), not supplied hypotheses. New declarations pending CI verdict.
