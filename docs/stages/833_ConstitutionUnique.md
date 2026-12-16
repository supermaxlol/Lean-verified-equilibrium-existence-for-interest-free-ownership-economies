# Stage 833 — ConstitutionUnique (the numbers of the unified constitution are unique)

Status: PROVED

File: [`formal/ConstitutionUnique.lean`](../../formal/ConstitutionUnique.lean) (4 theorems; imports UnifiedConstitution). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

832 proves that a unified constitution exists. It does not say whether two constitutions built from the same
primitives can differ.

## Proved

**`return_unique`.** If `S(1) > 0` and `R, R' ≥ 1` both solve `(R − 1) S(R) = n`, then `R = R'`. The left side is
strictly increasing on `[1, ∞)`, because `R − 1` rises and the members' total contribution `S` does not fall (827
`S_mono`).

**`numbers_unique`.** Take two unified constitutions with allocations `x, x'`, tests `σ, σ'` and returns `R, R'`.
Then the energy value `value(x) = value(x')`, so the cash yield, the guaranteed payout, the foreign share and the home
dividend agree; the evidence inflow `flg(σ) = flg(σ')`; the returns agree, `R = R'`; and every household's
contribution and the total contribution agree.

**`alloc_not_unique`, `test_not_unique`.** The allocation and the test need not be unique. With two energy uses of
equal value and one unit of budget, both corner allocations are optimal and differ. With `α ≡ 0` and `β ≡ 0` every
feasible test gives the same inflow.

So what members, the investor and claimants receive is determined by the primitives. Only the physical split
between equally valued uses and the choice between equally good tests are left free.

## Not claimed

- Uniqueness of `x` or `σ` themselves (shown false in general).
- Uniqueness when `S(1) = 0`, i.e. when no member saves at return one.
