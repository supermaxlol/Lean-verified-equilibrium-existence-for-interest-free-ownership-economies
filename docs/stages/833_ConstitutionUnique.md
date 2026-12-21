# Stage 833 — ConstitutionUnique (the numbers of the unified constitution are unique)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/ConstitutionUnique.lean`](../../formal/ConstitutionUnique.lean) (6 theorems; imports UnifiedConstitution). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness833` module, so an in-file pair was added. `numbers_unique_witness` applies `numbers_unique` by name at two households (`δ = 1`, `w = 2`, `yo = 1`, so `S(1) = 1` and `S(2) = 3 / 2`), two energy uses (`cp = v = 1`, budget `1`, `x = x' = ![1, 0]`), zero evidence functions with `πp = 1`, `D = 3 / 2`, `wf = 0`, `B = k = 1`, tests `σ = σ' = 0`, `δb = 0`, `K0 = Q = 1` and returns `R = R' = 2`. `numbers_unique_NEGATIVE` keeps the same primitives with first allocation `x = ![0, 0]`, dropping the single named hypothesis `hxo` (optimality of `x`); the conclusion is then false since `value v x = 0 ≠ 1 = value v x'`.
