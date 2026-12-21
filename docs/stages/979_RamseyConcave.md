# Stage 979: RamseyConcave (resources with partial depreciation are concave in capital)

Status: PROVED

File: [`formal/RamseyConcave.lean`](../../formal/RamseyConcave.lean) (4 audited declarations; imports Mathlib, `TransitionOptimal`). Not compiled in this backfill round; no CI verdict in evidence.

With depreciation `0 ≤ δ`, capital `K` yields the resources `f(K) = A K^α + (1 - δ) K` for
consumption and next period's capital: `c_t + K_{t+1} = f(K_t)`, that is
`K_{t+1} = (1-δ)K_t + I_t` with investment `I_t = A K_t^α - c_t`.

* `fK_concave`: `f(a) ≤ f(b) + R(b)(a - b)` for `a, b > 0`, where `R(b) = 1 - δ + α A b^(α-1)`
  is the gross return of Stage 937. So `R` is the slope of `f`, and `f` lies below each tangent.
* `fK_pos`: `f(K) > 0` for `K > 0` and `δ ≤ 1`.

This is the only property of technology that Stage 980 uses.

## Not claimed

Existence of an optimal path from an arbitrary start.

## Backfill audit

Witness and NEGATIVE were already in the formal file, so no formal edit
was made in this round: `witness_fK_concave` applies `fK_concave` and
`fK_pos` by name at `α = 1 / 2`, `A = 1`, `δ = 0`, `a = 4`, `b = 1`.
NEGATIVE: `fK_concave_NEGATIVE` drops the named hypothesis `hα1`
(`α < 1`) in the same model at `α = 2`, where resources lie strictly
above the tangent, so the conclusion fails. The audited-declaration
count is corrected from 2 to 4 to match the four `#print axioms` lines.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
