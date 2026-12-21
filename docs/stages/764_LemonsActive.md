# Stage 764 — LemonsActive: Active lemons resale (`g(1 − f) > 1`)

Status: PROVED

File: [`formal/LemonsActive.lean`](../../formal/LemonsActive.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 2 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `LemonsActive` (imports `Lemons`). Closes the open item of Stage 760.

## Statement
Units `k ∈ U` (finite, nonempty) have qualities `v_k > 0`, known to their holders, and weights `w_k > 0`. At price `p`
the units offered are `Sel(p) = {k : v_k < (1 − f)p}`. Buyers pay `g` times the average quality offered. A pooling
equilibrium with trade is a price `p > 0` with `Sel(p)` nonempty and `p Σ_{Sel(p)} w = g Σ_{Sel(p)} w v`.

- `exists_largest`: if `g > 0` and `g(1 − f) > 1`, a pooling equilibrium with trade exists, and there is a largest one.
  It sells every unit sold in any equilibrium, and its price is the highest equilibrium price.
- `resale_path`: in a loop with `g_t(1 − f_t) > 1` at every date, every date has a largest resale equilibrium. The
  path of these prices is unique.

## Proof
Offered sets are nested in the price (`sel_mono`). Enlarging an offered set adds units at least as good as every unit
already in it, so the pooling price rises (`cross`, `price_mono`). Start from the worst unit `k₀`: at price `g v_{k₀}`
it is offered, because `v_{k₀} < (1 − f) g v_{k₀}`. That offered set `B₀` satisfies `B₀ ⊆ Sel(price B₀)`. Among the
offered sets `B` with `B ⊆ Sel(price B)`, take one of largest size. Then `Sel(price B)` is again such a set and
contains `B`, so it equals `B`: a fixed point. Any equilibrium set `A` is such a set too. Comparing prices shows
`A ⊆ B`, and price monotonicity gives `p_A ≤ p_B`.

## Together with 760
`g(1 − f) ≤ 1` gives no trade (760). `g(1 − f) > 1` gives a largest trading equilibrium (764). So existence of a
pooling resale price is settled for every value of `g(1 − f)`.

## Limits
- Smaller equilibria are not ruled out; there can be several.
- Resale proceeds are not fed back into household financing.
- Separating mechanisms are not covered.

## Status
PROVED. `LemonsActive.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 2 audited statements (`exists_largest`, `resale_path`). Confirmed by the release CI build.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/LemonsActive.lean`;
added `LemonsActive.exists_largest_witness` (one unit, weight and quality
`1`, `f = 0`, `g = 2`; `exists_largest` applied by name) and
`LemonsActive.exists_largest_without_gains_NEGATIVE` (same one-unit model
with `g = 1/2`, dropping the named hypothesis `hgf : 1 < g * (1 - f)`,
all other hypotheses retained; no pooling equilibrium with trade
exists), each with a qualified `#print axioms`. **Label mismatch
flagged:** this note said PROVED while the module header carried no
Status line; a `Status: PROVED.` line has been added to the header so
header and note agree.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
