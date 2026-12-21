# Stage 630 — KnifeDichotomy

Status: PARTIAL

File: [`formal/KnifeDichotomy.lean`](../../formal/KnifeDichotomy.lean`). Axiom audits: 4 qualified `#print axioms` (`KnifeDichotomy.escape`, `KnifeDichotomy.dichotomy`, `KnifeDichotomy.dichotomy_witness`, `KnifeDichotomy.dichotomy_hX_drop_NEGATIVE`); `evidence/axioms/KnifeDichotomy.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** For i.i.d. real moves bounded by c with P(X ≠ 0) > 0: almost surely the walk returns within every δ > 0
infinitely often **if and only if** the mean is zero.

- `escape`: a nonzero mean gives |S_n| → ∞ a.s. (Mathlib `strong_law_ae`: S_n/n → m, so |S_n| > n|m|/2 eventually).
- `dichotomy`: "if" = stage 629 `ae_all_windows`; "only if" = `escape`.

Limits (actual): `dichotomy` assumes measurable i.i.d. real moves (`hXm`, `hX`, `hid`) bounded by `c` (`hc`) with `P(X_0 ≠ 0) > 0` (`hne`), on a probability space; `escape` assumes independence, identical distribution, integrability of `X_0`, and a nonzero mean. The iff is between a.s. recurrence within every `δ > 0` infinitely often and mean exactly zero; unbounded moves are not claimed by this stage.

## Witness and NEGATIVE

`dichotomy_witness`: fair-coin product model with stage 628's i.i.d. `±1` moves `KnifeBounded.witnessX`, `c = 1`, mean `0`; `dichotomy` applied by name gives the recurrence side. `dichotomy_hX_drop_NEGATIVE`: same measure, bound and one-period `±1` law reading coordinate `0` at every date (`corrX`); `hXm`, `hid`, `hc`, `hne` retained, `hX` dropped (`corrX 0 = corrX 1`, so both-`1` has probability `1/2`, not `1/4`), the mean is still `0` yet `|S_n| = n`, so the iff fails.
