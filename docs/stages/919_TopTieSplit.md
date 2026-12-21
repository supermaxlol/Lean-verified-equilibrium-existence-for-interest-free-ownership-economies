# Stage 919: TopTieSplit (ties at the top patience)

Status: NEGATIVE

File: [`formal/TopTieSplit.lean`](../../formal/TopTieSplit.lean) (4 audited declarations; imports Mathlib, `StationaryHolder`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stage 908 built the stationary state with one most patient household. Here several households
share the top patience: `β_i R = 1` for every `i` in a set `S`.

* `tie_stationary`: take any capital holdings `k_i ≥ 0` that are zero outside `S` and add up to
  `K`. Then each household in `S` holding `k_i` forever is optimal for it, and each household
  outside `S` (with `β_i R ≤ 1`) consuming its grant is optimal for it. Capital clears.
* `tie_split_free`: if two households tie at the top, then for every `θ ∈ [0, 1]` the split
  `(θ K, (1 - θ) K)` is such a stationary state. So the stationary state does not pin down how
  tied households share the capital.

So under the no-borrowing limit with ties, capital still goes only to the most patient. Among
them, the split is decided by history, not by the stationary conditions.

## Not claimed

Which split is reached from given starting wealth.

## Backfill witness and NEGATIVE

- `tie_stationary_witness` applies `tie_stationary` by name (first conjunct) at `I = Fin 2`, `β = fun _ => 1 / 2`, `R = 2`, `y = fun _ => 1`, `k = fun i => if i = 0 then 1 else 0`, `S = {0}`.
- `tie_stationary_NEGATIVE` drops the single named hypothesis `hout` in the same model with `k = fun _ => 1`; the other hypotheses still hold, but total capital `2` differs from capital inside `S`, `1`.
- Audited count 2 → 4, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL/NEGATIVE label, while this note keeps NEGATIVE; the label is not upgraded. Not compiled in this evidence; no CI verdict.
