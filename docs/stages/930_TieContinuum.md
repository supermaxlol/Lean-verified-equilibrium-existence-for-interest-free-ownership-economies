# Stage 930: TieContinuum (under a tie, resting ownership is not pinned down)

Status: NEGATIVE

File: [`formal/TieContinuum.lean`](../../formal/TieContinuum.lean) (5 audited declarations; imports Mathlib, `ConstrainedShares`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stage 919 showed that when several households tie at the top patience, any split of the capital
among them is optimal. This stage shows the matching fact for ownership shares. Take the issuance
rule of Stage 909 with `γ > 0` and `λ < 1`.

* `tie_rest`: for every distribution `θ` on the simplex, the shares `s = issue θ` are a rest
  point of saving then issuance, for the saving fractions `κ_i = θ_i / s_i`. These fractions are
  zero exactly where `θ` is zero, so `θ` can be put on any tied set.
* `tie_distinct`: different `θ` give different rest points.

So with a tie there is a continuum of resting ownership distributions, one for each way the
tied households divide their saving. The model does not say which one is reached.

## Not claimed

That a given split of the capital in Stage 919 produces a given `θ`;
which rest point a path reaches.

## Backfill witness and NEGATIVE

- `tie_rest_witness` applies `tie_rest` by name at `I = Fin 2`, `γ = 1`, `λ = 1 / 2`, `θ = (3 / 4, 1 / 4)`.
- `tie_rest_NEGATIVE` drops the single named hypothesis `hθ` at the same `γ` and `λ` with constant weights `3 / 4` at both households (sum `3 / 2`, not a distribution); the saving step returns `1 / 2` at household `0`, not `3 / 4`, so the `saveStep κ s = θ` conjunct fails.
- Audited count 3 → 5, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL/NEGATIVE label, while this note keeps NEGATIVE; the label is not upgraded. Not compiled in this evidence; no CI verdict.
