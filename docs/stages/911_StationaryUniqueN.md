# Stage 911: StationaryUniqueN (one resting distribution for any patience)

Status: PROVED

File: [`formal/StationaryUniqueN.lean`](../../formal/StationaryUniqueN.lean) (10 audited declarations; imports Mathlib, `GrantSaving`). This backfill edit was not compiled and no CI verdict for it is in evidence.

For the unconstrained joint path of Stage 885 with `γ > 0` and `λ < 1`:

* `fixed_eq`, `fixed_pos`, `denom_pos`: a resting distribution satisfies
  `s_i ((1 + γ) B - (1 + λγ) β_i) = c B` with `B = Σ β_j s_j`, `c = (1 - λ)γ/n`; all shares and
  denominators are positive.
* `stationary_formula`: `s_i = c B / ((1 + γ) B - (1 + λγ) β_i)`.
* `fixed_secular`: `Σ_i c β_i / ((1 + γ) B - (1 + λγ) β_i) = 1`, strictly falling in `B`.
* `stationary_unique`: two resting distributions are equal, for any number of households and any
  patience.
* `stationary_patience_order`: more patient households hold larger resting shares.

## Not claimed

Convergence to the resting distribution with unequal patience and three or more households.

## Backfill witness and NEGATIVE

- `stationary_unique_witness` applies `stationary_unique` by name at `Fin 2`, `γ = 1`, `λ = 0`, equal patience `fun _ => 1 / 2`: the resting distributions `![1 / 2, 1 / 2]` and `fun _ => 1 / 2` are equal.
- `stationary_unique_NEGATIVE` drops the single named hypothesis `hl1` (`lam < 1`) with `λ = 1`; `hγ`, `hl0`, `hβ` still hold. Both `![1, 0]` and `![0, 1]` are resting distributions at patience `![1, 1 / 2]`, so uniqueness fails.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
