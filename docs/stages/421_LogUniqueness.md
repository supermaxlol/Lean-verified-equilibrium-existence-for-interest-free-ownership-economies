# Stage 421: uniqueness of the log-household equilibria

Status: PROVED

File: [`formal/LogUniqueness.lean`](../../formal/LogUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 declarations with qualified `#print axioms` lines (5 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Results
- `revenue_strictMono`, `revenue_injective`: proceeds `q · min(θq, K)` strictly increase in the
  price for q > 0.
- `multi_log_unique`: the stage-414 log equilibrium is unique.
- `old_price_eq`: in stage 415 every equilibrium has secondary price Σβc / Σ(1−β)a.
- `secondary_log_unique`: the stage-415 log equilibrium is unique.

## Not claimed
- Uniqueness for general (non-log) demand.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_multi_log_unique` applies `multi_log_unique` and `secondary_log_unique` to identify every equilibrium price on the stage-414 model (`q = 1` both issues) and stage-415 model (`qo = 2/3`, `qn = 4/3`).
* NEGATIVE: `revenue_injective_NEGATIVE` drops `h1 : 0 < q₁` in `revenue_injective` at `θ = 1`, `K = 10`, `q₁ = -1`, `q₂ = 1`: revenues agree (`1 = 1`) but prices differ. Uniqueness is a positive-price statement.
* Composition: The witness composes uniqueness with the explicit equilibria of stages 414–415; that identification is the composition.
* Hollow test: Price identification is derived from uniqueness plus the explicit equilibrium, not supplied. Label unchanged: PROVED.
