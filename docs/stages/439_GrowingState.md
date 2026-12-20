# Stage 439: new issuance as a canonical-state transition (the 435 share law derived)

Status: PROVED

File: [`formal/GrowingState.lean`](../../formal/GrowingState.lean). Status: **proved** (8 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 10 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Setup
- `GState` carries the current units outstanding `N` together with a stage-409 `State H J N`.
- `issue` is a new transition:
  - it adds `γ N_j` new units to each enterprise;
  - a fraction `lam` of the new units is allocated pro rata, the rest `1 − lam` equally;
  - units become `(1 + γ) N`.
- The result is a valid canonical state: holdings are non-negative, units clear and resources are positive.
- `issue_share`: each household's share after issuance is **exactly** the stage-435 share law applied to its share before. The 435 law is derived from a state transition, not assumed.

## `grow`: the 409 market step (any inputs) alternated with issuance (any rate path)
At every date:
- the 409 equilibrium holds;
- shares form a distribution;
- resources are positive;
- units grow by `1 + γ_t`;
- the share after the date is the 435 law applied to the share after the market step.

When the market step leaves holdings unchanged (no secondary trade):
- shares follow the 435 path exactly;
- with `lam < 1` and `γ_t ≥ g0 > 0`, they converge to `1/n` (`grow_converges`).

## Not proved
- Convergence when secondary trade changes holdings each date.
- The cash cost of reinvestment inside the issuance transition. Resources, reserves and the pool are unchanged by `issue`.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage439_witness_issue_share` applies `issue_share` to the shared growing state with `γ = 1`, `lam = 1/2`: household `0`'s post-issuance share is the stage-435 law applied to its initial share `1/2`.
* NEGATIVE: `stage439_negative_drop_gamma_nonneg` drops `hγ` (`0 ≤ γ`) of `alloc_nonneg` in the same model: `γ = -2` gives household `0` allocation `-6`.
* Hollow test: the witness conclusion is the derived share law for the actual state transition, and the NEGATIVE is a negative allocation; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose issuance with the cash side of reinvestment (stage 440) or with convergence under secondary trade in one statement. Label unchanged: PROVED.
