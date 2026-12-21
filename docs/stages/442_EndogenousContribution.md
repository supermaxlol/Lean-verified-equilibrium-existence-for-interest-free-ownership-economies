# Stage 442: contributions respond to the payout rule

Status: PROVED

File: [`formal/EndogenousContribution.lean`](../../formal/EndogenousContribution.lean). Status: **proved** (9 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 11 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Setup
- `n` households each choose a contribution `y ∈ [0, C]` at cost `k` per unit. Output is `θ` per unit contributed.
- Output is paid by the stage-435 mixed rule: a fraction `lam` pro rata to contribution, the rest split equally.
- Each household's private marginal return is `m = θ(lam + (1 − lam)/n) − k`.

## Results
- `pay_eq`: payoff is linear in a household's own contribution, with slope `m` whatever the others do.
- `best_full`, `best_zero`: if `m > 0`, contributing the maximum is strictly best; if `m < 0`, contributing nothing is.
- `equal_free_ride`: under equal split with `θ < nk`, nobody contributes, even when each unit creates more than it costs. `pro_rata_contributes`: under pro rata with `k < θ`, everyone contributes fully.
- `tradeoff`: for `n > 1`, raising `lam` strictly raises the incentive `m`. It also strictly raises the stage-435 factor `ρ`, which slows the convergence of shares to equality.
- `example3`: with `n = 3`, `θ = 2`, `k = 1`, equal split gets no contributions and pro rata gets full ones. The middle rule `lam = 1/2` still gets full contributions (`m = 1/3`) and still deconcentrates ownership (`ρ = 3/4`).

The mathematics states the trade-off; it does not choose `lam`.

## Not proved
- Nonlinear costs or risk aversion.
- Contributions that feed into later-period ownership. Here contributions are one-shot.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage442_witness_tradeoff` applies `tradeoff` with `θ = 2`, `k = 1`, `n = 3`, `γ = 1`, raising `lam` from `0` to `1/2`: incentive `m` and contraction factor `rho` both rise.
* NEGATIVE: `stage442_negative_drop_n_gt_one` drops `hn` (`1 < n`) in the same model with `n = 1`: raising `lam` does not raise `m`, which stays at `1`.
* Hollow test: the witness conclusion is the joint incentive/deconcentration trade-off, and the NEGATIVE is absence of the incentive gain; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose the one-shot contribution incentive with multi-period ownership dynamics from the resulting contributions. Label unchanged: PROVED.
