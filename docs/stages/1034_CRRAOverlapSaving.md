# Stage 1034: CRRAOverlapSaving (CRRA saving with overlapping payoffs)

File: [`formal/CRRAOverlapSaving.lean`](../../formal/CRRAOverlapSaving.lean) (18 audited declarations; imports Mathlib, `EISPlan`, `OverlappingPayoffs`). Backfill status: **not compiled** in this round; no CI verdict in evidence for the added declarations.

Stage 480 (`OverlappingPayoffs`) solved the log household's portfolio when issue payoffs overlap
across states and left non-log utility with overlap open. Stage 504 (`CrraOverlap`) gave the
equilibrium for relative risk aversion above one. Stage 669 (`EISPlan`) solved consumption and
saving for any homogeneous certainty equivalent `M` with felicity `U ρ c = c^ρ / ρ`. This stage
connects them. It shows that time-additive expected CRRA utility over overlapping payoffs is
Stage 669's problem with `M` the CRRA certainty equivalent, so Stage 669's closed form is the CRRA
household's saving rule. It then states, with proofs, which log results fail.

**Setting.** States `s` with weights `π s > 0`. Issue `j` pays `R s j ≥ 0` per unit in state `s`
and costs `q j`. A household with resources `y > 0` consumes `c` now and holds units `z ≥ 0`, with
`c + Σ q z ≤ y`. Wealth in state `s` is `stateW R z s = Σ_j R s j z_j`, which is Stage 480's `W` at
spending `q z` (`stateW_eq_W`). Utility is `U ρ c + β Σ_s π_s U ρ (stateW R z s)` with
`ρ = 1 - γ` for relative risk aversion `γ > 0`, `γ ≠ 1`.

**Reduction to Stage 669.**

* `U_crraCE`: with `crraCE z = (Σ π (stateW R z)^ρ)^(1/ρ)`, `U ρ (crraCE z) = Σ π U ρ (stateW R z)`.
  Expected CRRA utility of next-period wealth is the felicity of its certainty equivalent.
* `crraCE_homog`: the certainty equivalent is homogeneous of degree one, as Stage 669 needs.
* `crra_plan_optimal`: if `m > 0` bounds the certainty equivalent per unit spent, consuming
  `c₀ = y / (1 + k)`, `k = (β m^ρ)^(1/(1 - ρ))`, gives at least the expected utility of every
  affordable plan with positive wealth in every state (Stage 669's `foc_solution` and
  `plan_optimal`). `crra_plan_attained`: with a portfolio `z*` that costs one and reaches `m`, the
  plan `(c₀, (y - c₀) z*)` is affordable and attains the bound (Stage 669's `attained`).
* `saving_closed`: saving is `y - c₀ = srate ρ β m · y` with `srate = k / (1 + k)`.

**Where the log results fail.**

* `srate_log`: at `ρ = 0` the formula gives the log rate `β / (1 + β)`, the same at every return.
* `srate_strictMono`, `srate_strictAnti`, `srate_injective`: for every `ρ ≠ 0` the saving rate
  depends on the return `m`. It rises with `m` when `0 < ρ < 1` (risk aversion below one) and falls
  with `m` when `ρ < 0` (risk aversion above one). So the log result that saving is a fixed share of
  resources, used throughout the log loops, holds for no other CRRA utility.
* `log_proportional`: with payoffs that do not overlap, the log rule spends `π_j S` on issue `j`
  whatever the prices (Stage 480's `kelly_optimal` with `diagonal_kelly`).
* `crra_diag_optimal`, `proportional_not_crra` (**NEGATIVE**): with two equal states, prices
  `(1, 4)`, savings `3` and risk aversion `2` (`ρ = -1`), the CRRA optimum spends `(1, 2)`, and
  the proportional rule `(3/2, 3/2)` is strictly worse. `crra_not_log`: under log utility the CRRA
  spending is strictly worse than the proportional rule. Spending on each issue depends on prices
  and risk aversion once utility is not log.

**Backfill.** `witness_1034` applies `saving_closed` and `srate_injective` by name at
`ρ = -1`, `β = 1/2`, `y = 3`, returns `m = 1` and `m = 2`. `negative_1034_drop_hρ0` drops
the named hypothesis `hρ0 : ρ ≠ 0` at `ρ = 0`: the saving rates coincide at the log rate.
Qualified `#print axioms` added for both; not compiled, no CI verdict in evidence. Label
aligned with the formal header (**PROVED**, portfolio comparison **NEGATIVE**); no mismatch,
no upgrade.

Status: **PROVED** for the claims above (the portfolio comparison is **NEGATIVE** for the
log rule beyond log).

## Not claimed

The bound `m` and the portfolio `z*` that attains it are taken as given
(their existence is Stage 660's). The equilibrium of the joint issue market with CRRA households
and overlap is Stage 504's for risk aversion above one; risk aversion below one with overlap, and
the saving fixed point of the loop for `ρ < 0` (Stage 696, open), are not settled here. HARA
utility is not covered.
