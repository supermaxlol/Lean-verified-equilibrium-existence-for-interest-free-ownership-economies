# Stage 1106: HouseholdSaving (saving from household choice at the stationary state)

File: [`formal/HouseholdSaving.lean`](../../formal/HouseholdSaving.lean) (7 audited declarations; imports `IntegratedStationary`). Not compiled in this backfill round; no CI verdict in evidence. Witness and NEGATIVE already present, so no formal change in this round.

Status: **PROVED** retained and flagged as a label mismatch: the formal header carries no explicit status label, so this note label is unmatched in the header and is not upgraded. Stationary state only. Transition saving and household shares remain restricted.

**Results.**

* `rent_capital`, `stationary_rent`: rent times capital is `α` times output, so at a stationary state `r = α δ / s`.
* `saving_pinned`: households' Euler equation holds with constant holdings, `β (1 - δ + r) = 1`, exactly when `s = s* = α β δ / (1 - β (1 - δ))`. Household choice pins down the saving share.
* `constant_plan_optimal`: when `β R = 1`, each household's constant plan (keep holdings, consume the net return plus wages, work `lopt` hours) is optimal among all no-borrowing plans with the same start (Stage 1011's sufficiency theorem at the stationary prices).
* `aggregate_consumption`: net returns plus wages add up to `(1 - s)` times output.
* `saving_pinned_witness`: non-vacuity. One type, mass `1`, income `0`, leisure weight `1`, saving fraction `1`. Numbers `A = 1`, `α = δ = β = 1 / 2`, `s = 1 / 6`, `λ = 0`. Stage 1015 gives a stationary state. Its rent is `r = 3 / 2` by `stationary_rent`. The Euler equation `(1 / 2) * (1 - 1 / 2 + r) = 1` holds, and `saving_pinned` gives the stated equivalence with `s = sstar (1 / 2) (1 / 2) (1 / 2)`.

* `euler_without_stationary_NEGATIVE` (NEGATIVE): without a stationary state, the Euler equation can hold at a saving share other than `s*`.

**Built on.** Stage 1011 (`HouseholdPlan.optimal`, `lopt_intra`), Stage 1015 (`IsStationary`), Stage 1003 (`lopt_mem`), Stage 1005 (`euler`).


## Not claimed

Saving along the transition: the fixed point that makes saving optimal at every date of a non-stationary path is OPEN. The fractions `κ_i` are not pinned: with `β R = 1` every constant holding is optimal, so any stationary split is consistent with choice.

Update (Stage 1117): for owners who live on returns, saving along the transition is now derived at every date: `s_t = α β - (1 - β)(1 - δ) K_t / Y_t`, which equals `s*` exactly at the stationary capital-output ratio. A constant share is not the owners' choice off the stationary state when `δ < 1`. Workers' saving along the transition stays OPEN.

Update (Stage 1122): the fractions `κ_i` are pinned for owners who live on returns: they are the discount factors `β_i`, up to scale (`OwnerWeights.kappa_pinned`). With `λ = 1`, interior shares are stationary only when patience is equal. Workers and grant receivers stay OPEN.

Update (Stage 1131): Stage 1131 (EndogenousStationaryGE) shows that the saving share `α β` chosen by log households at full depreciation is `sstar α β 1`, so the stationary state of this family has chosen saving rather than given saving.
