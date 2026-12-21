# Stage 1117: OwnerSavingPath (saving chosen by owners along the transition)

File: [`formal/OwnerSavingPath.lean`](../../formal/OwnerSavingPath.lean) (7 audited declarations; imports `HouseholdSaving`, `OwnerTransition`). Backfill edit not compiled; no CI verdict in evidence for this edit.

Status: **PARTIAL**. Owner saving path restrictions remain. Stage 1124 bounds competing no borrowing plans. Feasibility of that rule is separate.

**Results.**

* `Ko`, `Ko_pos`: the owner path `K_{t+1} = β (1 - δ + r_t) K_t` stays positive from every `K_0 > 0`, with labour set by households' hours at every date.
* `owner_wealth`, `owner_cons`, `owner_plan_optimal_at_generated_returns`: along it the owners' wealth and consumption are the Stage 1116 rule for the return path the economy produces, so no plan of the owners beats it. Saving is a perfect-foresight choice at every date, not only at the stationary state.
* `saving_share`: the implied saving share is `s_t = α β - (1 - β)(1 - δ) K_t / Y_t`.
* `full_depreciation`: with `δ = 1` it is `α β` at every date.
* `share_eq_sstar_iff`: with `δ < 1`, `s_t = s*` exactly at the stationary capital-output ratio `s* / δ`.
* `rule_iff`, `constant_share_negative`: a constant saving share agrees with the owners' rule at two dates only if the capital-output ratio is the same at both. Off the stationary state, Stage 1021's constant share is not the owners' choice when `δ < 1` (NEGATIVE).

* `rule_iff_witness`: non-vacuity. `rule_iff` applied by name at `α = β = δ = 1 / 2`, `K = 2`, `Y = 4`, `r = 1`, `s = 1 / 8`.
* `rule_iff_rent_identity_NEGATIVE` (NEGATIVE): same model with `r = 0`, dropping the named hypothesis `hrK : r * K = α * Y`; `0 < Y` still holds, the share formula still gives `s = 1 / 8`, but the accumulation equation and hence the `rule_iff` equivalence fail.

**Built on.** Stage 1116 (`Plan`, `polW`, `polC`, `policy_optimal`), Stage 1106 (`rent_capital`), Stage 1009 (`sstar`), Stage 1005 (`output`, `rent`, `prices_pos`), Stage 1007 (`Leq`, `Leq_spec`).


## Not claimed

Workers' saving: workers consume their pay here. Stage 1014's share and issuance mechanics along this path (investment can be negative when capital starts high). Convergence of the owner path for `δ < 1`. Linking the incomes `m_i` to the owners' dividends along the path.

Update (Stage 1124): workers' saving is now derived for any given path of wages and returns: the rule `c = (1 - β)(a + H)` is optimal when borrowing against wages is allowed, and also under no borrowing whenever it never carries a negative amount (`WorkerSaving`). Feeding it back into capital is OPEN.

## Batch F hollow audit

PARTIAL. Owner optimality is substantive along the generated return path. Non-labour incomes and the return path construction remain supplied or conditional. Joint feeding into issuance, investment, ownership and clearing is OPEN.
