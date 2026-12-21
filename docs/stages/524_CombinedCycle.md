# Stage 524: CombinedCycle

Status: PROVED

File: [`formal/CombinedCycle.lean`](../../formal/CombinedCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 17 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The full cycle of stage 507 with any constant relative risk aversion, votes cast with the
voters' own risk aversion, and honest claims.

Household `h` has relative risk aversion `1 + δ_h`, `δ_h > −1`. The events are those of stage 507. Portfolios are the
stage-516 equilibrium; both votes use the utility `ut δ_h` of the same risk aversion instead of the logarithm; and
members file claims on the claims pool, which are audited.

(i) `ut_concave`, `ut_mono`, `cundef_exists`: the utility is concave and increasing, so undefeated choices exist.
(ii) `settled_sum`, `final_sum`, `accounts`: the pools and the resource accounts balance for every tilt, every pooling
     rate and every filing, honest or not.
(iii) `xvotes_undefeated`: both votes of the period end at undefeated choices.
(iv) `xstep_exists`, `xstep_pos`, `xstep_unique`, `xpath_exists_unique`: exactly one path.
(v) `xaccounts`, `xtotal_step`: accounts against output, and a bound on total savings.
(vi) `xsaving_optimal`: consumption, saving and portfolio are jointly optimal at next period's prices.
(vii) `exaggerate_final`, `xhonest`: exaggerating by `d` raises resources after both pools by at most `d`, whatever
      the others file, so with audit probability `α` and penalty `F` per unit, `1 ≤ α F`, honesty is best at any
      risk aversion.

Limits: those of stage 507 other than log utility. The control votes and the income pool are not foreseen when
households buy; stages 510 and 514 treat foresight under common beliefs and do not extend to the different
beliefs and risk aversions used here. Filing takes the pooling rate as given. Votes and filing use expected
utility of resources. Penalties are paid out of equilibrium only.

Witness/NEGATIVE (fix pass): `cundef_exists_witness` (one household/state, `δ = 0`, `π = 1`, `y = 1`, `y' = 2`,
`w = 1`) applies `cundef_exists` by name with `hδ`, `hπ`, `hy`, `hy'`, `hw` all checked;
`cundef_exists_hw_drop_NEGATIVE` drops `hw` at `w = -1` in the same model (other hypotheses retained) — at rival
`x = m` the undefeated inequality reads `-1 ≤ -2`, so no undefeated choice exists. Axiom audits for both added
(15 → 17). Limit: this is the vote-existence leg (i) at the log case `δ = 0` only; the `Setup` cycle,
`xpath_exists_unique` and `xhonest` are not instantiated concretely here; label unchanged.
