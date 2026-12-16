# Stage 1425 — AutonomousCapitalFinancing

# Autonomous capital financing (Stage 1425)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1425: finance
investment from actual retained production and ownership-based
savings. Stage 1422 derived where a budget goes and Stage 1423 what
replacement requires; this stage derives where the budget can come
from without assuming credit creation, and exactly how large the gap
is when retained production does not cover the plan.

The restricted layer is one period's funds accounting. Output `Y`
must cover operating costs `C` (energy, maintenance, materials),
distributions `D` to owners and investment `I`, leaving a residual.
Self-financing is the residual being non-negative. Ownership-based
savings enter as a supplied saved fraction `s` of distributions
returning as investment funds, so total investable funds are
retained production plus returned savings. New ownership units can
also be issued at a supplied unit value; Stage 1067's arithmetic
that units issued at a stated value recover exactly the amount
raised is used, and the dilution of existing holders is derived.
Interest-bearing debt is not in this layer: the programme's
interest-free constraint means a financing gap must be closed by
retention, saving, issuance or a smaller plan, and the gap is
quantified rather than assumed away.

**Results.**

* `funds_identity`: output is exactly costs plus distributions plus
  investment plus residual; the accounting has no leak.
* `self_financing_iff`: the plan is self-financed exactly when
  investment is at most retained production after costs and
  distributions.
* `investable_funds`: with saved fraction `s` of distributions
  returning, investable funds are `Y - C - (1 - s) * D`, and the
  feasible investment bound rises with `s`
  (`investable_mono_saving`).
* `gap_eq`: the external financing gap of an infeasible plan is
  exactly `I + C + D - Y`, positive exactly when the plan is not
  self-financed.
* `issuance_recovers`: units issued at unit value `v` to raise `I`
  recover exactly `I` (Stage 1067), and existing holders' share
  after issuance is `x / (x + n)`, strictly below one when new units
  are positive (`issuance_dilutes`).
* `no_self_financing_at_a_loss` (NEGATIVE): if output does not cover
  operating costs, no plan with positive investment and
  non-negative distributions is self-financed. Retained production
  cannot finance what production did not retain.
* `distributions_crowd_out_investment` (NEGATIVE, against having
  both in full): at fixed output and costs, every extra unit of
  distribution reduces maximum self-financed investment by exactly
  one unit. Distribution and reproduction compete for the same
  surplus in this accounting.
* `witness_nonvacuous`: stated numbers at which the plan is exactly
  self-financed, and a stated infeasible plan with gap `15`.

**Built on.** Stage 1067 (`FinancingClaims.units_value`,
`nav_total`, `par_trilemma` -- issuance at a stated value, payment
at net asset value, and the par-claims boundary). Stage 1423 in
prose: replacement investment is part of the `I` that must be
financed. Stage 1424 in prose: energy cost is part of `C`.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| output `Y`, operating costs `C` | residual and the funds identity |
| distributions `D`, planned investment `I` | self-financing condition |
| saved fraction `s` of distributions | investable funds and their bound |
| unit value `v`, existing units `x` | units to issue, recovery, dilution |
| interest-free constraint | exact external gap when infeasible |

**Status: PARTIAL.** One period's financing accounting is proved as
stated. Output, costs and distributions are supplied, not derived
from production and ownership (Milestones 23--25); saving behaviour
is a supplied fraction; there is no intertemporal budget, no risk
and no settlement failure.

**Not claimed.** That retained production in any real system covers
replacement, that owners save at rate `s`, or that issuance at value
`v` would be subscribed.
