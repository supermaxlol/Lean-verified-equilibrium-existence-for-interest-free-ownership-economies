# Stage 1382: State-contingent ownership contracts

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 14
(1382–1386): a general family of claims linked to
productive outcomes, revenues, assets and risks. Landed
base shares output by fixed fractions exhausting it
(`ContingentOwnership.shares_feasible`), settles claims
against a pool (`FinancingClaims.par_trilemma`,
`FinancingClaims.nav_total`), and bounds default-free
revenue contracts state by state
(`RiskSharingContracts.no_unbacked_safe_payoff_above_min`,
`RiskSharingContracts.reserve_floor_capacity_boundary`) —
all grep-verified in `formal/`, cited whole with named
arguments in `cited_contract_legs_beside_headline`. No landed stage states
the family as one object; this stage builds it. Separate
draft only; integrated in v2.32.
Neighbouring Milestone 14 stages prose-cited only, not
imported.

## Model

`OwnershipContract`: low/high revenues, low-state
probability p, capital K, ownership share σ, revenue
share ρ, profit share τ, operating cost C, fixed claim /
floor F, cap, funded reserve R, blend weight α, low/high
asset values. Payoffs are functions of realised revenue
(or asset value): ownership σx, residual x−σx, revenue
ρx, profit τ·max(x−C,0), asset σa, fixed min(F,x),
floored min(max(σx,F),x+R), capped min(σx,cap), blended
α·σx+(1−α)·min(F,x).

## Results

- `ownership_feasibility`: σ∈[0,1], x≥0 ⇒ payoff in
  [0,x], residual (1−σ)x ≥ 0, exhausting revenue.
- `ownership_monotonicity_and_scaling`: rises with revenue
  and share, homogeneous in project scale, syndicated
  shares add, feasible iff sum ≤ 1.
- `expected_payoff_and_break_even`: E[X] between state
  revenues; expected payoff σE[X], residual (1−σ)E[X];
  break-even share K/E[X] returns K in expectation,
  above/below it strictly more/less.
- `risk_split`: investor spread σ(X_H−X_L), entrepreneur
  (1−σ)(X_H−X_L); interior σ ⇒ both positive, each below
  the whole spread. Risk divided as revenue is.
- `revenue_profit_asset_family`: ρx, = ownership at ρ=σ;
  profit share 0 at/below cost, τ(x−C) above, ≤ τx and
  ≤ x; asset share σa rising in a.
- `fixed_versus_ownership`: fixed payoff ≤ claim and
  revenue, short exactly below F, full at/above F;
  ownership crosses F exactly at x=F/σ.
- `floored_and_capped`: floored ≤ x+R, ≥ σx, reaches F
  when F≤x+R, draws ≤ R beyond revenue; capped ≤ σx and
  cap, equals whichever binds, residual at least uncapped.
- `blended_contract`: blend in [0,x], stated mixture,
  endpoints recover pure ownership / pure fixed.
- `state_contingent_ownership_contracts` (headline):
  feasibility/exhaustion both states, expectation +
  break-even identity, proportional spreads, floored
  bound and covered floor, no unbacked guarantee.

## NEGATIVE

- `guaranteed_return_NEGATIVE`: payoff ≤ revenue cannot
  guarantee F > X_L; low-state shortfall > 0.
- `fixed_claim_NEGATIVE`: below F pays x not F, shortfall
  > 0; above F pays identically at every revenue —
  investor takes no upside, entrepreneur bears all
  marginal revenue. Fixed claim is state-contingent anyway.
- `ownership_no_principal_guarantee_NEGATIVE`: expected
  payoff = K with genuine state spread ⇒ low payoff < K <
  high payoff. Break-even in expectation ≠ principal
  protection.
- `overissuance_and_labels_NEGATIVE`: σ>1 pays > revenue,
  residual < 0; shares summing >1 claim > revenue; profit
  share pays 0 at positive revenue ≤ cost while revenue
  share pays > 0 — base, not label, decides payoff.

## Witness (concrete)

X_L=60, X_H=180, p=1/3, K=35, σ=1/4, ρ=1/5, τ=1/2,
C=100, F=80, cap=40, R=30, α=1/2, assets 80/200.
E[X]=140, break-even 1/4=σ, ownership 15/45, residuals
45/135, expected payoff 35=K, expected residual 105,
spreads 30/90 of 120, revenue 12/36, profit 0/40, fixed
60 (short 20)/80, floored 80/80, capped 15/40, blended
75/2 and 125/2, asset 20/50, crossing at 320 (=80),
400→100, syndication 1/8+1/8 on 60 = 15, over-issuance
(3/4+1/2)·60=75>60, low payoff 15<K=35<45 high.
41 conjuncts, headline hypotheses discharged in statement.
`witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| State revenues X_L, X_H, probability p | Feasibility/exhaustion per state |
| Capital K | Break-even share K/E[X], strict comparisons |
| Shares σ, ρ, τ; cost C | Proportional risk split |
| Fixed claim/floor F, cap, reserve R | Fixed-vs-ownership crossing F/σ |
| Blend weight α; asset values | Floor/cap/blend bounds; four NEGATIVEs |
| Landed sharing/pool/default-free legs | Headline package |

## Built on / not claimed / honest gaps

Built on `ContingentOwnership`, `FinancingClaims`,
`RiskSharingContracts` (landed, grep-verified), cited as
proved there. Not claimed / gaps: no member claimed
optimal, fair or preferable (preferences, information,
alternatives unmodelled); no market clearing or share
pricing; break-even is an expectation identity, not a
price; many states/projects, correlated revenues;
screening/monitoring of reported revenue (1383), effort
and moral hazard (1384), intermediation/pooling (1385),
competition for savings (1386); default/resolution beyond
capped fixed payoff; join to landed GE; no real-economy
numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check. A
local Mathlib-only stripped-copy check (landed imports
have no local oleans, cited theorem removed for that
check only) timed out at 600s in Mathlib loading with no
verdict and no errors emitted — no compile claim. Main
risks: `norm_num` over min/max in `witness_concrete`;
`nlinarith` in the principal-guarantee NEGATIVE and
expected-revenue bounds; `simp` endpoints in
`blended_contract`; cited restatements matching
sources exactly (especially
`reserve_floor_capacity_boundary`'s let-bound conclusion
restated in beta-reduced form, and `IsDefaultFree`
qualification); import weight of `RiskSharingContracts`.
Audit: 34 declarations, 34 qualified
`#print axioms` (includes `headline_witness`,
`headline_NEGATIVE`), fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `state_contingent_ownership_contracts` at the witness contract. `headline_NEGATIVE` drops positive ownership share. Status stays PARTIAL. OPEN: contract choice under asymmetric information.
Composition OPEN: `cited_contract_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (plain read, not compiled in this round): `headline_witness`/`headline_NEGATIVE` pair already present in formal; witness applies `state_contingent_ownership_contracts` by name at `witnessContract`, NEGATIVE drops the named hypothesis `0 < ownershipShare` (share `-1 / 4`, same witness model). No formal edit needed. Label remains PARTIAL, not upgraded.
