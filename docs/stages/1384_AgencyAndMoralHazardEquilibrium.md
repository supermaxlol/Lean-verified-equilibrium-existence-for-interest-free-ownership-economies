# Stage 1384: Agency and moral hazard equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 14
(1382–1386): strategic behaviour, incentive
compatibility, hidden actions and information asymmetry
in ownership-based finance. Landed base prices
profit-sharing dilution (`MoralHazard.ps_ic_iff`,
`MoralHazard.ps_gap_strict`), pledgeable income and rent
under limited liability (`MoralHazardLL.tt_ic_iff`,
`MoralHazardLL.tt_min_rent`,
`MoralHazardLL.pledgeable_bound`), continuous manager
effort under a share (`EffortContract.effort_optimal`,
`EffortContract.manager_gets`,
`EffortContract.owner_payoff_le`,
`EffortContract.first_best_gap`) and audit deterrence
(`ArbiterIncentives.honest_iff`,
`ArbiterIncentives.minAudit_deters`,
`ArbiterIncentives.stake_audit_tradeoff`) — all
grep-verified in `formal/`, cited whole with named
arguments for section-implicit parameters in
`cited_agency_legs_beside_headline`. No landed stage states the
principal–agent problem as one object; this stage builds
it. stage integrated in v2.32 only; integrated in v2.32, no repo edits
or commits. Neighbouring Milestone 14 stages
prose-cited only, not imported.

## Model

`AgencyProblem`: low/high outputs X_L, X_H; success
probabilities p_H (effort) and p_L (shirking), effort
hidden, output observed; effort cost κ; outside option
u₀; fixed wage w; agent ownership share σ; success
bonus B; audit probability q; audit penalty S for
detected shirking; unit audit cost. Expected output
E(p) = X_L + p(X_H − X_L); output gain
ΔE = (p_H − p_L)(X_H − X_L). Agent utility: high effort
w + σE_H + p_H·B − κ; shirking w + σE_L + p_L·B − qS.
Principal profit (effort induced):
(1 − σ)E_H − w − p_H·B − q·(unit cost). Both parties
risk neutral, encoded in expected-payoff utilities.
Restricted contract class: linear share + success bonus
+ audit penalty, wage free.

## Results

- `expected_output_and_gain`: E_H, E_L written out;
  E_H − E_L = ΔE = (p_H − p_L)(X_H − X_L) > 0 when
  effort shifts probability to the high output.
- `ic_characterisation`: IC ⟺ κ ≤ σΔE + (p_H − p_L)B +
  qS ⟺ net incentive gain ≥ 0 ⟺ σ ≥ threshold share
  (κ − (p_H − p_L)B − qS)/ΔE (ΔE > 0). Wage cancels:
  it buys participation, never effort.
- `pc_and_rent`: PC ⟺ rent ≥ 0, rent written out;
  wage +δ raises rent and both utilities by δ, incentive
  gain unchanged.
- `budget_balance_and_surplus`: principal profit +
  agent utility = first best (E_H − κ) − monitoring, at
  any σ, w. Transfers cancel; effort and monitoring
  are the real costs.
- `threshold_comparative_statics`: threshold share
  rises in κ; falls in B, q, S and (net cost ≥ 0) in
  ΔE. Bonus and monitoring substitute for ownership.
- `optimal_share_restricted`: σ ≥ threshold ⟹ IC,
  σ < threshold ⟹ not IC, principal profit falls in σ,
  so the threshold share is the principal's best
  IC share in the restricted class — least share that
  buys effort.
- `monitoring_substitutes_share`: IC ⟺ q ≥ min audit
  (κ − σΔE − (p_H − p_L)B)/S ⟺ B ≥ min bonus
  (κ − σΔE − qS)/(p_H − p_L). Each instrument has a
  least deterring level given the others.
- `ownership_share_incentive`: share contribution σΔE
  rises in σ; σ = 0 contributes nothing; σ = 1
  internalises the whole ΔE and leaves the principal
  no output share. Full incentives via ownership cost
  the residual.
- `limited_liability_and_rent`: w, σ ≥ 0 ⟹ state
  payoff ≥ 0. Bonus-only under LL: B ≥ κ/(p_H − p_L)
  and agent utility ≥ κ·p_L/(p_H − p_L), strictly
  positive when κ, p_L > 0 — the rent LL forces.
- `equilibrium_existence_restricted`: ΔE > 0 and
  threshold ≤ 1 ⟹ ∃ σ ∈ [0, 1], w ≥ 0 with IC, PC and
  budget balance (σ = threshold clipped at 0, w least
  non-negative PC wage); profit = first best − u₀ −
  rent − monitoring.
- `agency_cost_gap`: agency cost (first best − u₀ −
  profit) = rent + monitoring exactly; ≥ 0 under PC;
  > 0, with profit strictly below first-best
  extraction, whenever rent or monitoring is positive.
- `agency_moral_hazard_equilibrium` (headline): IC as
  threshold condition, budget balance, agency-cost
  decomposition, restricted-class existence.

## NEGATIVE

- `fixed_wage_NEGATIVE`: σ = 0, B = 0, qS = 0, κ > 0
  ⟹ not IC at any wage; shirking beats effort by
  exactly κ. Pay moving with neither output nor
  detection cannot buy unobserved effort.
- `capped_share_NEGATIVE`: share cap strictly below
  threshold ⟹ no admissible σ is IC at any wage.
  Governance cap below threshold makes high effort
  unimplementable in this class.
- `budget_impossibility_NEGATIVE`: u₀ + R > first best
  − monitoring ⟹ no (σ, w) meets PC and profit ≥ R,
  with or without IC. First best net of monitoring is
  a hard budget ceiling.

## Witness (concrete)

X_L = 20, X_H = 120, p_H = 3/5, p_L = 1/5, κ = 8,
u₀ = 4, w = 6, σ = 1/10, B = 5, q = 1/10, S = 20,
unit audit cost 30. Spread 100, E_H = 80, E_L = 40,
ΔE = 40, incentive terms 4 + 2 + 2 = 8 = κ, utility
9 under either effort, rent 5, principal profit 60,
first best 72, monitoring 3, agency cost 8 = 5 + 3,
threshold share 1/10 = σ, pure threshold 1/5, min
bonus 5 = B, min audit 1/10 = q, state payoffs 8 and
18, bonus-only rent bound 8·(1/5)/(2/5) = 4 attained
at B = 20. Every constraint binds at once; headline
hypotheses (ΔE > 0, threshold ≤ 1, PC, monitoring ≥ 0)
discharged in statement. 37 conjuncts in
`witness_concrete`.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Outputs X_L, X_H; probabilities p_H, p_L | Expected outputs, output gain ΔE |
| Effort cost κ; outside option u₀ | IC characterisation, threshold share |
| Wage w, share σ, bonus B | PC/rent arithmetic, budget balance |
| Audit q, penalty S, unit cost | Comparative statics, least B and q |
| Restricted class (share+bonus+audit) | Optimal (threshold) share in class |
| Risk neutrality (expected utilities) | LL rent bound, existence, agency cost |
| Landed dilution/rent/effort/audit legs | Three NEGATIVEs, headline package |

## Built on / not claimed / honest gaps

Built on `MoralHazard`, `MoralHazardLL`,
`EffortContract`, `ArbiterIncentives` (landed,
grep-verified), cited as proved there. Not claimed /
gaps: threshold share optimal only in the restricted
class with w, B, audit fixed — no global contract
optimality, fairness or preference; existence is
restricted-class, not market equilibrium with competing
principals; audit detection at probability q assumed,
nothing on audit accuracy in practice; binary effort
and two outputs only — continuous effort lives in
landed `EffortContract`, not joined into this object;
no risk aversion / insurance–incentive tradeoff, many
agents / team production, repeated interaction /
reputation, adverse selection, agent–auditor collusion,
competition for agents; no join to landed GE; no
real-economy numbers.

CI risk: stage integrated, integrated in v2.32, not compiled
locally (no Lean toolchain / landed oleans in this
workspace); integration build + axiom harvest are the
first full compiler check. Main risks:
`unfold ... at *` and linarith ring-normalisation in
`ic_characterisation` / `monitoring_substitutes_share`;
implicit σ, w inference in `optimal_share_restricted`
and `capped_share_NEGATIVE`; `rfl` definitional
unfoldings in `pc_and_rent` / `expected_output_and_gain`
/ `monitoring_substitutes_share`; `div_le_div_iff₀`
form in `threshold_comparative_statics`; cited
restatements matching sources exactly (especially
`EffortContract.first_best_gap`'s bound variable and
`MoralHazard.ps_ic_iff`'s share function); `norm_num`
over the witness definitions; import weight of
`EffortContract`. Audit: 49 declarations,
49 qualified `#print axioms` (includes `headline_witness`,
`headline_NEGATIVE`), fields one per line,
clean token audit (no sorry/admit, no lambda variable,
no tool mentions).

Fix note. `headline_witness` applies `agency_moral_hazard_equilibrium` at the witness problem. `headline_NEGATIVE` drops the threshold hypothesis. Status stays PARTIAL. OPEN: competing principals.
Composition OPEN: `cited_agency_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (plain read, not compiled in this round): `headline_witness`/`headline_NEGATIVE` pair already present in formal; witness applies `agency_moral_hazard_equilibrium` by name at `witnessProblem`, NEGATIVE drops the named threshold hypothesis `thresholdShare ≤ 1` (effort cost `100`, same witness model, incentive compatibility fails). No formal edit needed. Label remains PARTIAL, not upgraded.
