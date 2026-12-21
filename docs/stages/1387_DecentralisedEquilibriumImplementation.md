# Stage 1387: Decentralised equilibrium implementation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 15
(1387–1391), opener: conditions under which decentralised
decisions implement the intended equilibrium. Landed base:
planner optimum decentralised at generated prices, log
utility (`RamseyDecentral.planner_is_equilibrium`,
`equilibrium_is_planner`, Stage 1002) and any concave
utility with Euler supergradients/transversality
(`ConcaveDecentral.planner_is_equilibrium`,
`equilibrium_is_planner`, Stage 1119); markets/transfers/
welfare restated (`DecentralWelfare`, Stage 1026);
spanning interest-free contracts implement Arrow–Debreu
equilibria (`InterestFreeImpl.budget_eq`, `implement`,
Stage 320); complete-markets log equilibrium is pure
ownership (`EquityImplementsAD.shares_sum`,
`equity_equilibrium`, Stage 266) — the last two modules
grep-verified in `formal/`, cited whole in
`cited_implementation_legs_beside_headline`; Stages 1002/1119/1026
prose-cited only. stage integrated in v2.32 only; integrated in v2.32,
Neighbouring stages 1388–1391
prose-cited only, not imported.

## Model

`ImplementationEconomy`: benefit intercept b, curvature
a, marginal cost c, externality e, faced price p, agent
count n, resource Y, endowment income, outside option,
transaction wedge τ, perception error ε. Identical agents
choose common quantity x maximising bx − (a/2)x² − px;
intended allocation maximises (b+e)x − (a/2)x² − cx.
Best response (b−p)/a; target (b+e−c)/a; Pigouvian price
c−e. Symmetric interior class.

## Results

- `best_response_characterisation`: payoff = optimum value
  − (a/2)(x−x*)²; unique maximiser; FOC b−ax−p=0 exactly
  there; optimum payoff (b−p)²/(2a).
- `social_optimum_characterisation`: surplus = maximum
  − (a/2)(x−x^S)²; unique maximiser; FOC b+e−ax−c=0
  exactly there; maximum (b+e−c)²/(2a).
- `price_alignment_iff_and_gap`: best response = target
  iff p = c−e; gap exactly (c−e−p)/a; below Pigouvian
  over-provision, above under-provision; p=c with e>0
  under-provides by e/a, e<0 over-provides.
- `welfare_loss_of_misalignment`: surplus loss exactly
  (a/2)·gap² = (c−e−p)²/(2a); non-negative; zero iff
  p Pigouvian; strictly positive otherwise. Quadratic.
- `implementation_conditions`: Implements (on target,
  aggregate clears Y, target ≥ 0, payment ≤ endowment,
  participation) iff p Pigouvian plus the four non-price
  conditions. Each necessary, jointly sufficient.
- `implementing_price_exists_unique`: exactly one posted
  price aligns choice with target — Pigouvian; any other
  misses by exact gap; allocation strictly falls in price.
- `clearing_price_compatibility`: best responses clear Y
  iff price = b−aY/n; that equals Pigouvian iff
  Y = n·target; clearing price falls as Y grows.
- `budget_participation_and_rebate`: affordability iff
  slack ≥ 0; lump-sum rebate of payment leaves net zero
  (budget unbound); participation iff outside option
  ≤ (b−p)²/(2a), falling in p while response positive.
- `frictions_and_compensating_price`: wedge+error shift
  choice by −(τ+ε)/a; posting Pigouvian −(τ+ε) restores
  target exactly; |gap| ≤ (|price gap|+|τ|+|ε|)/a.
- `decentralised_equilibrium_implementation` (headline):
  unique response/target, alignment iff Pigouvian with
  exact gap, quadratic loss, five-condition equivalence,
  unique implementing price, clearing compatibility,
  friction compensation condition.

## NEGATIVE

- `uncorrected_externality_NEGATIVE`: ¬∀-economy
  implementation — p=c, e=2: response 3 < target 4, loss
  exactly 1; e=−2: response 3 > target 2, loss > 0.
- `price_alone_not_enough_NEGATIVE`: scarce economy posts
  exactly Pigouvian price, response on target (4), yet
  aggregate 20 ≠ resource 10, payment 8 > endowment 4,
  payoff 16 < outside option 20; ¬Implements.
- `frictions_break_implementation_NEGATIVE`: Pigouvian
  posted price with τ=1, ε=1/2: chosen 13/4 < target 4,
  gap −3/4; compensating price 1/2. Right posted price
  is not the effective price.

## Witness (concrete)

b=10, a=2, c=4, e=2, p=2, n=5, Y=20, endowment 10,
outside 10, τ=ε=0: response = target = 4, Pigouvian 2,
aggregate 20 clears, payment 8 ≤ 10, payoff = surplus
= 16, loss 0, clearing price 2, Implements holds.
Uncorrected p=4: response 3, gap −1, surplus 15, loss 1,
payoff 9. e=−2, p=4: target 2, response 3, gap 1.
Scarce: aligned but Y=10, endowment 4, outside 20.
Friction: τ=1, ε=1/2, chosen 13/4, gap −3/4.
31 conjuncts, headline hypotheses discharged in statement.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Benefit b, curvature a, cost c | Unique best response and target |
| Externality e, price p | Alignment iff p=c−e, exact gap |
| Agent count n, resource Y | Clearing price, compatibility |
| Endowment, outside option | Budget/participation thresholds |
| Wedge τ, perception error ε | Friction gap, compensating price |
| Landed spanning/ownership legs | Quadratic loss, three NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `InterestFreeImplementation`,
`EquityImplementsAD` (landed, grep-verified), cited as
proved there. Not claimed / gaps: Pigouvian price is an
accounting condition, not a claim any institution sets or
finds it; implementation is allocation equality, not
fairness/legitimacy/accountability; surplus is the
supplied quadratic, not risk-averse or
distribution-weighted welfare; rebate neutrality is
budget arithmetic, not feasibility/incentive-compatibility;
heterogeneous agents and target distribution; corners/
binding non-negativity; many goods and relative prices
(1388); private information/strategic reporting (1389);
coalitions/entry (1390); planner-equivalence boundary
(1391); price-adjustment dynamics; endogenous externality;
join to Stages 1002/1119/1026 decentralisation; no
real-economy numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain was available, so no compile claim — integration
build + axiom harvest are the integrated library build check.
Main risks: `field_simp`+`ring` quadratic/division
identities (payoff/surplus completions, gap and loss
formulas); `clearing_price_compatibility` cross-multiplied
equalities closed by `nlinarith` after `field_simp`;
`norm_num` witness/NEGATIVE instances (31 conjuncts,
structure projections, `¬Implements` unfolding);
`simpa` div-zero extractions; cited restatements matching
sources exactly (`InterestFreeImpl.implement` implicit
types, `equity_equilibrium` instance argument); import
weight is light (both cited modules import Mathlib only).
Audit: 1073 lines, 31 declarations, 31 qualified
`#print axioms` (names match in order), structure fields
one per line, clean token audit (no sorry/admit, no
lambda variable, no tool mentions).

Fix note. `headline_witness` applies `decentralised_equilibrium_implementation` and proves implementation at the witness economy. `headline_NEGATIVE` drops the Pigouvian price. Status stays PARTIAL. OPEN: decentralised price formation.
Composition OPEN: `cited_implementation_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1385–1389 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change and no separate `Witness1387` module: `headline_witness`
applies `decentralised_equilibrium_implementation` by name at
`witnessEconomy` and proves `Implements witnessEconomy`.
Flag: `headline_NEGATIVE` does not drop a headline binder —
the headline's only hypotheses are `ha : 0 < m.curvature` and
`hn : 0 < m.agentCount`; it drops the Pigouvian-price leg of
the implementation conditions on the same model
(`{ witnessEconomy with price := 4 }`, Pigouvian price 2),
where `Implements` fails. That is the load-bearing named
condition, recorded here rather than relabelled.
`witness_concrete` has 31 conjuncts (stale count 32 corrected
above). Count checked against formal: 1073 lines, 31
declarations, 31 qualified `#print axioms` lines, names
matching in order (stale audit count 29/29 corrected above).
Label remains PARTIAL in formal and note (decentralised price
formation and the cited-legs composition OPEN, as above); not
upgraded. Not compiled in this round — note-only alignment;
CI is the verdict.
