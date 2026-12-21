# Stage 1381: Debt-independent monetary equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Stage 1381
(Milestone 13): conditions under which monetary exchange,
liquidity and investment coordination work without
interest-bearing debt as the universal pricing primitive.
Three objects kept apart: unit of account (price level P),
settlement medium (real balances M/P, capacity, velocity),
financing (ownership share θ of state-contingent payoff,
priced by required ownership return ρ). No interest rate
appears anywhere. Landed base proves the contract side
(`InterestFreeImpl.debt_redundant`, `debt_adds_nothing`,
`budget_eq`: spanning ownership contracts replicate any
fixed claim, debt enlarges no budget set) and money held
in equilibrium (`EndogenousMoney.price_return`,
`young_balances`, `cons_id`); grep of `formal/` finds no
stage assembling all three objects clearing at once with
exact feasibility conditions. This stage does. Separate
draft only; integrated in v2.32, not compiled locally (no local
Lean toolchain/oleans), no compile claim. Neighbouring
stages prose-cited only, not imported.

## Model

`MonetaryEconomy`: `realOutput`, `transactionVolume` T,
`priceLevel` P, `moneySupply` M, `liquidityNeed` L,
`settlementEfficiency` A, `savingsPool` S,
`investmentNeed` I, `expectedPayoff` Π, `ownershipReturn`
ρ, `goodPayoff`, `badPayoff`, `goodProbability`,
`fixedClaim` (comparison object only). Clearing price
P* = M/L; real balances M/P; velocity PT/M; capacity
A·(M/P); fair share θ = (1+ρ)I/Π. `IsEquilibrium`:
price clears, share fair, I ≤ S, T ≤ A·L, θ < 1 — each
condition own line, no debt claim in any of them.

## Results

- `three_objects`: nominal spending = P·T; real balances
  = M/P; clearing price × L = M exactly; share invariant
  to price level and money supply. Three objects, three
  prices, none an interest rate.
- `money_market_clearing`: P* = M/L positive, unique price
  with real balances = L; excess below, shortfall above.
- `quantity_equation`: M·v = P·T at every price; at
  clearing v = T/L independent of nominal stock.
- `settlement_feasibility`: capacity covers T iff
  shortfall ≤ 0; at clearing iff T ≤ A·L (purely real,
  M and P cancel); capacity = A·L at clearing,
  proportional to A; price threshold A·M/T exact both ways.
- `ownership_finance_terms`: saver expected payoff
  (1+ρ)I paid as share of outcome; residual Π − (1+ρ)I;
  shares and expected payoffs sum to 1 and Π; θ < 1 with
  positive residual iff (1+ρ)I < Π; θ > 0 under positive
  I and ρ > −1.
- `state_contingent_payoffs`: expected payoff =
  p·good + (1−p)·bad; ownership + residual = state payoff
  each state, both nonnegative at genuine share; ownership
  payoff ≤ bad payoff; upside participation exactly
  θ·(good − bad). No default state.
- `investment_coordination`: fundability = I ≤ S ∧
  (1+ρ)I < Π exactly; fundable I < Π/(1+ρ); larger pool
  or payoff weakly expands fundability.
- `equilibrium_characterisation` (headline): equilibrium
  exists iff I ≤ S ∧ (1+ρ)I < Π ∧ T ≤ A·L; any
  equilibrium has P = M/L, θ = (1+ρ)I/Π; price and share
  unique. Exchange, liquidity, investment clear together
  with no interest-bearing claim in any condition.
- `comparative_statics`: doubling M doubles P*, clearing
  real balances still L; larger L lowers P* and clearing
  velocity; ρ + Δ raises θ by Δ·I/Π; larger Π lowers θ;
  I + Δ raises θ by (1+ρ)Δ/Π.
- `nominal_neutrality`: scaling M and P by κ > 0 leaves
  real balances, velocity, capacity, share unchanged;
  nominal spending scales by κ.
- `cited_debt_independence_legs_beside_headline`:
  `InterestFreeImpl.debt_redundant`/`debt_adds_nothing`/
  `budget_eq` (q/D/ω named, `Spans`/`pay`/`pcost`/
  `Abudget`/`ADbudget` qualified, Fintype J/S),
  `EndogenousMoney.price_return`/`young_balances`
  (M0/N0/G/μ/m named, `price`/`ret`/`Mstock`/`Npop`
  qualified), `cons_id` (G/μ/y/m named, `tr`/`ret`
  qualified), `CreditClosesGap.min_credit_suffices`/
  `less_credit_fails` (V0/γ/lam/C/B named,
  `NoArbitrageIssue.pstar`, `CashLimitedIssue.cashPrice`
  qualified), cited whole.

## NEGATIVE

- `nominal_indeterminacy_without_anchor_NEGATIVE`: every
  P > 0 has an M clearing at exactly P; two distinct
  prices clear with identical velocity/real conditions.
  Real equilibrium does not pin the unit of account; an
  anchor rule must be supplied from outside.
- `money_does_not_create_real_resources_NEGATIVE`:
  S < I ⇒ no M, P makes the project pool-funded or yields
  equilibrium, including after arbitrary nominal rescaling
  of the economy. Nominal expansion cannot relax a real
  savings constraint.
- `fixed_claim_defaults_NEGATIVE`: fixed claim above bad
  payoff ⇒ default gap > 0, residual after paying it
  negative, while ownership payoff ≤ bad payoff and
  residual ≥ 0 at any genuine share; fixed claim caps
  upside where θ·good exceeds it. Payoff-structure
  statement, not a claim ownership is always available.
- `ownership_finance_not_always_feasible_NEGATIVE`:
  (1+ρ)I ≥ Π ⇒ θ ≥ 1, retained share and expected
  residual ≤ 0, no equilibrium however money clears.
  Removing debt does not remove scarcity.

## Witness (concrete)

Output 200, T=100, P=2, M=60, L=30, A=4, S=50, I=40,
Π=60, ρ=1/4, good 90, bad 30, p=1/2, fixed claim 50.
P* = 2, real balances 30, nominal spending 200, velocity
10/3, capacity 120, shortfall −20, θ = 5/6, retained 1/6,
saver expected 50, residual 10, Π = ½·90 + ½·30,
state ownership payoffs 75/25, residuals 15/5, default
gaps 20 (bad) / −40 (good), equilibrium at (2, 5/6),
doubled M ⇒ P* = 4, real balances still 30, ρ + 1/4 ⇒
θ = 1. Headline positivity/feasibility hypotheses
discharged in the statement. `witness_concrete` exhibits
all (31 conjuncts).

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Output, volume T, price P | Clearing price M/L, uniqueness |
| Money supply M, need L | Real balances/velocity at clearing |
| Settlement efficiency A | Quantity equation; settlement threshold |
| Pool S, investment I | Fair share θ, retained residual |
| Payoffs Π/good/bad, p | State payoff split, no default state |
| Ownership return ρ | Exact fundability conditions/bounds |
| Fixed claim (comparison) | Equilibrium existence + uniqueness |
| Landed contract/money/credit legs | Comparative statics; neutrality; 4 NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `InterestFreeImplementation`, `EndogenousMoney`,
`CreditClosesGap` (landed, grep-verified in `formal/`),
cited as proved there. Not claimed / gaps: origins of L,
S, ρ (supplied, not solved from optimisation or landed
GE); heterogeneous agents/projects; endogenous inside
money/intermediary creation; nominal rigidities and
price dynamics; anchor rule and credibility; default/
resolution for fixed claims outside the architecture;
international settlement/FX; join to landed existence
beyond cited legs; any stability/efficiency/superiority
claim over credit-based systems, optimal supply/anchor/
return policy, or real-economy number. Neutrality and
indeterminacy are inside-model statements.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check.
Main risks: cited-bundle restatements matching sources
exactly (especially `debt_adds_nothing` set-builder with
`fun _ => b` and ∑ notation, Fintype instance binders in
`intro`, `pstar`/`cashPrice` qualification through
`CreditClosesGap`'s opens); `div_lt_iff₀`/`lt_div_iff₀`/
`le_div_iff₀`/`div_lt_div_iff₀` forms; structure-update
`show` steps in comparative statics/neutrality/
indeterminacy; `field_simp` on clearing/velocity
identities; witness `norm_num` over `IsEquilibrium`
unfolding to a conjunction. 34 declarations,
34 qualified `#print axioms`, count-matched (includes
`headline_witness`, `headline_NEGATIVE`).

Fix note. `headline_witness` applies `equilibrium_characterisation` and `money_market_clearing`. `headline_NEGATIVE` drops the savings condition. Status stays PARTIAL. OPEN: endogenous savings and investment need.
Composition OPEN: `cited_debt_independence_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (plain read, not compiled in this round): `headline_witness`/`headline_NEGATIVE` pair already present in formal; witness applies `equilibrium_characterisation` by name at `witnessEconomy`, NEGATIVE drops the named savings-pool condition `investmentNeed ≤ savingsPool` (pool `30` < need `40`, same witness model). No formal edit needed. Label remains PARTIAL, not upgraded.
