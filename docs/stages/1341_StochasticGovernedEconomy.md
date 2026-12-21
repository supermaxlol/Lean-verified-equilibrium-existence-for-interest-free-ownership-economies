# Stage 1341: StochasticGovernedEconomy

**Status: PARTIAL.** Present in `formal/` and listed as a
`lakefile.toml` root (integrated in v2.32). This backfill round
verified the existing witness+NEGATIVE pair by reading only, made
no formal change, and did not compile locally; CI (the integrated
library build) is the compile verdict.

## Target

Closure map (Milestone 5, endogenous governance): governance
successor compatible with the stochastic economic successor,
derived. Base: Stage 1235 state-contingent governance and Stage
1287 Markov governance, previously separate from stochastic
clearing/successors.

## What is proved here

- `jointKernel`: product kernel on shock-governance pairs, economic
  leg a Stage 1040 stochastic kernel, governance leg the Stage
  1287 adoption kernel `MarkovGovernance.kernelOf`. Proved
  stochastic (`jointKernel_stochastic`), both marginals recovered
  exactly (`jointKernel_marginal_econ`, `jointKernel_marginal_gov`),
  governance support exactly {status quo, proposal}
  (`jointKernel_apply_of_neither`).
- Expectation factorisation: shock-only quantities factor through
  the economic kernel, governance-only through the adoption kernel
  (`joint_expect_econ`, `joint_expect_gov`); Stage 1040 expectation
  algebra cited for constants, monotonicity and caps/floors.
- `stochastic_governed_economy_exists` (headline): one Stage 1287
  mixed stationary voting equilibrium whose adoption rule
  simultaneously makes the joint kernel stochastic, is
  constitution-compatible (issuance low rule and quota) at every
  positive-probability joint successor, carries an invariant law
  for the governance kernel (Stage 1287
  `invariant_law_of_equilibrium`, cited), keeps expected successor
  capital between supplied floor and cap from every current pair,
  and sits alongside the nonanticipating dated contingent rule
  (Stage 1235 `contingent_rule_validity`, cited). All legs at the
  same equilibrium tuple.
- `supportCompatibility_of_coherence`: the supplied interface is
  dischargeable from menu-shock coherence in the two compared
  fields.
- Cited legs: dated-rule version/low-rule accounting and emergency
  sunset (Stage 1235), beats-not-both-ways, stationary value
  existence/uniqueness, pure status-quo equilibrium (Stage 1287).

## Supplied vs derived

| Item | Status |
|---|---|
| Shock space S, governance states G, holders I (finite, nonempty) | supplied |
| Economic kernel `econKernel` and its stochasticity | supplied |
| Agenda `prop`, weights, quotas, payoffs, discount `beta` | supplied |
| Contingent constitution (Stage 1235 object), declaring coalitions inside it | supplied |
| Menu embedding `constitutionOf : G → Constitution` | supplied |
| Successor capital quantity `capitalNext`, floor `m`, cap `M`, payoff bound `B` | supplied |
| `SupportCompatibility`: compatibility at every adoption rule in [0,1] | supplied interface (named remainder) |
| Product form of joint kernel (shock/adoption independence given state) | modelling choice of this stage |
| Joint kernel stochasticity, marginals, support, expectation factorisation/bounds | derived here |
| Equilibrium existence, invariant law, value uniqueness | derived in Stage 1287, cited |
| Nonanticipation, version accounting, emergency sunset | derived in Stage 1235, cited |
| Headline join at one equilibrium tuple | derived here |
| Compatibility from menu-shock coherence | derived here |

## Open gap / supplied remainders

Deriving `SupportCompatibility` from primitives is the open gap:
nothing here restricts the agenda, menu embedding or shock kernel
so that incompatible successors are unreachable. The economic
kernel is not derived from clearing, payoffs are not derived from
budgets, and ballot-game Markov-perfect equilibrium remains open
(as named in Stage 1287); the mixed adoption rule is the Stage
1287 agenda/coalition randomisation device, not holder mixed
strategies. Compatibility covers only the issuance low rule and
quota, only at positive-probability successors.

## NEGATIVEs

- `negative_incompatible_successor_positive_prob`: two shocks, two
  governance states, swapping agenda, certain adoption — an
  incompatible joint successor carries probability 1/2.
  Compatibility does not follow from stochasticity alone.
- `negative_no_universal_compatibility`: quantified form; the
  supplied interface cannot be dropped from the headline.
- `negative_beta_one_no_value`: no continuation value at discount
  one (Stage 1287, cited).
- `negative_invariant_law_not_equilibrium`: invariant law is not
  an equilibrium (Stage 1287, cited).

## Non-vacuity witness

`witnessData`: S = G = I = Fin 2, uniform shock kernel, status-quo
agenda, weights and quotas 1/2, payoff = governance index,
discount 1/2, successor capital = 1 + successor shock index,
contingent rule and menu embedding agreeing in low rule and quota
(1/2) with audit budget/version varying. `witness_hypotheses`
verifies every headline hypothesis numerically (payoff bound 1,
capital floor 1, cap 2); `witness_support_compatibility` discharges
the interface via coherence; `witness_headline_applies` runs the
headline; `witness_explicit_equilibrium` exhibits adoption
identically zero; `witness_joint_weights` computes joint weights
1/2, 0, 1/2; `witness_expected_capital` computes expected
successor capital 3/2, strictly inside floor and cap.

## Not claimed

Governance and clearing successors commute automatically;
compatibility at zero-probability successors or in fields other
than low rule and quota; derivation of the economic kernel from
clearing or payoffs from budgets; uniqueness/attraction of the
invariant law; correlated shock-adoption transitions beyond
state-dependence in the adoption rule, weights and quotas; any
empirical claim.

## CI risks

No local oleans; nothing here has been compiled. Risks, in order:
(1) `Finset.sum_congr` rewrites with explicit `g :=` in
`joint_expect_econ`/`joint_expect_gov` — motive inference on
rewriting a sum by a congruence proof; (2) `dsimp only` projection
reduction after `Fintype.sum_prod_type` and in the NEGATIVE
exhibit; (3) `simp` closing the adoption-kernel row sum in
`govKernel_stochastic` (sum of indicator terms); (4) `show`
defeq unfoldings of `witnessData` projections and the `rfl`
coherence proofs in `witness_support_compatibility`;
(5) `simp only [..., witnessData]` plus `norm_num` on Fin 2
equalities in `witness_joint_weights`; (6) named-argument shapes
on cited Stage 1235/1287/1040 declarations (section-implicit
parameters supplied explicitly, but unverified by a compiler);
(7) `nhds` unqualified in `stationary_value_unique_joint`.

## Counts

931 lines; 42 declarations (1 structure, 7 defs, 34 theorems);
42 namespace-qualified `#print axioms`, one per declaration;
4 `negative_*` theorems. No `sorry`/`admit` by text search.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `witness_headline_applies` already applies `stochastic_governed_economy_exists` at the two state witness data.

NEGATIVE. `negative_incompatible_successor_positive_prob` and `negative_no_universal_compatibility` are the negatives.

OPEN remainder. Deriving compatibility from primitives remains OPEN.
