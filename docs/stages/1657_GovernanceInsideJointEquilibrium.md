# Stage 1657 — GovernanceInsideJointEquilibrium

# Governance inside joint equilibrium (Stage 1657)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1657: `GovernanceInsideJointEquilibrium`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: governed equilibrium exists (Stage
1270), Markov-perfect governance existence exists (Stage 1337), and
governance-production feedback closure exists (Stage 1339); the new
join is governance and enforcement evaluated at the same equilibrium
tuple as the derived spending, price and viability legs, not at a
separate governance tuple. Drafts 1501/1581 are names only and are
not composed. No state, menu, game or equilibrium type is redefined.

**Headline.** `governance_inside_joint_equilibrium` composes, inside
its proof, `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure`
(Stage 1339, itself Stage 1270
`GovernedEconomyFinite.governed_equilibrium_from_supplied_compatibility_path` with the supplied
compatibility hypothesis replaced by local feedback closure) and
`GovernedEconomyFinite.governed_identification` (Stage 1270) applied
to the very equilibrium so obtained, at one date `t` before the
horizon. One tuple therefore carries: the governance path equal to
the backward-induction `govPath` of the realised game (shares realised
by definition), subgame perfection of that path, the governance
value-sum identity at realised shares, the derived spending equation
at positive output, price at the unit-cost pin, and the viability
floors. `stationary_governance_at_equilibrium` composes Stage 1337
`admissible_equilibrium_exists` with `equilibrium_value_bound` and
`adoption_dichotomy` at the same stationary equilibrium: invariant
law, value bound and the adoption dichotomy are one statement. No
identification between the finite-horizon governed tuple and the
stationary adoption data is supplied in the base, and none is claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, domain bounds `b`, initial state `s0`, date `t < game.horizon` | Supplied |
| Governance game `game`: menu, agenda, voting rule, payoff channels, discount, horizon | Supplied (Stage 1266 `GovernanceGame` fields) |
| Good set `Good`, its inclusion in the invariant domain, `s0 ∈ Good`, `s0.x = game.shares 0` | Supplied hypotheses |
| `FeedbackClosure par b game Good`: one derived step from any good state at prescribed shares lands at the governance successor | Supplied hypothesis (Stage 1339); deriving it from the menu alone is false in general |
| Stationary governance data `d` (weights, quotas, proposal, payoff, discount) and admissibility `h` | Supplied (Stage 1337 `GovernanceData`/`AdmissibleData`) |
| Governed equilibrium `ge` from `s0`, governance path `= govPath` of the realised game, subgame perfection, value-sum identity at realised shares | Derived (Stage 1339 headline leg in the proof) |
| Spending equation, positive output, price at unit cost, capital/cash/reserve/escrow floors at date `t`, at the same `ge` | Derived (Stage 1270 `governed_identification` at `ge`) |
| Stationary equilibrium, invariant law, value bound, adoption dichotomy at that equilibrium | Derived (Stage 1337 theorems in the proof) |
| Derivation of `s`, `kappa_i`, `m_i` in the Stage 1024 economy; price formation beyond the unit-cost pin; feedback closure from menu alone; identification of the finite and stationary governance tuples; the Stage 1656 capstone tuple | Not claimed; Stages 1630, 1636, 1643, 1656 |

**NEGATIVE.** `version_mismatch_no_governed_step_NEGATIVE` is Stage
1339 `negative_version_mismatch_blocks` read as non-existence: a
constitution whose version is neither the current version nor one
above it is unreachable by any derived step, however decisive the
coalition. Enforcement inside the fixed point cannot realise an
agenda target at the wrong version.

**Non-vacuity.** `witness_concrete` reuses Stage 1339
`governed_feedback_witness`: at the Stage 1270 witness economy the
compatibility and floor hypotheses hold, the governed equilibrium
adopts the challenger constitution at date one, its governance path
is subgame-perfect at realised shares, and the median coalition
refuses clearing distributions in `[3/4, 1]`. The headline hypotheses
are inhabited with adoption actually happening, not only in the
degenerate singleton-menu case.

**Status: PARTIAL (COMPOSE).** The same-tuple governance join and the
stationary governance statement are proved as stated from the named
Stage 1270/1337/1339 theorems. This is governance inside the
compute-regime governed equilibrium under supplied feedback closure;
it does not derive the Stage 1024 supplied objects `s`, `kappa_i`,
`m_i`, does not prove closure from the menu, and does not identify
the finite-horizon and stationary governance objects.
