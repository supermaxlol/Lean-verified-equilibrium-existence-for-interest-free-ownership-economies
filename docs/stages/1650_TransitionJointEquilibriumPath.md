# Stage 1650 — TransitionJointEquilibriumPath

# Transition joint equilibrium path (Stage 1650)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1650: `TransitionJointEquilibriumPath`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: the non-stationary path itself is the
equilibrium object, and the paths Stage 1179 supplied are to be
derived here. This file joins the three named base results at one
Stage 1024 economy and states exactly how far that derivation
goes. It redefines no equilibrium predicate, capital path, saving
rule or labour supply. Draft stages 1628--1649 are stages integrated in v2.33
and are not imported; their named published base theorems are
composed directly.

**Headline.** `transition_joint_equilibrium_path_PARTIAL` composes,
inside its proof, `NonStationaryEquilibrium.exists_nonstationary`
(Stage 1038: from a start away from the stationary capital there
is exactly one infinite-horizon equilibrium path, and its capital
path is non-constant), `OwnerSavingPath.saving_share` (Stage 1117:
along the owners' path the saving share is the dated, generally
non-constant rule `α * β - (1 - β) * (1 - δ) * K / Y`, recovering
Stage 1106's `sstar` only at the stationary capital-output ratio)
and `TransitionDividendLabour.labour_transition_exists` (Stage
1179, dropped Stage 1627's keeper: at every date exactly one
positive labour level clears supplied labour in dividend
coefficient form), applied at the wage path of the Stage 1038
equilibrium itself, whose positivity is read off that equilibrium
through `FactorPrices.prices_pos`. The economy therefore chooses a
reproduction path in the following exact sense: one non-constant
equilibrium path for capital, labour, prices, issuance, hours and
shares; one dated owner saving rule at the same primitives and
initial capital; and one dated labour-clearing level at the path's
own wage at every date.

**What is not joined, and why the label is PARTIAL.** The three
legs share primitives and initial capital, but the base does not
identify their paths with each other, and this file does not
supply the identifications silently. The Stage 1038 path
accumulates at the constant supplied share `e.s`; the Stage 1117
owner path accumulates at the dated rule; identifying the two
capital paths would require the constant share to agree with the
owner rule at every date, which the NEGATIVE below shows forces a
constant capital-output ratio. The Stage 1179 clearing level is
unique at the path wage, but is not identified with the path's
labour level: dividend coefficients `θ` are supplied here, hours
in the Stage 1038 path are chosen on supplied `e.m`, and wage
consistency at the clearing level is not proved. Closing those
three identifications is the remaining content of Gate D, not a
consequence of this join.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1024 economy `e` (including supplied `e.s`, `e.κ`, `e.m`), validity `V`, `e.lam < 1` | Supplied; none of `e.s`, `e.κ`, `e.m` is derived in this file |
| Stationary tuple `Ks, Ls, ws, rs, γs, ℓs, xs` with `S : e.Stationary …`, and `hne : e.K0 ≠ Ks` | Supplied hypothesis; existence is Stage 1028/1649, not reproved |
| Patience `β` with `0 < β < 1`, single patience | Supplied |
| Dividend coefficients `θ t i ≥ 0` | Supplied; deriving them from dated dividends `ρ t * (x t i * K t) / (e.μ i * L)` along the path, with the sign of `ρ t = r t - e.δ` off the stationary state, is not proved |
| Positive masses `hμ : ∀ i, 0 < e.μ i` | Supplied; stronger than `V.hμ`, required by `labour_transition_exists` |
| Equilibrium path `Kp, Lp, wp, rp, γp, ℓp, xp` at the economy's primitives, non-constant capital, uniqueness of the capital path from `(e.K0, e.x0)` | Derived (`exists_nonstationary`) |
| Wage positivity `0 < wp … t` at every date | Derived from the equilibrium path (`FactorPrices.prices_pos` at its wage equation) |
| Dated owner saving rule along `Ko` at the same primitives and initial capital | Derived (`OwnerSavingPath.saving_share`) |
| Unique positive dated labour-clearing level at the path wage, every date | Derived (`labour_transition_exists` at `wp`) |
| Identification of `Ko` with `Kp`, of the clearing level with `Lp`, of `θ` with dated dividends, of `e.m` with dividend income along the path; derivation of `e.s`, `e.κ`, `e.m`; heterogeneous patience | Not claimed; the first is blocked by the NEGATIVE, the rest are Gate D residuals for Stages 1651--1656 |

**NEGATIVE.** `constant_share_not_owner_rule_NEGATIVE` is Stage
1117 `OwnerSavingPath.constant_share_negative` in contrapositive
form: a constant saving share agreeing with the owners' rule at
two states with different capital-output ratios is impossible when
`β < 1` and `δ < 1`. The Stage 1038 constant-share path therefore
cannot be read as the owners' chosen path off the stationary
state, and the two capital paths in the headline stay distinct
objects until a dated-share equilibrium replaces the constant
`e.s`.

**Non-vacuity.** `witness_concrete` applies
`labour_transition_exists` at one type, unit masses and leisure
weights, wage path constantly `2` and zero dividend coefficients:
the dated clearing level exists and is unique at concrete data.
The Stage 1024 economy, stationary tuple, patience and `θ` of the
headline are not witnessed there and remain supplied.

**Status: PARTIAL (COMPOSE).** The transition path is assembled as
stated from the three named base theorems at one economy: a
non-constant equilibrium path, the dated owner saving rule, and
dated labour clearing at the path wage. It is not yet one common
fixed point of household, firm, issuance, prices, finance and
institutions with derived `s_t`, `κ_i,t`, `m_i,t`: `e.s`, `e.κ`,
`e.m` and `θ` remain supplied, and the path identifications above
remain open exactly as tabled. That closure is the Gate D
capstone's burden, at Stage 1656, with this file as its transition
leg.
