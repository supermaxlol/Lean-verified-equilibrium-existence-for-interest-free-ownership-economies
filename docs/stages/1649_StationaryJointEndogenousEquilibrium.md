# Stage 1649 — StationaryJointEndogenousEquilibrium

# Stationary joint endogenous equilibrium (Stage 1649)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1649: `StationaryJointEndogenousEquilibrium`. stage integrated in v2.33;
integrated into the formal library in v2.33 and integrated in v2.33. Classified
BRIDGE by the overlap audit: a stationary joint equilibrium with
derived saving share and dividend income already exists (the
stationary dividend equilibrium, single patience, supplied `κ`
split), so this file proves no new existence theorem and redefines
no state, tuple or equilibrium predicate. It identifies that tuple
with the Stage 1024 economy of Stage 1028 and reads off exactly
which Stage 1028 / 1106 / 1107 objects are recovered, at which
supplied identifications, and which one is not recovered at all.
Stage 1630 is a stage integrated in v2.33 and is not imported; its
derived-`κ` identification enters here only as the named supplied
hypothesis `hκ`, in the single-patience form `e.κ i = β`.

**Headline.** `stationary_joint_recovers_PARTIAL` composes, inside
its proof, `StationaryDividendEquilibrium.equilibrium_exists_unique`
(existence and uniqueness of the stationary tuple at the derived
share `sstar`, dividends as non-labour income, hours chosen on
dividends, Euler condition), `StationaryDividendEquilibrium.resources`
(weighted consumption plus replacement exhausts output),
`StationaryDividendEquilibrium.ratio_eq_ks` (capital per unit
labour is the replacement intensity), `StationaryDividendEquilibrium.saving_share_unique`
(Stage 1106's pin: no other share satisfies Euler at a stationary
state) and `EndToEnd.productive_ownership` (Stage 1028, through its
`StationaryUnique` and `PatientRamsey` components). The recovery is
then a comparison, not a conjunction: under the supplied
identifications `e.s = sstar` and `e.κ i = β`, the Stage 1028
stationary tuple and the dividend tuple have the same
capital-labour ratio, the same rent and the same issuance rate.
What does not coincide is non-labour income: Stage 1028's tuple is
stationary at the supplied `e.m` with `e.m e.i0 = 0`, the dividend
tuple at derived dividends, and the NEGATIVE below shows the two
income vectors differ whenever the wage-only type holds a positive
share. Aggregates and prices are recovered; the income vector, and
with it hours and the split as Stage 1028 states them, are not.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1024 economy `e`, validity `V`, `e.lam < 1` | Supplied |
| Positive masses `hμ : ∀ i, 0 < e.μ i` | Supplied; strictly stronger than `V.hμ` (`0 ≤ e.μ i`), and required by `equilibrium_exists_unique` |
| Patience `β` with `0 < β < 1` | Supplied, single patience for all types |
| Identification `hs : e.s = LabourConverge.sstar e.α β e.δ` | Supplied hypothesis, the same equality Stage 1028's `PatientRamsey` component quantifies over; `sstar` itself is derived from `α, β, δ` |
| Identification `hκ : ∀ i, e.κ i = β` | Supplied hypothesis, the single-patience form of Stage 1630's named identification; no derivation of `e.κ` from optimisation in this economy is claimed, and the scale non-identification of Stages 1249/1318 is untouched |
| Supplied incomes `e.m`, growth `e.g`, initial data `e.K0, e.x0` | Supplied; `e.m` is not the dividend vector (NEGATIVE) |
| Stationary tuple `K, L, w, r, γ, ℓ, x` and dividends `m i = (r - e.δ) * (x i * K) / e.μ i`, hours `ℓ i = lopt w (m i) (e.φ i)`, Euler `β * (1 - e.δ + r) = 1`, uniqueness of the tuple | Derived (`equilibrium_exists_unique`, Stage 1107 dated to the stationary state) |
| Resource identity, ratio `K / L = ks … (sstar …)`, issuance rate `γ = e.δ / (1 - e.δ)` | Derived (`resources`, `ratio_eq_ks`, `IntegratedStationary.gamma_eq`) |
| No share other than `sstar` satisfies Euler at a stationary state | Derived (`saving_share_unique`, Stage 1106 `saving_pinned`) |
| Stage 1028 stationary tuple with the same ratio, rent and issuance rate as the dividend tuple | Derived (`productive_ownership` components, compared through `hs`) |
| Equality of the two tuples, of `e.m` with dividends, of hours or shares across the two statements; heterogeneous patience; transition behaviour | Not claimed; the income mismatch is the NEGATIVE, transition is Stage 1650 |

**NEGATIVE.** `dividend_income_not_supplied_income_NEGATIVE`: at a
dividend tuple satisfying Euler, if the wage-only type holds a
positive share then its dividend income is strictly positive, while
Stage 1028 validity normalises `e.m e.i0 = 0`; hence the derived
income vector is not the supplied one. The stationary recovery of
Stage 1028 is therefore at the level of ratio, rent and issuance
rate only, and any capstone identifying the two tuples wholesale
overclaims by exactly this income vector.

**Non-vacuity.** `witness_concrete` applies
`equilibrium_exists_unique` at one type with unit masses, leisure
weights and saving fractions and `A = 1`, `α = δ = lam = β = 1 / 2`:
a stationary dividend tuple with the Euler condition exists at
concrete primitives, so the headline's derived tuple is inhabited.
The Stage 1024 economy, `hs` and `hκ` are not witnessed there and
remain supplied.

**Status: PARTIAL (BRIDGE).** The stationary joint equilibrium is
recovered as stated: derived share, dividend income, chosen hours,
Euler, uniqueness, resources, and coincidence of ratio, rent and
issuance rate with Stage 1028's stationary tuple under the named
identifications. It is not a new existence theorem, not a
derivation of `e.κ` or of `e.s` inside the Stage 1024 economy, and
not an identification of the dividend tuple with Stage 1028's
tuple: `hμ`, `hs`, `hκ` and the income mismatch remain exactly as
tabled, and the non-stationary path is Stage 1650.
