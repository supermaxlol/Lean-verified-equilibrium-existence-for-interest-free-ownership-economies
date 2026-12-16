# Stage 1636 — HouseholdClosureFixedPoint

# Household closure fixed point (Stage 1636, Gate B capstone)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1636:
`HouseholdClosureFixedPoint`. stage integrated in v2.33; integrated in v2.33 into the
formal library and integrated in v2.33. Classified COMPOSE by the overlap
audit, and the first stopping point: new only if dividends, wages,
returns and ownership are consistent at one tuple with `s`, `κ_i`,
`m_i` derived there, differentiated from the compute-regime household
leg of Stage 1321. This file composes at one date `t` of one Stage
1321 deterministic equilibrium tuple: Stage 1318
`equilibrium_household_binding` and `kappa_pinned`, Stage 1321
`same_tuple_legs`, the Stage 1248 dividend aggregate, and Stage 1318
`kappa_not_identified_on_path` carried inside the headline. No state,
selection, saving concept or successor map is redefined.

**What is derived at the tuple, and what is not.** Non-labour income
is derived: `m_i` is `dividendIncome` at the tuple's own shares, rent,
capital, labour and compute quantity, it enters the labour optimality
condition and type income, and its mass-weighted aggregate is exactly
the rent bill. Aggregate saving is derived as a level: `savingsAt` at
the tuple equals the mass-weighted sum of type saving, each type
saving the Stage 1249 marginal rate at its own patience `βi i` and the
tuple's goods return times its derived income, alongside the spending
identity `θ * expenditureAt = γ * outputAt`. Ownership weights are
derived only conditionally: `par.κ = par.βi`, the saving best response
is the patience singleton, and the successor shares are the Stage 1257
patience-weighted `shareSuccessor`, but only under the named
identification hypotheses `par.σ = 1`, `par.κ = weightsOf par` and the
used-rule agreement `hlam`. The headline therefore also carries the
scale NEGATIVE: the successor shares alone do not identify `κ`, since
rescaled patience weights give the same saving step. Gate B is met
only in this conditional form.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`, `par.βi`, `par.μ`), validity `V`, menu, domain bounds `b`, horizon `T`, date `t < T` | Supplied |
| Equilibrium tuple `eq` itself | Supplied hypothesis; existence under a closed good set is Stage 1321 `deterministic_exists`, not reproved here |
| Strictly positive masses `hμ` (Stage 1024 validity gives only `0 ≤ par.μ i`) | Supplied hypothesis, needed for the rent-bill aggregate |
| Identification `hσ : par.σ = 1`, `hκ : par.κ = weightsOf par`, used-rule agreement `hlam` | Supplied hypotheses; the `κ` conclusion is conditional on them |
| Distribution `sel.D` inside type income, retained earnings `sel.retained` in funding | Supplied selection coordinates; transfers beyond dividends are not derived here |
| `m_i = dividendIncome … i` at the tuple, in labour optimality and income; aggregate `∑ i, par.μ i * m_i = rent bill` | Derived (Stages 1318, 1248) |
| Wage at the tuple inside labour optimality; aggregate labour `sel.L` as stored hours and as the labour-map fixed point | Derived (Stages 1318, 1321) |
| Type saving `= marginalSavingRate (par.βi i) (goodsReturn …) * incomeOf … i`, income non-negative | Derived (Stage 1318 `Binding.income_saving`) |
| Aggregate saving level `savingsAt` as the mass-weighted sum of derived type saving, non-negative; `θ * expenditureAt = γ * outputAt`, both positive | Derived (Stages 1318, 1321) |
| Saving share of output equal to the supplied field `par.s` or to the Stage 1106 stationary pin `s*` | Not claimed; no such identification is proved at this transition tuple |
| `par.κ = par.βi`, saving best response `= {par.βi i}`, successor `= shareSuccessor …`, successor also in `stepK … par.κ` form | Derived conditionally on `hσ`, `hκ`, `hlam` (Stage 1318 `kappa_pinned`) |
| Identification of `κ` from successor shares alone | NEGATIVE, inside the headline: a distinct positive weight profile and every nonzero rescaling of `par.βi` give the same saving step (Stage 1318) |
| Price `= unitCost par.q par.a`, settlement cash `= investmentCash`, funding of the allocation from derived saving plus retained earnings, capital successor, simplex shares | Derived (Stage 1321 `same_tuple_legs`) |
| Price formation beyond the unit-cost pin, issuance from derived saving, firm/ownership block closure | Not claimed; Stages 1638--1646 |

**NEGATIVE.** `kappa_doubling_not_identified_NEGATIVE`: doubling every
patience weight changes the weight profile but not the saving step at
the tuple's shares, so successor ownership cannot by itself pin the
level of `κ`. This is the exact residual keeping Gate B conditional.

**Non-vacuity.** `witness_concrete` reuses Stage 1321
`deterministic_witness`: an equilibrium tuple exists at concrete
coordinates (labour `1/4`, compute quantity `1`, output `4`, capitals
`1`) with settlement, simplex and unit-cost price legs. The
identification hypotheses `hμ`, `hσ`, `hκ`, `hlam` are not witnessed
there and remain supplied.

**Status: PARTIAL (COMPOSE, Gate B conditional).** At one tuple,
`m_i` and aggregate saving are derived and `κ_i` is derived as
patience exactly under the named identification, with the scale
non-identification proved in the same statement. This is not an
unconditional derivation of `s`, `κ_i`, `m_i` in the Stage 1024
economy: the tuple, the identification, the distribution coordinate
and the saving-share pin remain supplied or open exactly as tabled,
and firm/issuance/price closure is Milestone 43.
