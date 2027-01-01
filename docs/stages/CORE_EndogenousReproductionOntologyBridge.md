# Endogenous reproduction and common-ontology integration audit

## Disposition

This stage is an integration audit and proof specification. It does not claim a
new Lean theorem. The repository already contains a stronger joint equilibrium
result than a fresh abstract saving-investment loop would provide, so the next
step is to connect that result to the common ontology without duplicating its
economic machinery.

## Existing result to reuse

`CoreUnifiedFlagship.unified_flagship_economy` constructs one tuple
`(cT, z, v, a)` satisfying, under its stated hypotheses:

- `VoteEqF W cT z v a`, including the household/claims equilibrium conditions
  and institutional ballot conditions;
- the saving inequalities and equality conditions `save_le` and `save_eq`;
- uniform exponential growth bounds for physical capital, equity
  capitalization and compute capacity;
- `FlagshipNode` at every history node and for every admissible overlapping-
  generations population.

The node predicate includes physical stock accumulation, nonnegative new
construction, secondary-equity ownership accounting, input-output production,
goods accounting, firm conditions and exact output-use accounting.

This is the preferred source of the joint witness. A second existence theorem
built from independent witnesses would be weaker and could silently lose the
same-tuple property.

## Model boundaries that must remain explicit

The following existing results are related but are not interchangeable:

1. `InvestmentGrowth.scale_eqm` proves equilibrium preservation under a
   positive scale transformation in the `InvestmentGrowth.Economy` model.
   Its `GStep` uses total household savings as the scale coordinate.
2. `ProductionProfit.production_equilibrium_with_profit` proves a
   production-price fixed point under continuity and a budget-balance
   condition. It is a separate price-simplex model.
3. `ProductionSavingDecision1811.headline_PARTIAL` explicitly records that
   its Cobb-Douglas production legs are not yet migrated into the Stage 1803
   successor, income, saving, price and ownership functions.
4. `CoreUnifiedFlagship.unified_flagship_economy` is already a joint
   infinite-horizon claims/production/growth equilibrium, but it is not an
   instance of `InvestmentGrowth.GStep` merely because both contain saving
   and growth.

Consequently, no theorem may identify the savings scale in
`InvestmentGrowth` with physical investment expenditure or with the
`CoreUnifiedFlagship` capital transition without an explicit conversion map
and compatibility proof.

## Common-ontology projection obligations

The next Lean bridge should be built around the existing flagship node
predicate and should keep these coordinates separate:

| Ontology coordinate | Candidate flagship source | Required proof |
|---|---|---|
| Physical asset stocks | `stockL N E (levZ E z) n g` | Positivity and sector aggregation from `FlagshipNode.stocks` |
| New productive investment | `newCapL N E (levZ E z) n g` | Exact transition and nonnegativity from `roll` and `irreversible` |
| Claim valuation | `claimPriceL E z v n` | Positive price from `price_pos` |
| Sector equity base | `pK N g * levZ E z n 0` | Keep distinct from the physical stock until the model's sector mapping is proved |
| Household equity value | `carriesValP N Q E a n g h` | Aggregate ownership/value identity from `equity_owned` |
| Production and uses | `madeL`, `YL`, `eatsM_P`, `newCapL`, levy and compute costs | Exact accounting from `makes`, `goods`, `output` and `uses` |

In particular, `equity_owned` is a value-accounting identity:
`sum living carriesValP = claimPriceL * (pK * levZ)`.
It must not be rewritten as an equality between physical asset quantities
and financial claim quantities.

## Required theorem sequence

### A. Node-level representation

Define a typed projection from a `FlagshipNode` witness into the relevant
subset of `CommonEconomicOntology` coordinates. Prove the projection
identities directly from the node fields. Do not fabricate missing flow or
institutional coordinates merely to populate the full `EconomicState`
record.

### B. Transition preservation

Use the flagship `roll` equation to prove the physical-stock transition in
the projected asset coordinate. Separately represent claim valuation and
equity-value ownership. Establish a commuting diagram only for coordinates
whose transition equations are actually supplied by the flagship model.

### C. Joint reproduction

Reuse the same witness `(cT, z, v, a)` returned by
`unified_flagship_economy`. Show that the ontology projection retains
household saving, production, capital accumulation, claim valuation and
institutional decisions. Do not combine unrelated existential witnesses.

### D. InvestmentGrowth compatibility

Only after A-C, formulate an explicit conversion technology, for example
`K' = (1 - δ) K + κ I`, with dimensions and nonnegativity hypotheses.
Then prove whether the InvestmentGrowth scale transition is a special case.
If it is not, record the incompatibility rather than forcing an equality.

## Acceptance criteria

The integration is complete only when:

1. The new bridge compiles with the existing project toolchain.
2. The bridge imports and reuses the existing flagship theorem and node
   predicate rather than restating their assumptions.
3. The resulting projection has no unproved equality between physical units,
   ownership rights, claim quantities and market values.
4. The joint theorem uses one common witness throughout.
5. `#print axioms` output is recorded for every new central theorem.
6. CI succeeds on the exact commit containing the bridge.

Until these conditions hold, this stage is a specification, not a verified
closure.
