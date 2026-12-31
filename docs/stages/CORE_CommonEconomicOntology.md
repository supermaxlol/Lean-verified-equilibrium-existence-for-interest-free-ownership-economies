# Common Economic Ontology: Architecture and Formalisation Plan

Author: Shehzad Ahmed
Date: 1 January 2027

## Status

Research and formalisation specification. This document does not claim that the proposed ontology is implemented or that existing equilibrium systems have already been derived from it.

The objective is to replace model-specific collections of variables with a common typed economic system. Productive assets, ownership rights, financial claims, prices, institutions and resource flows are distinct coordinates or relations of that system. They must not be identified merely because they share a numerical value in a special case.

## 1. Ontological principle

A general ownership-based economy should represent:

1. entities and dated states;
2. productive assets and their physical quantities;
3. ownership rights over assets, income and control;
4. financial claims issued against specified underlying rights;
5. valuation maps from dated rights and payoffs to prices;
6. production technologies and resource transformations;
7. dated flows and conservation constraints;
8. institutional rules mapping admissible states and actions into decisions;
9. a transition correspondence governing successor states;
10. equilibrium and viability predicates imposed on admissible paths.

A price is not an asset. A claim is not the productive asset it references. An ownership share is not a physical quantity. A voting weight is not automatically an ownership share. These objects are related through typed maps and equilibrium conditions.

## 2. Proposed dependency hierarchy

Economic primitives
  preferences, technologies, endowments, shocks, legal/institutional rules
                 |
                 v
Canonical dated economic state
  asset stocks | rights | claims | prices | production | institutions
                 |
                 v
Typed representation maps
  physical-capital | claims | ownership | price | goods | history/Markov views
                 |
                 v
Canonical relations
  conservation | valuation | allocation | optimisation | governance
                 |
                 v
Admissible transition correspondence
                 |
                 v
Equilibrium paths and equilibrium-restricted viability

This is a dependency graph, not an assertion that every object is scalar or every relation is a function. Maps may be partial, set-valued, history-dependent or defined only under positivity and measurability hypotheses.

## 3. Separate the ontological types

### 3.1 Productive assets

An asset record should distinguish asset identity and class, physical quantity or capacity, location/sector where relevant, depreciation and transformation rules, and productive services or payoff streams.

For asset class a at date/node n, write physical stock as Q(a,n). Aggregate physical capital is a derived measure over specified asset classes, not a financial claim value.

### 3.2 Ownership rights

Ownership is a relation between a holder, an underlying object, and a bundle of rights. The bundle may distinguish residual income rights, transfer rights, control or voting rights, liquidation or redemption rights, priority and encumbrances.

A common ownership register should be indexed by the underlying object and right type, not merely by household. A scalar share is a projection when the relevant rights are divisible and normalisable.

Candidate abstraction:

Rights(holder, asset_or_issuer, right_class, node)

The normalised ownership share is one projection:

s(holder,object,right,node) =
  R(holder,object,right,node) / sum_k R(k,object,right,node)

This requires an explicit positive-total condition and a common unit for the registered right.

### 3.3 Financial claims

A claim must reference its underlying issuer/assets and specify contractual or state-contingent payoff, seniority and maturity, transferability, recourse and collateral, and whether it conveys income, control, or both.

Claim quantity N(c,n) and price P(c,n) are separate. Market value is a derived quantity such as P(c,n) * N(c,n), with numeraire, timing and payoff convention explicit.

No axiom should identify aggregate claims value with physical capital unless a particular equilibrium or valuation theorem proves that relation.

### 3.4 Prices and valuation

Valuation is a map from rights, payoffs, state information and a numeraire to values. The ontology must permit different valuation operators for different markets and claim classes.

The physical/claims valuation wedge is a derived comparison between compatible aggregates. It is not a primitive equality and should not be silently absorbed into ownership shares.

### 3.5 Production and resource flows

Stocks and flows must be typed separately. Production, consumption, investment, depreciation, transfers, issuance and redemption are dated flows. Internal transfers cancel in consolidated accounts only when both sides use compatible signs, units, dates and institutional boundaries.

A general conservation residual is indexed by market, good/claim class, node and unit:

Residual(market, object, node, unit) =
  Supply(market, object, node, unit) -
  Demand(market, object, node, unit)

Market clearing is Residual = 0, while feasibility may permit inequalities or slack variables. Goods and claims markets are specialisations with different types and accounting conventions, not interchangeable markets.

### 3.6 Institutions and authority

Institutional rules should be represented independently of resulting allocations and votes. A rule maps admissible histories/states and action profiles into permitted outcomes, authority or decision correspondences.

Ownership rights, voting weights, decisiveness and control rights remain distinct fields connected by explicit institutional maps. A change of denominator or voting constitution can change decisiveness.

## 4. Canonical state and existing CanonicalJointTuple

formal/CanonicalJointTuple.lean is an important existing precursor. Its Primitives, JointState, DateEquilibrium, SuccessorEquilibrium, JointEquilibrium and StrongJointEquilibrium already collect many dated economic coordinates and equilibrium legs.

It should not be discarded or duplicated.

However, the current JointState is a model-specific joint tuple, not yet the final general ontology:
- it places stocks (productive and compute capital), flows (output, investment, consumption, dividends), prices, ownership shares and institutional outcomes in one record;
- it stores an ownership share and a ballot weight, then constrains the latter to equal the former in this model;
- it uses an aggregate ESC asset/liability balance rather than a general typed register of claims and underlying rights;
- it has one ownership-claim price coordinate and a particular sector/technology structure;
- its DateEquilibrium imposes a particular collection of accounting and behavioural restrictions.

These are useful model choices, but they should become a representation or specialisation of the general ontology, not universal axioms.

The first implementation should preserve JointState as a legacy/canonical model tuple while introducing a lower-level typed layer and proving a projection from that layer into JointState. A reverse embedding should only be claimed when the required information can be reconstructed.

## 5. Candidate Lean architecture

Names below are design names, not declarations claimed to exist.

### Layer A: identifiers and units

Introduce explicit types for asset classes, claim classes, goods, right classes, markets, holders, issuers and nodes/dates. Where a full dependent unit system is too costly initially, use wrapper structures and explicit conversion maps rather than unlabelled scalar equalities.

### Layer B: dated stocks and flows

Separate stock records from flow records. Define stock-flow update relations with depreciation, issuance, redemption, investment and transfers as named components. Avoid defining the transition by an accounting identity that is itself one of the desired theorems.

### Layer C: rights and claims

Represent rights over assets and claims over issuers separately. Define ownership aggregation and claim issuance as different operations. State conditions under which claims are fully backed, partially backed, over-collateralised or unbacked.

### Layer D: valuation

Define valuation operators with explicit domain, numeraire, date/node and admissibility conditions. Derive price ratios and valuation wedges only when denominators are positive.

### Layer E: institutions

Define institutional rules and authority correspondences. Derive voting weights from the relevant right bundle and constitution, not from a universal assumption that ballot weights equal ownership shares.

### Layer F: accounting

Define typed supply, demand and dated ledger entries. Prove cancellation of internal transfers under consolidation. Recover goods clearing, claims clearing, household budgets, firm budgets and aggregate resource constraints as projections.

### Layer G: transitions

Define an admissible transition correspondence from a current state and action profile to successor states. It must permit uncertainty and multiple successors. Deterministic and Markov transitions are specialisations, not universal assumptions.

### Layer H: equilibrium and viability

Define equilibrium as a predicate on states, actions and transitions: market/accounting feasibility, individual optimality, firm optimality, institutional consistency and price/valuation consistency. Define viability relative to the equilibrium-restricted transition correspondence. Do not assume equilibrium uniqueness.

## 6. Representation and recovery obligations

Each legacy model must be connected through a representation map with explicit hypotheses.

For a legacy model L, the desired structure is:
- a map from a general ontology state to a legacy state;
- a theorem that admissible ontology states project to legacy-feasible states;
- a theorem that relevant legacy equilibrium conditions follow from the ontology equilibrium predicate;
- where possible, a converse construction or lifting theorem;
- a statement of information lost by projection;
- preservation of the legacy model's existing theorems.

Projection alone is not equivalence. Full equivalence requires a lifting/reconstruction result or a precise statement of which information is intentionally forgotten.

## 7. Unification programme and order

1. Ownership and rights: common register, typed right bundles, positive aggregation, exact maps to existing xN, xM and the valuation-reader denominator.
2. Assets and claims: distinguish physical quantity, claim quantity, payoff and value; derive backing and valuation relations without identifying the objects.
3. Conservation: one typed residual interface; prove goods and claims clearing as distinct instances.
4. Dated ledgers: unify household, firm, institution and aggregate flows; prove internal-transfer cancellation.
5. Growth: separate scale factor and detrended coordinates; recover existing level/detrended equations.
6. State: construct sufficient state from stocks, rights, claims, institutions, prices and shock information; prove history and Markov representations under their respective sufficiency assumptions.
7. Actions and transition: common admissible action profile and transition correspondence; derive production, investment and governance predicates as typed restrictions.
8. Equilibrium and viability: define equilibrium-restricted transitions and connect existing equilibrium and viability results.

The order is dependency-sensitive. Ownership and claims are not already unified merely because the current joint tuple has a share coordinate.

## 8. Formal acceptance tests

A unification is accepted only if:
1. underlying objects and units are explicit;
2. denominators and partial-map domains have proved side conditions;
3. legacy equations are derived as projections or special cases, not restated as unexplained axioms;
4. distinct economic objects are not forced equal;
5. representation maps preserve assumptions and conclusions of legacy theorems;
6. converse/lifting results are proved where equivalence is claimed;
7. transition timing and shock information are preserved;
8. no equilibrium uniqueness or common-witness result is inferred without proof;
9. affected Lean modules compile in CI;
10. the theorem inventory records whether each result is proved, conditional, partial or negative.

## 9. Immediate next milestone

Do not start by replacing JointState. First implement the smallest reusable typed foundation for asset identifiers and physical stocks; right identifiers and holder-right positions; claim identifiers, issuer links and claim quantities; dated valuation coordinates; and explicit unit/numeraire conventions.

Then prove basic well-formedness and aggregation lemmas. Only after that should we prove the physical-capital and claims-system projection theorems. The ownership-share bridge is the first test case, not the whole ontology.

## 10. Scope and claims discipline

The intended result is a general ownership-based economic framework from which existing physical-capital and financial-claims models can be derived as particular representations.

That goal is not yet achieved by the current joint tuple, the equation atlas, or a collection of bridges. It requires a typed ontology, proved representation maps, recovery/lifting theorems, and an integrated equilibrium/transition theory. Claims about foundational completeness must remain conditional on those proof obligations.
