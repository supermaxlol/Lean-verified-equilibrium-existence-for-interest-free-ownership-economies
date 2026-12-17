# Stage 1635 — HeterogeneousPatienceHouseholdClosure

# Heterogeneous-patience household closure (Stage 1635)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1635:
`HeterogeneousPatienceHouseholdClosure`. stage integrated in v2.33; integrated in v2.33
into the formal library and integrated in v2.33. Classified BRIDGE by the
overlap audit: heterogeneous-patience dynamics already exist (Stage
1181), their identification with the joint saving path already exists
(Stage 1259), and heterogeneous-CRRA equilibrium uniqueness already
exists (Stage 478). This file redefines no patience profile, share
path, aggregate demand or equilibrium notion. It transports those
objects into the household block of Milestone 42 without collapsing
them to a representative household: the aggregate saving weight stays
the share-weighted mean of the distinct type weights, each type keeps
its own Euler factor, and the CRRA households keep their own wealth,
elasticity and demand weights. Closure of the household block itself
is Stage 1636.

**Headline.** `heterogeneous_patience_household_bridge` composes,
inside its proof, `UnequalPatienceComputeGE.aggregate_saving_heterogeneous`
(Stage 1181), `UnequalPatienceLimit.sharePath_eq_jointPath`
(Stage 1259, at the same patience weights and initial shares) and
`HeterogeneousCRRA.hetero_unique` (Stage 478). The vertex clauses are
the anti-collapse content: concentrating ownership on type `i` gives
aggregate weight `β i`, concentrating on type `j` gives `β j`, and
when `β i ≠ β j` those aggregates differ, so no single representative
patience reproduces the aggregate law at both distributions.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Patience profile `β`, initial shares `x` on the simplex, bounds `b`, `B` | Supplied |
| Issuance parameters `γ`, `lam` and date `t` in the share path | Supplied; the rule is not chosen here (Stage 1638) |
| CRRA data `θ`, `K`, wealth `W`, elasticities `σ` with `1 ≤ σ h`, weights `a`, and the two joint equilibria at `q`, `q'` | Supplied (Stage 478 hypotheses) |
| Aggregate saving weight `aggPatience β x` trapped in `[b, B]` | Derived (Stage 1181) |
| Vertex aggregates `= β i`, `= β j`, distinct when `β i ≠ β j` | Derived (Stage 1181); representative collapse excluded |
| Per-type Euler growth at each type's own factor `β i` along the Stage 1177 policy | Derived (Stage 1181, fifth clause) |
| Share path at weights `β` equals the Stage 885 joint path at the same weights | Derived (Stage 1259 identification) |
| Uniqueness `q = q'` of the heterogeneous-CRRA joint equilibrium | Derived (Stage 478) |
| Derivation of `β` itself, of `s_t`, `κ_i,t`, `m_i,t` at one equilibrium tuple, or of prices clearing against this aggregate | Not claimed; Stage 1636 and Gate B |

**NEGATIVE.** `no_interior_stationary_representative_NEGATIVE`: under
full sale (`lam = 1`), an interior division with every type holding a
positive share is not stationary when two types differ in patience,
and any type more patient than the share-weighted average strictly
gains share in one step (Stage 1181
`no_interior_stationary_unequal`). A stationary representative-household
reading of the heterogeneous block is therefore false in this regime;
stationarity under unequal patience needs the equal-grant floor or a
corner, neither of which is asserted here.

**Non-vacuity.** `witness_concrete`: at patience `![1/2, 3/4]` and
equal shares `![1/2, 1/2]` on the simplex, the aggregate weight is
`5/8`, strictly between the two type weights, so the heterogeneous
aggregate is inhabited and is neither type's weight.

**Status: PARTIAL (BRIDGE).** The transport is proved as stated from
the three named base theorems. This is not household closure: the
patience profile, issuance rule and CRRA data remain supplied, the
aggregate is not yet fed into issuance, prices or ownership at one
tuple, and `κ_i` identification is Stage 1630/1636, exactly as tabled.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
