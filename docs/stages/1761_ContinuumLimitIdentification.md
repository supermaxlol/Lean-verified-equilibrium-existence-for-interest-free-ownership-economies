# Stage 1761 -- ContinuumLimitIdentification

# Continuum limit identification (Stage 1761)

Integrated in v2.34. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§2, proposed stage 1761; the Stage 1729
bridge output is not imported -- no neighbouring stage is imported).
This file composes exact named published base theorems in-proof; it
redefines no equilibrium, law or distribution predicate. Legs are
stated as separate theorems and are never conjoined into one
continuum-equilibrium claim.

**Headline.** The identification is not in the base, and the legs
show why. Stages 330/331 are a continuum of *prices*, not of
agents: Afriat utility on a continuum price set
(`continuum_price_afriat_leg`, Stage 330
`ContinuumAfriat.debreu_constant_weight`) with unique demand
(`continuum_price_unique_leg`, Stage 331
`ContinuumUnique.debreu_constant_weight_unique`). Stage 1333
refines invariant laws over *finite* grids to a limit law in the
mean band with vanishing Lipschitz defect
(`finite_grid_refinement_leg`,
`InvariantLawRefinementLimit.invariant_law_refinement_limit`).
Stage 1352's long-run wealth distribution is a finite-agent share
path concentrating on the most patient holder
(`finite_agent_concentration_leg`,
`EndogenousWealthDistribution.witness_distribution` leg). None of
these identifies a continuum invariant law with the finite-agent
closure tuple's ownership/saving distribution, and selection is
genuinely obstructed: stationary laws need not be unique and need
not be approached (`stationary_selection_NEGATIVE`, Stage 1195
`StationaryDistributionComputeGE.stationary_not_unique_not_convergent`),
and without tightness stationary grid laws escape with no
convergent mean subsequence (`escaping_no_tightness_NEGATIVE`,
Stage 1333 `negative_escaping_no_tightness`).

**Kill criterion applied.** Identifying the finite-`N` closure
tuple with a continuum invariant law, interchanging the limits
`N → ∞`, `t → ∞` and the joint fixed point, or a law-of-large-
numbers / propagation-of-chaos step would each need supplied
fields (a continuum agent type with its clearing field; a coupling
of finite tuples to the limit law) that are not in the named base.
Those claims are PARTIAL and the stage stops at the separate legs
above; "general equilibrium" wording must keep the finite-`N`
scope exclusion until such a field is derived, not supplied.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Continuum price set, grid sequence `Q`, band bounds, finite share path | Supplied (base hypotheses/fields) |
| Afriat utility / unique demand on continuum prices | Derived in-proof from Stage 330 / 331 named theorems |
| Finite-grid refinement limit, mean in band, defect tendsto zero | Derived in-proof from Stage 1333 named theorem |
| Finite-agent concentration tendsto `1` / `0` | Derived in-proof from Stage 1352 named theorem |
| Stationary non-uniqueness / non-convergence; escaping without tightness | Derived in-proof from Stage 1195 / 1333 named theorems |
| Continuum-agent equilibrium; tuple-to-invariant-law identification; limit interchange | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `stationary_selection_NEGATIVE`: two stationary laws
of one kernel give aggregates `0` and `1` for one observable, and a
stationary law need not be approached at all -- the limit law is
not selected by stationarity alone.

**Non-vacuity.** `witness_concrete`: at `p = q = 1` the two-state
stationary law is `![1 / 2, 1 / 2]` (Stage 1195
`two_state_closed_form` leg), so the stationary leg is inhabited.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the continuum-price leg on `Fin 1` with price set `{1}`, `ε = 1/2`, `c = 1`. `hpos_drop_NEGATIVE` drops price positivity in the same model with price set `{-1}`; the positivity hypothesis and the headline conclusion are both false. No hollow leg identified in the continuum-price conclusion.

**Status: PARTIAL (BRIDGE).** The separate legs and obstructions
are exact; continuum-limit identification is not discharged and
must not be quoted as closed.
