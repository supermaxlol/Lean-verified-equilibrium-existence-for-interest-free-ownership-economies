# Stage 1729 -- ContinuumInvariantLawBridge

# Continuum agents / invariant law bridge (Stage 1729)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Finite-grid invariant laws refine to a limit law in the mean band with vanishing Lipschitz defect (`invariant_law_refinement_limit`, composing `InvariantLawRefinementLimit.invariant_law_refinement_limit`); the two-state law is the concrete stationary instance (`InvariantLaws.two_state_law`). No continuum-agent (measure-space) equilibrium is in the base: the refinement limit is over finite grids, and a supplied continuum type with its own clearing field would be a new supplied field.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Grid sequence `Q`, band bounds, Lipschitz test functions | Supplied (base hypotheses/fields) |
| Refinement data, mean in band, defect tendsto zero; two-state stationary law | Derived in-proof from the named base theorem |
| Continuum (non-atomic) agent equilibrium; identification of the limit law with the joint tuple's distribution | Not claimed; PARTIAL residual |

**NEGATIVE.** `escaping_no_tightness_NEGATIVE`: stationary laws on escaping grids have no tight bound and no convergent subsequence of means (`InvariantLawRefinementLimit.negative_escaping_no_tightness`) -- tightness is a hypothesis, not automatic.

**Non-vacuity.** `witness_concrete`: at `p = q = 1` the stationary law is `![1/2, 1/2]`.

**Strict witness.** `headline_witness` applies the headline at the concrete witness grid sequence. **Strict NEGATIVE: OPEN.** Tightness, band and mesh hypotheses are fields of the supplied `GridSequence` structure, so no inhabitant of that structure drops tightness alone. The escaping NEGATIVE is a separate model, not the witness model, and is not counted strict. No hollow leg in the refinement statement.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
