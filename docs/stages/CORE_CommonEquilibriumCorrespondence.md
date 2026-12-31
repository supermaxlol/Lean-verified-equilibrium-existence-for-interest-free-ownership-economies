# Common Equilibrium Correspondence

Author: Shehzad Ahmed

## Purpose

This note specifies the next integration target: a correspondence between
physical-capital and financial-claims equilibrium representations over common
economic primitives. It is not itself a theorem that the two equilibrium
systems are equivalent.

## 1. Three levels that must remain distinct

1. **Common primitives:** the same underlying production, preferences,
   household identities, shock process and institutional environment.
2. **Common economic coordinates:** a shared ownership register and any
   genuinely common asset and rights data.
3. **Equilibrium witnesses:** model-specific allocations, capital paths,
   claim quantities, prices and institutional choices.

A common primitive environment does not imply a common equilibrium witness.
A common ownership coordinate does not imply equal physical capital and
financial claims value.

## 2. Existing exact results

The ownership bridge in
`formal/CommonVotingOntologyBridge.lean` establishes that, for its shared
incoming-allocation construction, the physical and claims voting shares are
projections of one normalised register with distinct denominators:

```text
s_i = A_i / A
xN_i = s_i * (A / K)
xM_i = s_i * (A / V)
xM_i = (K / V) * xN_i
```

The hypotheses require nonzero denominators. The theorem does not identify
`K` and `V`.

The common-witness accounting result in
`formal/CoreCommonWitnessAccounting.lean` establishes a complementary
obstruction. If the same physical-capital and household-claim plans satisfy
both clearing systems, their clearing equations force unit claim price.
Under the parameter region of the flagship negative theorem, such a shared
tuple is impossible.

These results are compatible: the systems can share primitives and
ownership coordinates while requiring distinct equilibrium witnesses.

## 3. Correspondence object to formalise

The next formal layer should be relational rather than definitional. It should
record:

- a common primitive environment;
- a common ownership-rights representation, or explicit maps into one;
- a physical representation with its own capital quantities and clearing;
- a claims representation with its own claim quantities, prices and clearing;
- a relation between representations that states exactly which observables
  and institutional rules are preserved.

The relation must not contain an axiom equating physical capital and claims
value. Any equality between them must be derived from a separately stated
clearing or valuation condition.

## 4. Required proof obligations

### A. Ownership preservation

Prove that both representation maps preserve the underlying ownership rights
and identify when the household allocation numerators coincide.

### B. Valuation compatibility

Provide a dated valuation map from productive assets and rights to financial
claims. Separate backing, payoff, unit price, numeraire and market value.
Do not assume every financial claim is fully collateralised by one physical
asset unless the model says so.

### C. Equilibrium preservation

For each representation map, prove preservation of its applicable:
- household feasibility and optimality;
- production feasibility;
- goods and claims clearing;
- institutional admissibility and voting conditions;
- transition equations.

### D. Transition compatibility

Prove a commuting relation between the common transition and each
representation-specific transition. If a representation is not Markovian,
include sufficient history in its state.

### E. Non-collapse

Prove that the correspondence permits distinct capital and claims values.
Where a same-witness assumption would force unit price, state that as a
restricted no-go result rather than weakening the general correspondence.

## 5. Acceptance criteria

The integration is complete only when Lean proves:

1. Both existing equilibrium systems map into the common representation
   under explicit hypotheses.
2. Each representation map preserves the relevant equilibrium predicates.
3. The maps preserve the shared ownership register and institutional rule
   inputs.
4. The valuation wedge remains an explicit coordinate.
5. The existing common-witness unit-price obstruction is recovered as a
   special-case theorem.
6. At least one nontrivial correspondence result relates distinct witnesses
   without forcing their capital and claims values to coincide.

Until these results compile, this programme remains a formalisation target,
not a proved equivalence of the two equilibrium systems.
