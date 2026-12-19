# Stage 1516 — FullFormulaCapstone

# Full formula capstone (Stage 1516)

Roadmap 1467--1516 (Full Formula), Stage 1516: `FullFormulaCapstone`.
Integrated in v2.33. The formula is S_{t+1} = T(S_t, Gamma(S_t)) with
S_0 in the viability kernel V-infinity. This stage composes the landed
base only: it does not redefine the canonical state, the viability
kernel, the ESC layer or the organs, and it does not claim the
neighbouring stages 1467--1515, which are mentioned in prose only.

**Headline.** `bridge_headline` composes, inside its proof, Stage 1324
`WholeDomainSuccessorClosure.kernel_subset_domain`,
`kernel_good` and `kernel_maximal` with Stage 1256
`EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists` fed
the constructed kernel as its good set. From supplied parameters,
validity, menu, bounds with `0 < b.Kmin` and `0 ≤ b.Kcmin`, and a
kernel-selected initial state, it derives: the kernel is contained in
the invariant domain; the kernel is good; every good set is contained
in the kernel, so the kernel is the maximal good set; the initial
state is in the domain; an endogenous equilibrium exists at every
finite horizon starting at the initial state; and an infinite path
from there carries domain membership, the derived regime, date
consistency, clearing at unit cost and derived steps at every date.
That is the viability-kernel content of the formula at this stage:
S_0 in the kernel, successors staying viable. It is not the whole
Full Formula: the state buffer, decision-architecture enlargement,
transition drift, valuation and reconciliation legs of the roadmap,
and the ultimate test joining them to measured quantities, are not
composed here and remain OPEN.

**NEGATIVE.** `feasible_not_viable_NEGATIVE` is same-model, from
Stage 1324 `feasible_not_viable_kernel`: a domain-feasible zero-hours
state is outside the kernel, the kernel is a proper subset of the
domain, and whole-domain successor closure fails. Kernel selection of
the initial state is therefore load-bearing; the headline cannot be
stated from an arbitrary feasible state.

**Non-vacuity.** `witness_concrete` applies `bridge_headline` at the
Stage 1256 `equilibrium_witness` economy, which supplies validity, a
good set, bounds with positive floors and a unit-stock initial state;
Stage 1324 `kernel_maximal` puts that state in the kernel. The
witness exports the headline conclusion at that concrete economy.

**Supplied:** parameters, validity, menu, bounds, and the
kernel-selected initial state. **Derived:** kernel subset, goodness
and maximality, finite-horizon existence at every horizon, and the
infinite viable path, all composed from the imported theorems named
above.

**Not claimed.** No claim that the ultimate test is passed; measurable state, architecture, transition and kernel with preregistered falsifier and holdout remain the empirical obligation. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`fullFormulaLegs` and `fullFormulaLegs_unfolding` are the scalar definition and headline; the kernel leg remains the bridge headline. `fullFormulaLegs_buffer_NEGATIVE` drops `hb : 0 ≤ buffer` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
**Built on.** `CanonicalEconomicState`,
`FiniteHorizonEndogenousExistence`, `WholeDomainSuccessorClosure`, and
through them `EndogenousFiniteHorizonExistence`.

**Status: PARTIAL, with OPEN items.** The kernel composition above is
proved as stated. OPEN: the remaining Full Formula legs named above
and the ultimate test; no claim that the ultimate test is passed.
Measurable state, architecture, transition and kernel with
preregistered falsifier and holdout remain the empirical obligation.
