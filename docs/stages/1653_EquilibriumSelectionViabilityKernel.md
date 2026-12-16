# Stage 1653 — EquilibriumSelectionViabilityKernel

# Equilibrium selection by the viability kernel (Stage 1653)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1653: `EquilibriumSelectionViabilityKernel`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: which joint equilibria lie inside the
reproductive viability kernel is the new selection statement. The
kernel itself is imported, never redefined: it is Stage 1324
`WholeDomainSuccessorClosure.SuccessorViabilityKernel`, the union of
all Stage 1256 good sets. Drafts 1587--1591 are names only (themselves
duplicates of Stages 1324/1326) and are not composed. Stage 1246
`ComputeEquilibriumViability.viable_iff_cumulative_of_supplied_equilibrium`
is a cumulative cash/shortfall criterion at a Stage 1244 tuple, a
different tuple from the Stage 1256 endogenous state used here; no
identification of the two viability notions is supplied or claimed.

**Headline.** `joint_equilibrium_selected_iff_kernel` composes, inside
its proof, Stage 1324 `mem_kernel_iff_path`, `equilibrium_from_kernel`,
`kernel_labour_pos` and `kernel_floors` at one initial state `s0`:
kernel membership is equivalent to the conjunction of an infinite
derived path from `s0` (domain, regime and derived step at every
date), finite-horizon endogenous equilibria from `s0` at every
horizon, positive aggregate labour, and the Stage 1254 viability
floors. Selection is therefore not an extra predicate imposed on
equilibria: an initial state supports joint equilibria at every
horizon with an infinite reproducing path exactly when it is selected
by the kernel. `selected_kernel_maximal` adds the order content,
composing `kernel_good` and `kernel_maximal`: the kernel is itself
good, and every good set is contained in it, so no successor-closed
selection of equilibria is larger than the kernel selection.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`), validity `V`, menu, domain bounds `b` with `0 < b.Kmin`, `0 ≤ b.Kcmin`, initial state `s0` | Supplied |
| Kernel membership `s0 ∈ SuccessorViabilityKernel par menu b` in the forward direction | Hypothesis of the equivalence, characterised, not assumed away |
| Infinite derived path, equilibria at every horizon, positive labour, viability floors | Derived from kernel membership (Stage 1324 theorems in the headline proof) |
| Kernel membership from an infinite derived path | Derived (Stage 1324 `mem_kernel_iff_path`, coinduction at the path range) |
| Maximality of the kernel among good sets; kernel itself good | Derived (Stage 1324 `kernel_maximal`, `kernel_good`) |
| Derivation of `par.s`, `par.κ`, `par.m` in the Stage 1024 economy; identification with Stage 1246 cumulative viability; price formation beyond the unit-cost pin inside the equilibria | Not claimed; Stages 1630, 1636, 1643, 1656 |

**NEGATIVE.** `feasible_domain_not_selected_NEGATIVE` is Stage 1324
`feasible_not_viable_kernel`: the zero-hours state is in the invariant
domain and Stage 1238 feasible, yet outside the kernel, the kernel is
a proper subset of the domain, and whole-domain successor closure
fails. Feasibility and domain membership do not select an equilibrium;
selection by the kernel is a proper restriction.

**Non-vacuity.** `witness_concrete` reuses Stage 1324
`kernel_nonempty_witness`: at explicit parameters a state with unit
goods and compute stocks lies in the kernel and in the domain, so the
selected set is inhabited and, with the NEGATIVE, neither empty nor
the whole domain.

**Status: PARTIAL (COMPOSE).** The selection equivalence and
maximality are proved as stated from the named Stage 1324 theorems.
This is selection among compute-regime endogenous equilibria at the
Stage 1256 tuple; it does not derive the Stage 1024 supplied objects
`s`, `κ_i`, `m_i`, and the capstone label at Stage 1656 remains
conditional on those residuals exactly as tabled above.
