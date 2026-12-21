# Stage 1324: Whole-domain successor closure

File: [`formal/WholeDomainSuccessorClosure.lean`](../../formal/WholeDomainSuccessorClosure.lean) (37 audited declarations, matching 37 `#print axioms` lines; imports `EndogenousFiniteHorizonExistence`, `InvariantDomainAndTruncation`, `EndogenousDateConsistency`, `ComputeEquilibriumViability`). Label: **PARTIAL**, aligned with the formal header; not upgraded. The witness/NEGATIVE pair was already present, so no formal change was made in this backfill round; not compiled in this round and no CI verdict in evidence.

**Status: PARTIAL.** Milestone 2 of the closure programme
(1322--1326), verdict NEW in `CLOSURE_1317_1366_MAP.md`:
Stage 1256 `GoodStates` is supplied, and successor adequacy,
labour consistency and regime persistence are unproved -- the
core gap of the programme. This stage characterises the
viability kernel (maximal successor-closed subset) instead of
forcing every feasible state viable, and shows whole-domain
closure over the unmodified Stage 1254 domain is false, not
merely unproved. Draft, not compiled; CI compiles the integrated library.

## Kernel characterisation

`WholeDomainSuccessorClosure.SuccessorViabilityKernel par menu b`
is the union of all Stage 1256 good sets -- no good set
supplied or chosen. With `PredecessorSet` the one-step
operator (domain states with a Stage 1255 regime selection
stepping into the given set):

- `goodStates_iff_subset_predecessor`: goodness is exactly
  the post-fixed-point property.
- `kernel_good`, `kernel_maximal`,
  `subset_kernel_of_postfixed`: the kernel is good, contains
  every good set, and contains every post-fixed point
  (coinduction). Maximal closed subset, proved.
- `kernel_eq_predecessor`, `mem_kernel_iff_successor`: the
  kernel is the greatest fixed point; membership is one
  regime step to a kernel successor.
- `mem_kernel_iff_path`: membership is exactly an infinite
  derived path (domain, regime, `Step'` at every date).
- `kernel_subset_domain`, `kernel_labour_pos`,
  `kernel_floors`, `kernel_viability_slack`: kernel states
  are domain states with positive stored-hours aggregate
  labour (not imposed by the domain), above the Stage 1254
  floors, with non-negative Stage 1246 viability slack under
  the budget identification (Stage 1254 `terminal_floor`).
- `KernelApprox`, `approx_succ_subset`, `approx_antitone`,
  `kernel_subset_approx`: finite-horizon approximants
  (predecessor iterates from the domain) shrink and contain
  the kernel. Converse (every approximant implies kernel)
  not claimed: compactness, Stages 1325/1327.
- `equilibrium_from_kernel`: Stage 1256 applied at the
  kernel -- equilibria at every horizon and the infinite
  path from a kernel state, supplied good set eliminated.
  Input to Stage 1326.

## Whole-domain criterion and named clauses

- `whole_domain_good_iff_subset_kernel`,
  `whole_domain_good_iff_kernel_eq_domain`: whole-domain
  closure iff domain contained in kernel iff kernel = domain.
  The Stage 1256 remnant in exact form.
- `WholeDomainClosureClauses` (fields own line, own type):
  `regime_at_every_domain_state` (labour consistency,
  distribution endpoints, regime persistence bundled in the
  Stage 1255 fields) and `successor_stays_in_domain`
  (successor adequacy plus remaining persistence; Stage 1254
  `successor_preserves_domain` discharges every clause of
  successor domain membership except successor adequacy, at
  named investment/solvency/governance conditions).
  `kernel_eq_domain_of_clauses`: clauses suffice, supplied
  as hypotheses, not hidden, not proved.
  `regime_everywhere_of_kernel_eq_domain`: regime clause is
  also necessary.

## Witness

`kernel_nonempty_witness`: kernel inhabited somewhere -- at
the Stage 1256 stationary witness economy (cited through
`equilibrium_witness`, maximality applied to its good set) a
state with `K = Kc = 1` lies in kernel and domain. Kernel is
neither empty nor, by the NEGATIVE, the whole domain.

## NEGATIVE: feasible is not viable

`zeroHoursState` -- Stage 1255 witness state with hours zero,
constructed explicitly -- at Stage 1256 `stationaryParams`,
`witnessMenu`, `witnessBounds`:

- `zeroHours_in_domain`: in the Stage 1254 invariant domain
  (adequacy: firm demand at zero labour is `0 ≤ Kc = 1`; the
  domain has no positive-hours clause).
- `zeroHours_no_regime`: no derived selection satisfies the
  Stage 1255 regime -- positive labour cannot equal the zero
  stored-hours aggregate. Labour consistency / regime
  persistence over the whole domain is false.
- `feasible_not_viable_kernel`: projection Stage 1238
  feasible at the derived truncation, outside the kernel,
  whole domain not good, kernel a proper subset of the
  domain, closure clauses fail -- all at the same explicit
  parameters. `not_mem_kernel_of_zero_hours` is the general
  form at any parameters/menu/bounds.
- `zeroHours_approx`: in approximant 0, outside approximant
  1; approximants shrink strictly at the first step.

Consequence: successor closure must restrict the domain
(e.g. positive hours, adequacy margin, regime inequalities as
domain clauses) or start from the kernel. No feasible state
is forced viable.

## Built on / supplied / not claimed

Built on Stage 1256 (`GoodStates`, `Step'`,
`EndogenousEquilibrium`, `endogenous_equilibrium_exists`,
`equilibrium_witness`, `stationaryParams`), Stage 1254
(`InvariantStates`, `Adequate`, `labourOf`, `DomainBounds`,
`truncationOf`, `terminal_floor`, `truncation_derived`;
`successor_preserves_domain` cited for the clause split),
Stage 1255 (`DerivedSelection`, `DerivedRegime`,
`witnessState` form, `witnessMenu`, `witnessBounds`), Stage
1246 (`viabilitySlack`), Stage 1238 (`FeasibleStates`).
Signatures read from landed sources; originals imported.

Supplied: parameters, menu, bounds; in
`equilibrium_from_kernel`, validity, positive floors and
kernel membership of the initial state; in
`kernel_eq_domain_of_clauses`, the closure clauses
themselves. Derived: kernel, maximality, fixed-point/path/
approximant characterisations, whole-domain criterion,
existence from kernel, NEGATIVE, witness.

Not claimed / open: closure clauses at any parameters where
they might hold (successor adequacy, successor labour
consistency, regime persistence still without preservation
proofs); successor closure of a strengthened domain;
approximant converse (1325/1327 compactness); kernel
nonempty at general parameters or finitely characterised;
port to Stage 1317 canonical state / Stage 1322 admissible
domain (drafts not yet landed, so stated on the Stage
1254/1256 endogenous state); Stage 1326 headline existence;
uniqueness; price discovery away from unit cost; any number
about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `equilibrium_from_kernel_witness` applies `equilibrium_from_kernel` by name at a kernel state with unit stocks, giving equilibria at every horizon from that state; the parameters, menu, bounds and state are existential, inherited from Stage 1256 `equilibrium_witness`, not explicit numeric parameters in this module.

NEGATIVE. `feasible_not_viable_kernel` shows the domain is strictly larger than the kernel, supported by `zeroHours_in_domain`, `zeroHours_no_regime`, `zeroHours_not_mem_kernel`, `zeroHours_approx` and the general `not_mem_kernel_of_zero_hours`. The named hypothesis dropped is positive stored hours: the domain has no positive-hours clause, and at zero hours the regime's positive labour cannot equal the zero aggregate. Flag: the prose above still describes the Stage 1317/1322 port targets as drafts not yet landed, which is stale as a description of the tree.

OPEN remainder. The witness step is stationary. A non-constant witness path is OPEN. Whole domain closure is false at the witness parameters.
