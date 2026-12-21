# Stage 1326: Finite-horizon endogenous existence

**Status: PARTIAL.** Milestone 2 (1322--1326), first stopping
point. Stage 1256 proved conditional existence from a *supplied*
closed set `Good` of states. This stage removes the supplied set:
the viability kernel is characterised from the landed primitives,
finite-horizon existence from the kernel is unconditional in the
Stage 1255/1256 regime, and the one remaining hypothesis for a
coherent infinite path is named as the Stage 1324 interface.
Not compiled in this round; CI compiles the integrated library.

## The characterised kernel

- `KernelAt par menu b T`: recursive. Horizon `0` is the Stage
  1254 invariant domain; horizon `T + 1` is domain membership plus
  a derived selection satisfying the Stage 1255 `DerivedRegime`,
  one Stage 1256 derived step `Step'`, and a successor in
  `KernelAt T`. No set is supplied.
- `KernelViableForever par menu b`: in `KernelAt T` for every finite
  `T` (the intersection of the finite kernels).
- `SuccessorClosure1324 par menu b`: named hypothesis structure,
  one field `successor` (own line, own type): every
  viable-forever state has a regime selection and a derived step
  to a viable-forever successor. This is the interface Stage 1324
  (whole-domain successor closure / kernel characterisation) is to
  discharge; no draft is imported and the closure is not claimed.
  There is no free consistency field anywhere (Stage 1244 vacuity
  lesson, Stage 1247 audit): `DateConsistency` is only ever a
  conclusion for the defined context `ctxOf` (Stage 1255).

## Results

- `kernelAt_subset_domain`, `kernelAt_succ_subset`,
  `kernelAt_mono`: kernel inside the domain, shrinking in the
  horizon.
- `kernelAt_iff_exists_equilibrium` (principal, finite): kernel
  membership at horizon `T` is exactly being the initial state of
  a Stage 1256 `EndogenousEquilibrium` at horizon `T`.
- `finite_existence_from_kernel`: every kernel state starts an
  equilibrium at its horizon; every viable-forever state at every
  finite horizon (path may depend on horizon). Unconditional given
  validity and positive floors.
- `good_subset_viableForever`: every Stage 1256 supplied good set
  is contained in the characterised kernel -- the kernel is the
  largest candidate, not a choice.
- `successorClosure1324_iff`,
  `viableForever_greatest_good_of_closure`: the Stage 1324
  hypothesis is equivalent to `KernelViableForever` being a Stage 1256
  good set, and then it is the greatest good set. Nothing stronger
  is assumed; nothing weaker suffices for the Stage 1256 route.
- `endogenous_existence_from_kernel` (principal, coherent): under
  `SuccessorClosure1324`, equilibria at every horizon and one
  infinite path with per-date domain membership, derived regime,
  literal Stage 1244 `DateConsistency` for `ctxOf`, clearing at
  unit cost and derived steps -- Stage 1256's conclusion with the
  supplied `Good` replaced by the characterised kernel.
- `governed_existence_from_kernel`: Stage 1270 governed existence
  at a kernel initial state under Stage 1270's own named
  `GovernedCompatibility`; compatibility is not derived from
  kernel membership.

## NEGATIVE

`domain_not_viable`: domain/feasible membership does not imply
viability. `idleState` -- the Stage 1255/1256 witness state with
stored hours set to zero -- is in the Stage 1254 invariant domain
at the stationary witness parameters, menu and bounds (adequacy
is firm demand `0` at zero aggregate labour, below the unit
compute stock), but is in no `KernelAt 1` and not viable forever:
a regime selection would need positive labour equal to the
stored-hours aggregate `0`. So the kernel is a proper subset of
the domain in exhibited form, existence from arbitrary domain
states is false, and no feasible state is forced viable. The
Stage 1270 adoption exhibit (`govC1 ≠ govC0`, challenger adopted)
is retained: governance compatibility is not automatic either.

## Witness

`kernel_witness`: the Stage 1256 stationary witness economy (unit
stocks, labour `1/4`, compute quantity `1`, output `4`, full
ownership, taste share `2/7`) has its initial state in
`KernelAt T` for every `T`, viable forever (singleton good set
contained in the kernel), a regime selection stepping to itself,
and equilibria at every finite horizon -- every hypothesis of
`finite_existence_from_kernel` discharged at a concrete economy,
hypotheses proved via the Stage 1256 witness theorem. The global
`SuccessorClosure1324` hypothesis is *not* discharged there: it
quantifies over all viable states of the witness economy and
remains the Stage 1324 obligation, stated as such.

## Acceptance table

| Requirement | Where | Status |
|---|---|---|
| Existence from characterised domain/kernel, not supplied `Good` set | `KernelAt`, `KernelViableForever`, `kernelAt_iff_exists_equilibrium`, `finite_existence_from_kernel` | proved (finite horizons, unconditional in regime) |
| Coherent infinite path from kernel | `endogenous_existence_from_kernel` | proved under named `SuccessorClosure1324` |
| 1324 interface as named hypothesis, no draft import | `SuccessorClosure1324`, `successorClosure1324_iff` | stated; discharge is Stage 1324, open |
| No free consistency field (1244 lesson) | no such field; `DateConsistency` only as conclusion via Stage 1255 `ctxOf` | by construction |
| Kernel maximality vs supplied good sets | `good_subset_viableForever`, `viableForever_greatest_good_of_closure` | proved |
| Governed finite existence joined (1270) | `governed_existence_from_kernel` | proved under Stage 1270 `GovernedCompatibility` (not derived) |
| NEGATIVE: existence fails outside kernel / feasible-not-viable | `domain_not_viable` (`idleState` in domain, not in `KernelAt 1`, not viable) | proved |
| Explicit witness economy, hypotheses proved | `kernel_witness` (Stage 1256 stationary economy) | proved for finite principal; global closure not discharged, flagged |
| Qualified `#print axioms` per declaration | after every declaration | present; output pending CI |
| No placeholders, no lambda character, fields own line/type, named args, annotated binders | whole module | by construction; audit pending CI |
| Compiled | -- | **not compiled**; CI compiles the integrated library |

## Built on

Stage 1256 (conditional existence, `EndogenousEquilibrium`,
`Step'`, stationary witness), Stage 1255 (`ctxOf`,
`DerivedRegime`, derived consistency/clearing, witness
state/menu/bounds), Stage 1254 (invariant domain, floors), Stage
1270 (governed existence, `GovernedCompatibility`, adoption
NEGATIVE), Stage 1244 (`DateConsistency` as conclusion only),
Stage 1247 (vacuity audit). Closure map Milestone 2: 1326 is the
first stopping point; 1324 successor closure is the named gap
this stage isolates.

## Not claimed

Existence from arbitrary feasible or domain states (refuted);
successor closure of the kernel; every domain state viable;
deriving governance compatibility from kernel membership; price
discovery away from unit cost; uniqueness of path, selection or
ownership split; welfare optimality; any number about a real
economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL (formal header and this note agree).
Declarations: 22, each with qualified `#print axioms`.
Flag: the formal module header still carries a stale compiled
claim; this note does not repeat it and no compile was run in
this round.

Witness. `finite_existence_from_kernel_witness` applies the headline at horizons `2` and `3` from the same kernel state.

NEGATIVE. `domain_not_viable` shows domain membership does not give viability.

OPEN remainder. The witness step is stationary. A non-constant witness path is OPEN. The global closure hypothesis is not discharged.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
