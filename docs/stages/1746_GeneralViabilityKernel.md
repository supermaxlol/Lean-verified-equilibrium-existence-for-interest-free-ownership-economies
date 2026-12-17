# Stage 1746 -- GeneralViabilityKernel

# General viability kernel (Stage 1746)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** The viability kernel in the base is general in the
coinductive sense: for arbitrary parameters, governance menu and
domain bounds, the kernel is itself a good (successor-closed) set
(`kernel_good`), contains every good set (`kernel_maximal`), every
post-fixed point of the predecessor operator is contained in it
(`subset_kernel_of_postfixed`), and membership is exactly the
existence of an infinite derived path staying in the domain
(`mem_kernel_iff_path`). `general_viability_kernel_PARTIAL` composes
maximality with the path characterisation: no supplied good set is
needed, which is the generality the earlier stages lacked.

**Kill criterion applied.** Parameters, menu and bounds are
supplied, and the kernel is relative to them: deriving the bounds
from primitives, or identifying kernel paths with the Stage 1656
tuple path, would need new supplied fields. Per the kill criterion
this stage stops at PARTIAL. The kernel also does not cover the
whole domain (NEGATIVE below), so "general" does not mean "total".

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, menu, bounds `b` | Supplied |
| Kernel good, maximal, contains post-fixed points; membership iff infinite derived path | Derived (Stage 1324 legs) |
| Bounds derived; kernel = whole domain; kernel path = 1656 tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `feasible_not_viable_NEGATIVE` (base
`feasible_not_viable_kernel`): the zero-hours state is in the
invariant domain but outside the kernel, and the kernel is a
strict subset of the domain -- feasible is not viable, in general.

**Non-vacuity.** `witness_concrete`: base kernel-nonempty witness,
a kernel state with `K = Kc = 1`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at the stationary parameters, witness menu and bounds, with `S` the kernel itself and `s` the zero-hours state. `hS_drop_NEGATIVE` drops the post-fixed hypothesis at the same parameters with `S` the whole invariant domain; the containment leg is false there. No hollow leg identified in the headline conclusion.

**Status: PARTIAL (BRIDGE). Coinductively general kernel at
supplied parameters/menu/bounds; totality and tuple identification
remain open (totality is false, by the NEGATIVE).**
