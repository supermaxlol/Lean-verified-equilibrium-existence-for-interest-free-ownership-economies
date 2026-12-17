# Stage 1706 -- StochasticInstitutionsGate

# Stochastic-institutions gate (Stage 1706)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `stochastic_institutions_gate_PARTIAL` is the gate statement: kernel is good and maximal (Stage 1324 `kernel_good`/`kernel_maximal`), while whole-domain closure fails at the witness parameters, so the gate passes only for kernel-selected initial states.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible not selected (Stage 1324).

**Non-vacuity.** Kernel nonempty witness.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the stationary witness parameters, menu and bounds. `good_states_drop_NEGATIVE` drops the good-states hypothesis of the maximality leg at the universal set; that set is not contained in the kernel. Hollow/disconnected leg named: the whole-domain closure failure leg is at fixed witness parameters, independent of the headline arguments `par`, `menu`, `b`.

**Status: PARTIAL (gate). Gate passes kernel-selected only; unconditional gate not claimed.**
