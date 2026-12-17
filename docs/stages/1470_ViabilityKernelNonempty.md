# Stage 1470 — ViabilityKernelNonempty

# Viability kernel nonempty (Stage 1470)

Full Formula roadmap 1467--1516, Stage 1470: `ViabilityKernelNonempty`. Separate
draft, integrated into the formal library in v2.33. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is bridge_headline as a bridge leg
(`bridge_headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this file is a bridge/interface file only: duplicate scalar content is removed, and only the bridge corollary, NEGATIVE and witness remain.

**Results.**

* `KernelMargins`
* `weakestMargin`
* `boundary_not_interior_NEGATIVE`
* `witness_concrete`
* `bridge_headline`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the domain, successor and floor margins at a candidate state.
**Derived:** the weakest margin, its positivity criterion, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure` (Stage 1324): `SuccessorViabilityKernel`, `kernel_good`, `kernel_maximal`, `kernel_nonempty_witness`, `feasible_not_viable_kernel`. The kernel is imported, not redefined; this stage states the margin conditions at its boundary.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-mentioned only and not
imported here.

**Not claimed.** No claim that every domain state is in the kernel (Stage 1324 NEGATIVE says otherwise), or compactness of the kernel. Witness numbers are stated
numbers, not measurements.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
