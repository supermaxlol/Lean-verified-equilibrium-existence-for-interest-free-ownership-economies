# Connect bridge ViabilityIdentification

Author: Shehzad Ahmed
Status: PARTIAL (identification/separation bridge only).
Counts unchanged 0 / 2 / 10. Not a numbered stage.

## Semantic specification

Registry Entry 4 (five viability notions, `VIA-1`..`VIA-5`).
Two same-name `Kernel` definitions: Stage 1796 (forward
orbit of `stepPair`, strict viability, pair state) and
Stage 1806 (constructive path, weak viability, dated state
with compute capital). Verdict: different objects, same
name, same shape. The bridge proves the shape
identification under time homogeneity
(`kernel1806_eq_orbit`, composing Stage 1806
`path_eq_iterate`), strict implies weak, and the boundary
separation. They must not be identified.

## Supplied vs derived

Supplied: time homogeneity and the dynamics on each side.
Derived: shape identification and the strict/weak
implication only.

## Witness and NEGATIVE

Witness `witness_concrete` at the Stage 1806 witness.
NEGATIVE `weak_not_strict_NEGATIVE`: at the boundary K = 0
weak viability holds and strict fails, so the strict/weak
gap needs a named floor hypothesis, not proved here.

## Not claimed

Identification of `stepPair` dynamics with the Stage 1806
successor (the same-path problem, OPEN), or any translation
among `VIA-1` OWRV kernel, `VIA-3` Full Formula kernel,
the WholeDomain greatest fixed point and `KernelAt`;
`VIA-5` was not located and the registry defect stands.
