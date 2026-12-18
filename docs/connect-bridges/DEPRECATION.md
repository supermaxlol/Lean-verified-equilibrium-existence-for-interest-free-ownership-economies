# Connect round: duplicate deprecations executed and held

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10. No label
upgraded.

## Executed, zero-cone verified

1. Contestability duplicate (`CON-2`): both
   `ContestabilityKernel` (Stage 1477) and
   `RecognitionErrorAndContestation` (Stage 1550) had zero
   importers in `formal/`. The Stage 1550 copy is deleted:
   `contestedError`/`contestGain` are abbreviations of the
   Stage 1477 definitions and every Stage 1550 theorem is
   proved from the Stage 1477 theorem, names, signatures
   and statements unchanged. `ContestabilityIdentification`
   is the regression test.
2. Stage 1806 coordinates: `ViabilityTVCStrong1806` had
   zero importers before this round. `claimPrice`,
   `sector` and `active` are now abbreviations of the
   Stage 1803 definitions under `to1803Prim`/`to1803State`
   (moved above them); theorem names and statements in
   Stage 1806 are unchanged, three proof scripts adjusted
   where unfolding changed form. `EligibilityIdentification`
   and `Join1806To1810Path` compile against the alias and
   are the regression tests. The types `Prim` and
   `DatedPrimitives` are not merged.

## Executed in the Phase A round, after full re-scan

Hard renames of different same-name objects:
`PhysicalViabilityCharacterisation.viabilitySlack` to
`bufferSlack`, `ESCIntegratedSettlementEquilibrium.claimOf`
to `claimValueOf`, `ForwardFormation.Admits` to
`FormationAdmits`, and
`FiniteHorizonEndogenousExistence.ViableForever` to
`KernelViableForever`, with every mentioning file from the
full re-scan updated in the same patch. Additive
`Step1062`/`Reach1062`/`Run1062` in
`RecognitionIdentification` instantiate recognition with
Stage 1062's rule; the free-parameter `Step`/`Reach`/`Run`
are not deprecated. `EscPrimitives.Settlement` is now an
abbrev alias of `Obligation` and `settle` is the identity.
Held: the symmetric `ComputeEquilibriumViability`
`viabilitySlack` and `ViabilityForever.ViableForever`
renames, and all `Claim`/`settle` renames (qualify, do not
rename). Viability-notion and ESC-appearance translation
debt remains named, not merged.

## Supplied vs derived

Nothing economic is supplied or derived here; this is
definition hygiene. Identification proved is definitional;
it does not show the identified object is the right object.

## Witness and NEGATIVE

The identification bridges carry their own witnesses and
NEGATIVEs; see their notes.

## Not claimed

That duplicate debt is closed: 639 short names are defined
more than once, most harmless namespaced locals; the
semantic duplicates beyond this round remain inventoried
debt.
