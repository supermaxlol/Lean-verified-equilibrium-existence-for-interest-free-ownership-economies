# Connect bridge EligibilityIdentification

Author: Shehzad Ahmed
Status: PARTIAL (identification bridge only). Counts
unchanged 0 / 2 / 10. Not a numbered stage.

## Semantic specification

Registry `ELI-3` (entry-cover eligibility). Stage 1806
restated Stage 1803 over duplicated types; its `active`,
`claimPrice` and `sector` were second definitions of the
Stage 1803 objects under `to1803Prim`/`to1803State`. This
bridge proves the identification, so Stage 1805's exact
activity characterisation (`active_iff`: active iff
positive capacity and cover) applies verbatim to Stage
1806. The connect round executes the deprecation: the
three Stage 1806 coordinates are now abbreviations of the
Stage 1803 definitions (see `DEPRECATION.md`), and these
theorems are the regression test. The types `Prim` and
`DatedPrimitives` are not merged; that migration is a
separate decision.

## Supplied vs derived

Supplied: capacity, entry cost, sector technology and the
restricted entry rule itself. Derived: only the
identification and transport.

## Witness and NEGATIVE

Witness `witness_concrete` at the Stage 1806 witness
primitives (active, claim price 1/2). NEGATIVEs:
`zero_capacity_inactive_NEGATIVE` (dropping positive
capacity), `no_cover_inactive_NEGATIVE` (dropping cover,
composing Stage 1805 `active_false_iff`).

## Not claimed

General firm optimisation, or that planned access gates /
ZK eligibility (`ELI-4`, `ELI-5`) exist; they must reuse
this rule, not restate it.
